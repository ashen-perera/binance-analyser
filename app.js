/* ============================================================
   BINANCE FUTURES PRO ANALYSIS BOT — APP LOGIC
   ============================================================
   Exact translation of the Pine Script indicator:
   - EMA 50/200 crossover
   - RSI 14 momentum
   - ATR-based TP/SL
   - Leverage & position sizing
   ============================================================ */

// ===== CONFIGURATION =====
const API_ENDPOINTS = [
    'https://fapi.binance.com/fapi/v1/klines',   // Futures API (primary)
    'https://api.binance.com/api/v3/klines',      // Spot API (fallback)
];

const MAX_CANDLES = 500;

// ===== APPLICATION STATE =====
const state = {
    activeExchange: 'binance', // Currently selected exchange ('binance', 'bybit', 'okx', 'bitget')
    symbol: 'BTCUSDT',
    interval: '1h',
    candles: [],
    chart: null,
    candleSeries: null,
    ema50Series: null,
    ema200Series: null,
    ws: null,              // Active WebSocket instance
    apiIndex: 0,           // Which API endpoint to use
    lastSignal: null,      // Last signal to detect new ones
    lastProcessedSignalTime: null, // Last processed signal timestamp to prevent repainting duplicates
    signalHistory: [],     // Recent signal history
    isLoading: false,
    wsReconnectCount: 0,   // Track consecutive reconnect attempts
    wsIntentionalClose: false, // Flag to suppress reconnect on manual close
};

// ===== TECHNICAL INDICATOR CALCULATIONS =====

/**
 * Exponential Moving Average (matches Pine Script ta.ema)
 * Seeds with the first value, then applies EMA formula.
 */
function calcEMA(data, period) {
    if (data.length === 0) return [];
    const k = 2.0 / (period + 1);
    const ema = new Array(data.length);

    // Seed: SMA of first `period` values
    if (data.length < period) {
        // Not enough data — use simple running average
        let sum = 0;
        for (let i = 0; i < data.length; i++) {
            sum += data[i];
            ema[i] = sum / (i + 1);
        }
        return ema;
    }

    let sum = 0;
    for (let i = 0; i < period; i++) {
        sum += data[i];
        ema[i] = sum / (i + 1); // running SMA during seed phase
    }
    ema[period - 1] = sum / period; // proper SMA seed

    for (let i = period; i < data.length; i++) {
        ema[i] = data[i] * k + ema[i - 1] * (1 - k);
    }
    return ema;
}

/**
 * Wilder's Smoothing / RMA (used by Pine Script for ATR and RSI)
 */
function calcRMA(data, period) {
    if (data.length === 0) return [];
    const rma = new Array(data.length).fill(0);

    if (data.length < period) {
        let sum = 0;
        for (let i = 0; i < data.length; i++) {
            sum += data[i];
            rma[i] = sum / (i + 1);
        }
        return rma;
    }

    // Seed with SMA of first `period` values
    let sum = 0;
    for (let i = 0; i < period; i++) {
        sum += data[i];
        rma[i] = sum / (i + 1);
    }
    rma[period - 1] = sum / period;

    // RMA formula: rma = (prev_rma * (period - 1) + current) / period
    for (let i = period; i < data.length; i++) {
        rma[i] = (rma[i - 1] * (period - 1) + data[i]) / period;
    }
    return rma;
}

/**
 * Average True Range (matches Pine Script ta.atr)
 */
function calcATR(highs, lows, closes, period) {
    const n = highs.length;
    const tr = new Array(n);

    // True Range
    tr[0] = highs[0] - lows[0];
    for (let i = 1; i < n; i++) {
        tr[i] = Math.max(
            highs[i] - lows[i],
            Math.abs(highs[i] - closes[i - 1]),
            Math.abs(lows[i] - closes[i - 1])
        );
    }

    return calcRMA(tr, period);
}

/**
 * Relative Strength Index (matches Pine Script ta.rsi)
 */
function calcRSI(closes, period) {
    const n = closes.length;
    if (n < 2) return new Array(n).fill(50);

    const gains = new Array(n).fill(0);
    const losses = new Array(n).fill(0);

    for (let i = 1; i < n; i++) {
        const change = closes[i] - closes[i - 1];
        if (change > 0) gains[i] = change;
        else losses[i] = -change;
    }

    const avgGain = calcRMA(gains, period);
    const avgLoss = calcRMA(losses, period);

    const rsi = new Array(n);
    for (let i = 0; i < n; i++) {
        if (avgLoss[i] === 0) {
            rsi[i] = avgGain[i] === 0 ? 50 : 100;
        } else {
            const rs = avgGain[i] / avgLoss[i];
            rsi[i] = 100 - (100 / (1 + rs));
        }
    }
    return rsi;
}

// ===== SIGNAL LOGIC (Exact Pine Script Translation) =====

/** Check if series `a` crosses above series `b` at index `i` */
function crossover(a, b, i) {
    if (i < 1) return false;
    return a[i] > b[i] && a[i - 1] <= b[i - 1];
}

/** Check if series `a` crosses below series `b` at index `i` */
function crossunder(a, b, i) {
    if (i < 1) return false;
    return a[i] < b[i] && a[i - 1] >= b[i - 1];
}

/** Check if series `a` crosses above a fixed `level` at index `i` */
function crossoverLevel(a, level, i) {
    if (i < 1) return false;
    return a[i] > level && a[i - 1] <= level;
}

/** Check if series `a` crosses below a fixed `level` at index `i` */
function crossunderLevel(a, level, i) {
    if (i < 1) return false;
    return a[i] < level && a[i - 1] >= level;
}

/**
 * Generate all buy/sell signals across the dataset.
 * 
 * Pine Script logic:
 *   buy_signal  = ta.crossover(ema_fast, ema_slow) or (close > ema_fast and ta.crossover(rsi_val, 40))
 *   sell_signal = ta.crossunder(ema_fast, ema_slow) or (close < ema_fast and ta.crossunder(rsi_val, 60))
 */
function generateSignals(candles, ema50, ema200, rsi, atr, settings) {
    const signals = [];

    for (let i = 1; i < candles.length; i++) {
        const close = candles[i].close;

        // Buy Signal
        const emaCrossUp = crossover(ema50, ema200, i);
        const rsiCrossUp40 = crossoverLevel(rsi, 40, i);
        const buySignal = emaCrossUp || (close > ema50[i] && rsiCrossUp40);

        // Sell Signal
        const emaCrossDown = crossunder(ema50, ema200, i);
        const rsiCrossDown60 = crossunderLevel(rsi, 60, i);
        const sellSignal = emaCrossDown || (close < ema50[i] && rsiCrossDown60);

        if (buySignal) {
            const entry = close;
            const sl = entry - (atr[i] * settings.slMultiplier);
            const slDist = entry - sl;
            const tp = entry + (slDist * settings.tpMultiplier);

            const maxLoss = settings.balance * (settings.riskPct / 100);
            const lossPctPerCoin = (slDist / entry) * 100;
            const leverage = Math.min(Math.max(Math.round(100 / lossPctPerCoin), 1), 20);
            const positionSize = maxLoss / (slDist / entry);

            signals.push({
                index: i,
                time: candles[i].time,
                type: 'BUY',
                entry, tp, sl, leverage, positionSize,
                riskReward: settings.tpMultiplier,
            });
        } else if (sellSignal) {
            const entry = close;
            const sl = entry + (atr[i] * settings.slMultiplier);
            const slDist = sl - entry;
            const tp = entry - (slDist * settings.tpMultiplier);

            const maxLoss = settings.balance * (settings.riskPct / 100);
            const lossPctPerCoin = (slDist / entry) * 100;
            const leverage = Math.min(Math.max(Math.round(100 / lossPctPerCoin), 1), 20);
            const positionSize = maxLoss / (slDist / entry);

            signals.push({
                index: i,
                time: candles[i].time,
                type: 'SELL',
                entry, tp, sl, leverage, positionSize,
                riskReward: settings.tpMultiplier,
            });
        }
    }

    return signals;
}

async function fetchKlines(symbol, interval, limit) {
    const exch = ExchangeClients[state.activeExchange];
    if (!exch) throw new Error(`Unknown exchange: ${state.activeExchange}`);

    // Try native exchange REST API first
    try {
        const url = exch.restUrl(symbol, interval, limit);
        console.log(`Fetching history from native exchange (${state.activeExchange}): ${url}`);
        const response = await fetch(url);
        if (!response.ok) {
            throw new Error(`HTTP ${response.status}: ${response.statusText}`);
        }

        const rawData = await response.json();
        let list = [];
        
        if (state.activeExchange === 'bybit') {
            if (rawData.result && Array.isArray(rawData.result.list)) {
                list = rawData.result.list;
            } else {
                throw new Error('Invalid Bybit response structure');
            }
            return list.map(k => ({
                time: Math.floor(Number(k[0]) / 1000),
                open: parseFloat(k[1]),
                high: parseFloat(k[2]),
                low: parseFloat(k[3]),
                close: parseFloat(k[4]),
                volume: parseFloat(k[5]),
            })).reverse();
        } else if (state.activeExchange === 'okx') {
            if (rawData.code === "0" && Array.isArray(rawData.data)) {
                list = rawData.data;
            } else {
                throw new Error(`OKX error: ${rawData.msg}`);
            }
            return list.map(k => ({
                time: Math.floor(Number(k[0]) / 1000),
                open: parseFloat(k[1]),
                high: parseFloat(k[2]),
                low: parseFloat(k[3]),
                close: parseFloat(k[4]),
                volume: parseFloat(k[5]),
            })).reverse();
        } else if (state.activeExchange === 'bitget') {
            if (Array.isArray(rawData)) {
                list = rawData;
            } else if (rawData.data && Array.isArray(rawData.data)) {
                list = rawData.data;
            } else {
                throw new Error('Invalid Bitget response structure');
            }
            return list.map(k => ({
                time: Math.floor(Number(k[0]) / 1000),
                open: parseFloat(k[1]),
                high: parseFloat(k[2]),
                low: parseFloat(k[3]),
                close: parseFloat(k[4]),
                volume: parseFloat(k[5]),
            })).reverse();
        } else {
            // Default/Binance structure
            if (!Array.isArray(rawData) || rawData.length === 0) {
                throw new Error('Empty or invalid response');
            }
            return rawData.map(k => ({
                time: Math.floor(Number(k[0]) / 1000),
                open: parseFloat(k[1]),
                high: parseFloat(k[2]),
                low: parseFloat(k[3]),
                close: parseFloat(k[4]),
                volume: parseFloat(k[5]),
            }));
        }
    } catch (err) {
        console.warn(`Native exchange history load failed (${err.message}). Using Binance as CORS-fallback proxy for indicators...`);
        // Fallback: Fetch historical klines from Binance Futures API
        const binanceUrl = `${API_ENDPOINTS[0]}?symbol=${symbol}&interval=${interval}&limit=${limit}`;
        const response = await fetch(binanceUrl);
        if (!response.ok) {
            throw new Error(`Binance Proxy Fallback Failed: HTTP ${response.status}`);
        }
        const data = await response.json();
        return data.map(k => ({
            time: Math.floor(Number(k[0]) / 1000),
            open: parseFloat(k[1]),
            high: parseFloat(k[2]),
            low: parseFloat(k[3]),
            close: parseFloat(k[4]),
            volume: parseFloat(k[5]),
        }));
    }
}

// ===== CHART RENDERING =====

/** Initialize the Lightweight Chart instance */
function initChart() {
    const container = document.getElementById('chartContainer');
    if (!container) return;

    // Clear existing chart
    if (state.chart) {
        state.chart.remove();
    }

    const chart = LightweightCharts.createChart(container, {
        width: container.clientWidth,
        height: container.clientHeight,
        layout: {
            background: { color: '#0b0f19' },
            textColor: '#7d8590',
            fontFamily: "'Inter', sans-serif",
            fontSize: 11,
        },
        grid: {
            vertLines: { color: 'rgba(255,255,255,0.03)' },
            horzLines: { color: 'rgba(255,255,255,0.03)' },
        },
        crosshair: {
            mode: LightweightCharts.CrosshairMode.Normal,
            vertLine: {
                color: 'rgba(0,229,255,0.3)',
                width: 1,
                style: LightweightCharts.LineStyle.Dashed,
                labelBackgroundColor: '#0d1117',
            },
            horzLine: {
                color: 'rgba(0,229,255,0.3)',
                width: 1,
                style: LightweightCharts.LineStyle.Dashed,
                labelBackgroundColor: '#0d1117',
            },
        },
        rightPriceScale: {
            borderColor: 'rgba(255,255,255,0.06)',
            scaleMargins: { top: 0.1, bottom: 0.1 },
        },
        timeScale: {
            borderColor: 'rgba(255,255,255,0.06)',
            timeVisible: true,
            secondsVisible: false,
            rightOffset: 5,
        },
        handleScroll: true,
        handleScale: true,
    });

    // Candlestick series
    const candleSeries = chart.addCandlestickSeries({
        upColor: '#00e676',
        downColor: '#ff1744',
        borderUpColor: '#00e676',
        borderDownColor: '#ff1744',
        wickUpColor: '#00e676',
        wickDownColor: '#ff1744',
    });

    // EMA 50 line
    const ema50Series = chart.addLineSeries({
        color: '#00e5ff',
        lineWidth: 2,
        crosshairMarkerVisible: false,
        priceLineVisible: false,
        lastValueVisible: false,
    });

    // EMA 200 line
    const ema200Series = chart.addLineSeries({
        color: '#ff9100',
        lineWidth: 2,
        crosshairMarkerVisible: false,
        priceLineVisible: false,
        lastValueVisible: false,
    });

    // Handle resize
    const resizeObserver = new ResizeObserver(entries => {
        for (const entry of entries) {
            const { width, height } = entry.contentRect;
            chart.resize(width, height);
        }
    });
    resizeObserver.observe(container);

    state.chart = chart;
    state.candleSeries = candleSeries;
    state.ema50Series = ema50Series;
    state.ema200Series = ema200Series;
}

/** Set initial chart data */
function setChartData(candles, ema50, ema200, signals) {
    if (!state.candleSeries) return;

    // Set candlestick data
    state.candleSeries.setData(candles.map(c => ({
        time: c.time,
        open: c.open,
        high: c.high,
        low: c.low,
        close: c.close,
    })));

    // Set EMA 50 data
    const ema50Data = [];
    for (let i = 49; i < candles.length; i++) {
        if (ema50[i] !== undefined && !isNaN(ema50[i])) {
            ema50Data.push({ time: candles[i].time, value: ema50[i] });
        }
    }
    state.ema50Series.setData(ema50Data);

    // Set EMA 200 data
    const ema200Data = [];
    for (let i = 199; i < candles.length; i++) {
        if (ema200[i] !== undefined && !isNaN(ema200[i])) {
            ema200Data.push({ time: candles[i].time, value: ema200[i] });
        }
    }
    state.ema200Series.setData(ema200Data);

    // Set markers
    const markers = signals.map(sig => ({
        time: sig.time,
        position: sig.type === 'BUY' ? 'belowBar' : 'aboveBar',
        color: sig.type === 'BUY' ? '#00e676' : '#ff1744',
        shape: sig.type === 'BUY' ? 'arrowUp' : 'arrowDown',
        text: sig.type === 'BUY' ? 'BUY' : 'SELL',
    }));
    markers.sort((a, b) => a.time - b.time);
    state.candleSeries.setMarkers(markers);
}

/** Update the latest candle/tick on the chart */
function updateChart(candle, ema50Val, ema200Val, signals) {
    if (!state.candleSeries) return;

    // Update candlestick
    state.candleSeries.update({
        time: candle.time,
        open: candle.open,
        high: candle.high,
        low: candle.low,
        close: candle.close,
    });

    // Update EMA 50
    if (ema50Val !== undefined && !isNaN(ema50Val)) {
        state.ema50Series.update({ time: candle.time, value: ema50Val });
    }

    // Update EMA 200
    if (ema200Val !== undefined && !isNaN(ema200Val)) {
        state.ema200Series.update({ time: candle.time, value: ema200Val });
    }

    // Set markers (if signals list updated)
    const markers = signals.map(sig => ({
        time: sig.time,
        position: sig.type === 'BUY' ? 'belowBar' : 'aboveBar',
        color: sig.type === 'BUY' ? '#00e676' : '#ff1744',
        shape: sig.type === 'BUY' ? 'arrowUp' : 'arrowDown',
        text: sig.type === 'BUY' ? 'BUY' : 'SELL',
    }));
    markers.sort((a, b) => a.time - b.time);
    state.candleSeries.setMarkers(markers);
}

// ===== PRICE FORMATTING =====

function formatPrice(price) {
    if (price === 0 || isNaN(price)) return '--';
    if (price >= 10000) return price.toFixed(1);
    if (price >= 100) return price.toFixed(2);
    if (price >= 1) return price.toFixed(4);
    if (price >= 0.01) return price.toFixed(5);
    return price.toFixed(6);
}

function formatUSD(value) {
    if (isNaN(value)) return '$--';
    return '$' + value.toFixed(2);
}

// ===== 24H TICKER FETCH =====
// Fetches real 24h change % from Binance regardless of active exchange
async function fetch24hTicker(symbol) {
    try {
        const res = await fetch(`https://fapi.binance.com/fapi/v1/ticker/24hr?symbol=${symbol}`);
        if (!res.ok) throw new Error('Bad response');
        const data = await res.json();
        const pct = parseFloat(data.priceChangePercent);
        if (!isNaN(pct)) {
            state.ticker24h = pct;
            const el = document.getElementById('tickerChange');
            if (el) {
                el.textContent = (pct >= 0 ? '+' : '') + pct.toFixed(2) + '%';
                el.className = 'ticker-change ' + (pct >= 0 ? 'up' : 'down');
            }
        }
    } catch (e) {
        console.warn('24h ticker fetch failed:', e.message);
    }
}

// ===== DASHBOARD UPDATE =====

function updateDashboard(candles, ema50, ema200, rsi, atr, signals, settings) {
    const lastIdx = candles.length - 1;
    const currentClose = candles[lastIdx].close;

    // --- Price Ticker ---
    const tickerPrice = document.getElementById('tickerPrice');
    const tickerSymbol = document.getElementById('tickerSymbol');
    const tickerChange = document.getElementById('tickerChange');

    tickerSymbol.textContent = state.symbol;
    tickerPrice.textContent = formatPrice(currentClose);

    // Use cached 24h change if available, else estimate from loaded candles
    if (state.ticker24h !== undefined) {
        const pct = state.ticker24h;
        tickerChange.textContent = (pct >= 0 ? '+' : '') + pct.toFixed(2) + '%';
        tickerChange.className = 'ticker-change ' + (pct >= 0 ? 'up' : 'down');
    } else {
        const firstClose = candles[0].close;
        const changePct = ((currentClose - firstClose) / firstClose) * 100;
        tickerChange.textContent = (changePct >= 0 ? '+' : '') + changePct.toFixed(2) + '%';
        tickerChange.className = 'ticker-change ' + (changePct >= 0 ? 'up' : 'down');
    }

    // --- Market Trend ---
    const trendCard = document.getElementById('trendCard');
    const trendEl = document.getElementById('marketTrend');
    const isBullish = ema50[lastIdx] > ema200[lastIdx];

    trendCard.className = 'dash-card ' + (isBullish ? 'bullish' : 'bearish');
    trendEl.innerHTML = `<span class="trend-text ${isBullish ? 'bullish' : 'bearish'}">${isBullish ? '▲ BULLISH (UP)' : '▼ BEARISH (DOWN)'}</span>`;

    // --- Signal & Calculations ---
    const signalCard = document.getElementById('signalCard');
    const signalEl = document.getElementById('signalType');
    const entryEl = document.getElementById('entryPrice');
    const tpEl = document.getElementById('tpPrice');
    const slEl = document.getElementById('slPrice');
    const levEl = document.getElementById('leverage');
    const sizeEl = document.getElementById('positionSize');
    const rrEl = document.getElementById('riskReward');

    // Find the last signal
    const lastSignal = signals.length > 0 ? signals[signals.length - 1] : null;

    if (lastSignal) {
        const isBuy = lastSignal.type === 'BUY';
        signalEl.textContent = isBuy ? 'BUY (LONG)' : 'SELL (SHORT)';
        signalEl.className = 'dash-value signal-value mono ' + (isBuy ? 'buy' : 'sell');
        signalCard.className = 'dash-card signal-card ' + (isBuy ? 'buy' : 'sell');

        entryEl.textContent = formatPrice(lastSignal.entry);
        tpEl.textContent = formatPrice(lastSignal.tp);
        slEl.textContent = formatPrice(lastSignal.sl);
        levEl.textContent = lastSignal.leverage + 'x';
        sizeEl.textContent = formatUSD(lastSignal.positionSize);
        rrEl.textContent = '1 : ' + lastSignal.riskReward.toFixed(1);

        // Detect new signal (avoid duplicates from repainting)
        const signalKey = lastSignal.type + '_' + lastSignal.time;
        if (state.lastSignal !== signalKey) {
            if (!state.lastProcessedSignalTime || lastSignal.time >= state.lastProcessedSignalTime) {
                state.lastSignal = signalKey;
                state.lastProcessedSignalTime = lastSignal.time;
                showToast(lastSignal);
                addToHistory(lastSignal);
            }
        }
    } else {
        signalEl.textContent = 'WAITING';
        signalEl.className = 'dash-value signal-value waiting';
        signalCard.className = 'dash-card signal-card';

        entryEl.textContent = formatPrice(currentClose);
        tpEl.textContent = '--';
        slEl.textContent = '--';
        levEl.textContent = '--';
        sizeEl.textContent = '--';
        rrEl.textContent = '--';
    }

    // --- Live Indicators ---
    document.getElementById('ema50Val').textContent = formatPrice(ema50[lastIdx]);
    document.getElementById('ema200Val').textContent = formatPrice(ema200[lastIdx]);

    const rsiValue = rsi[lastIdx];
    const rsiEl = document.getElementById('rsiVal');
    rsiEl.textContent = rsiValue.toFixed(1);
    rsiEl.className = 'ind-value mono ' + (rsiValue > 70 ? 'rsi-high' : rsiValue < 30 ? 'rsi-low' : 'rsi-mid');

    document.getElementById('atrVal').textContent = formatPrice(atr[lastIdx]);
}

// ===== TOAST NOTIFICATION =====

function showToast(signal) {
    const toast = document.getElementById('signalToast');
    const toastIcon = document.getElementById('toastIcon');
    const toastTitle = document.getElementById('toastTitle');
    const toastMsg = document.getElementById('toastMsg');

    const isBuy = signal.type === 'BUY';
    toast.className = 'signal-toast visible ' + (isBuy ? 'buy' : 'sell');
    toastIcon.textContent = isBuy ? '▲' : '▼';
    toastTitle.textContent = isBuy ? '🟢 BUY SIGNAL' : '🔴 SELL SIGNAL';
    toastMsg.textContent = `${signal.type} @ ${formatPrice(signal.entry)} | TP: ${formatPrice(signal.tp)} | SL: ${formatPrice(signal.sl)}`;

    // Auto-hide after 8 seconds
    clearTimeout(state.toastTimer);
    state.toastTimer = setTimeout(() => {
        toast.className = 'signal-toast';
    }, 8000);
}

// ===== SIGNAL HISTORY =====

function addToHistory(signal) {
    state.signalHistory.unshift(signal);
    if (state.signalHistory.length > 20) state.signalHistory.pop();

    const container = document.getElementById('signalHistory');
    container.innerHTML = '';

    state.signalHistory.forEach(sig => {
        const date = new Date(sig.time * 1000);
        const timeStr = date.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });
        const dateStr = date.toLocaleDateString([], { month: 'short', day: 'numeric' });

        const item = document.createElement('div');
        item.className = 'history-item';
        item.innerHTML = `
            <span class="h-type ${sig.type === 'BUY' ? 'buy' : 'sell'}">${sig.type}</span>
            <span class="h-price">${formatPrice(sig.entry)}</span>
            <span class="h-time">${dateStr} ${timeStr}</span>
        `;
        container.appendChild(item);
    });
}

// ===== ERROR HANDLING =====

function showError(msg) {
    console.error('Error:', msg);
    const badge = document.getElementById('liveBadge');
    if (badge) badge.classList.add('error');
}

function hideError() {
    const badge = document.getElementById('liveBadge');
    if (badge) badge.classList.remove('error');
}

// ===== SETTINGS READER =====

function getSettings() {
    return {
        balance: parseFloat(document.getElementById('walletBalance').value) || 100,
        riskPct: parseFloat(document.getElementById('riskPercent').value) || 2,
        tpMultiplier: parseFloat(document.getElementById('tpMultiplier').value) || 2.0,
        slMultiplier: parseFloat(document.getElementById('slMultiplier').value) || 1.5,
    };
}

// ===== MULTI-EXCHANGE CLIENTS CONFIGURATION =====
const ExchangeClients = {
    binance: {
        name: 'Binance Futures',
        restUrl: (symbol, interval, limit) => {
            return `${API_ENDPOINTS[state.apiIndex]}?symbol=${symbol}&interval=${interval}&limit=${limit}`;
        },
        wsUrl: (symbol, interval) => {
            const wsBase = state.apiIndex === 0 
                ? 'wss://fstream.binance.com/ws' 
                : 'wss://stream.binance.com:9443/ws';
            return `${wsBase}/${symbol.toLowerCase()}@kline_${interval}`;
        },
        wsSubscribe: null,
        parseCandle: (msg) => {
            if (msg.e === 'kline' && msg.k) {
                const k = msg.k;
                return {
                    time: Math.floor(Number(k.t) / 1000),
                    open: parseFloat(k.o),
                    high: parseFloat(k.h),
                    low: parseFloat(k.l),
                    close: parseFloat(k.c),
                    volume: parseFloat(k.v),
                };
            }
            return null;
        },
        mapInterval: (tf) => tf,
        mapSymbol: (sym) => sym,
    },
    bybit: {
        name: 'Bybit Linear Perpetual',
        restUrl: (symbol, interval, limit) => {
            const mappedTf = ExchangeClients.bybit.mapInterval(interval);
            return `https://api.bybit.com/v5/market/kline?category=linear&symbol=${symbol}&interval=${mappedTf}&limit=${limit}`;
        },
        wsUrl: () => 'wss://stream.bybit.com/v5/public/linear',
        wsSubscribe: (symbol, interval) => {
            const mappedTf = ExchangeClients.bybit.mapInterval(interval);
            return {
                op: 'subscribe',
                args: [`kline.${mappedTf}.${symbol}`]
            };
        },
        parseCandle: (msg) => {
            if (msg.topic && msg.topic.startsWith('kline') && msg.data && msg.data.length > 0) {
                const k = msg.data[0];
                return {
                    time: Math.floor(Number(k.start) / 1000),
                    open: parseFloat(k.open),
                    high: parseFloat(k.high),
                    low: parseFloat(k.low),
                    close: parseFloat(k.close),
                    volume: parseFloat(k.volume),
                };
            }
            return null;
        },
        mapInterval: (tf) => {
            if (tf === '1m') return '1';
            if (tf === '5m') return '5';
            if (tf === '15m') return '15';
            if (tf === '1h') return '60';
            if (tf === '4h') return '240';
            if (tf === '1d') return 'D';
            return tf;
        },
        mapSymbol: (sym) => sym,
    },
    okx: {
        name: 'OKX Swap',
        restUrl: (symbol, interval, limit) => {
            const mappedSym = ExchangeClients.okx.mapSymbol(symbol);
            const mappedTf = ExchangeClients.okx.mapInterval(interval);
            return `https://www.okx.com/api/v5/market/candles?instId=${mappedSym}&bar=${mappedTf}&limit=${limit}`;
        },
        wsUrl: () => 'wss://ws.okx.com:8443/ws/v5/public',
        wsSubscribe: (symbol, interval) => {
            const mappedSym = ExchangeClients.okx.mapSymbol(symbol);
            const mappedTf = ExchangeClients.okx.mapInterval(interval);
            return {
                op: 'subscribe',
                args: [{
                    channel: `candle${mappedTf}`,
                    instId: mappedSym
                }]
            };
        },
        parseCandle: (msg) => {
            if (msg.arg && msg.arg.channel.startsWith('candle') && msg.data && msg.data.length > 0) {
                const k = msg.data[0];
                return {
                    time: Math.floor(Number(k[0]) / 1000),
                    open: parseFloat(k[1]),
                    high: parseFloat(k[2]),
                    low: parseFloat(k[3]),
                    close: parseFloat(k[4]),
                    volume: parseFloat(k[5]),
                };
            }
            return null;
        },
        mapInterval: (tf) => {
            if (tf === '1m') return '1m';
            if (tf === '5m') return '5m';
            if (tf === '15m') return '15m';
            if (tf === '1h') return '1H';
            if (tf === '4h') return '4H';
            if (tf === '1d') return '1D';
            return tf;
        },
        mapSymbol: (sym) => {
            const base = sym.replace('USDT', '');
            return `${base}-USDT-SWAP`;
        },
    },
    bitget: {
        name: 'Bitget USDT Perpetual',
        restUrl: (symbol, interval, limit) => {
            const mappedSym = ExchangeClients.bitget.mapSymbol(symbol);
            const mappedTf = ExchangeClients.bitget.mapInterval(interval);
            return `https://api.bitget.com/api/mix/v1/market/history-candles?symbol=${mappedSym}&granularity=${mappedTf}&limit=${limit}`;
        },
        wsUrl: () => 'wss://ws.bitget.com/mix/v1/websocket',
        wsSubscribe: (symbol, interval) => {
            const mappedSym = ExchangeClients.bitget.mapSymbol(symbol);
            const mappedTf = ExchangeClients.bitget.mapInterval(interval);
            return {
                op: 'subscribe',
                args: [{
                    instType: 'mc',
                    channel: `candle${mappedTf}`,
                    instId: mappedSym
                }]
            };
        },
        parseCandle: (msg) => {
            if (msg.arg && msg.arg.channel.startsWith('candle') && msg.data && msg.data.length > 0) {
                const k = msg.data[0];
                return {
                    time: Math.floor(Number(k[0]) / 1000),
                    open: parseFloat(k[1]),
                    high: parseFloat(k[2]),
                    low: parseFloat(k[3]),
                    close: parseFloat(k[4]),
                    volume: parseFloat(k[5]),
                };
            }
            return null;
        },
        mapInterval: (tf) => {
            if (tf === '1m') return '1m';
            if (tf === '5m') return '5m';
            if (tf === '15m') return '15m';
            if (tf === '1h') return '1h';
            if (tf === '4h') return '4h';
            if (tf === '1d') return '1d';
            return tf;
        },
        mapSymbol: (sym) => {
            return `${sym}_UMCBL`;
        },
    }
};

// ===== WEBSOCKET CONNECTION =====

function connectWebSocket() {
    if (state.ws) {
        state.wsIntentionalClose = true;
        try {
            state.ws.close();
        } catch (e) {
            console.error('Error closing WebSocket:', e);
        }
        state.ws = null;
        state.wsIntentionalClose = false;
    }

    const exch = ExchangeClients[state.activeExchange];
    if (!exch) return;

    // Get WebSocket URL (could be function or symbol dependent)
    const wsUrl = typeof exch.wsUrl === 'function' 
        ? exch.wsUrl(state.symbol, state.interval) 
        : exch.wsUrl;

    console.log(`Connecting to WebSocket [${state.activeExchange}]: ${wsUrl}`);
    const ws = new WebSocket(wsUrl);

    ws.onopen = () => {
        console.log(`WebSocket connected successfully to [${state.activeExchange}]`);
        // Connection successful — clear any error banner and reset reconnect count
        state.wsReconnectCount = 0;
        hideError();

        // Send subscribe message if this exchange requires one
        if (exch.wsSubscribe) {
            const subMsg = exch.wsSubscribe(state.symbol, state.interval);
            console.log(`Subscribing to WebSocket topic for [${state.activeExchange}]:`, subMsg);
            ws.send(JSON.stringify(subMsg));
        }
    };

    let msgCount = 0;
    ws.onmessage = (event) => {
        try {
            msgCount++;
            const data = JSON.parse(event.data);
            if (msgCount <= 5) {
                console.log(`WebSocket raw message #${msgCount}:`, data);
            }
            const parsedCandle = exch.parseCandle(data);
            if (parsedCandle) {
                if (msgCount <= 5) {
                    console.log(`Successfully parsed WebSocket candle #${msgCount}:`, parsedCandle);
                }
                handleParsedWebSocketKline(parsedCandle);
            }
        } catch (err) {
            console.error('Error parsing WebSocket message:', err);
        }
    };

    ws.onerror = (err) => {
        console.error('WebSocket error occurred:', err);
        // Don't show error here — onclose will always fire after onerror
    };

    ws.onclose = (event) => {
        console.warn(`WebSocket connection closed. Code: ${event.code}, Reason: ${event.reason || 'None'}`);
        // Ignore if this was an intentional close (exchange switch, loadData reset, etc.)
        if (state.wsIntentionalClose) return;
        if (state.ws === ws) {
            state.ws = null;
            state.wsReconnectCount++;
            // Auto reconnect after 5s if tab is visible
            if (!document.hidden) {
                // Only show the error banner after 2 failed attempts
                // (first close is often just the initial connection handshake on file:// URLs)
                if (state.wsReconnectCount > 2) {
                    showError('Stream disconnected — reconnecting…');
                }
                setTimeout(() => {
                    if (!state.ws) connectWebSocket();
                }, 5000);
            }
        }
    };

    state.ws = ws;
}

function handleParsedWebSocketKline(candle) {
    if (!state.candles || state.candles.length === 0) return;

    const lastCandle = state.candles[state.candles.length - 1];
    
    // Log occasionally or format clearly to help with debug in inspect devtools
    if (Math.random() < 0.1 || candle.time > lastCandle.time) {
        console.log(`[WS Tick] Candle Time: ${candle.time}, Last Candle Time: ${lastCandle.time}, Symbol: ${state.symbol}, Close Price: ${candle.close}`);
    }

    if (candle.time === lastCandle.time) {
        // Update current candle
        state.candles[state.candles.length - 1] = candle;
    } else if (candle.time > lastCandle.time) {
        // Append new candle
        state.candles.push(candle);
        if (state.candles.length > MAX_CANDLES) {
            state.candles.shift();
        }
    } else {
        // Out of order or old message, ignore
        return;
    }

    // Recalculate indicators and signals
    const closes = state.candles.map(c => c.close);
    const highs = state.candles.map(c => c.high);
    const lows = state.candles.map(c => c.low);

    const ema50 = calcEMA(closes, 50);
    const ema200 = calcEMA(closes, 200);
    const rsi = calcRSI(closes, 14);
    const atr = calcATR(highs, lows, closes, 14);

    const settings = getSettings();
    const signals = generateSignals(state.candles, ema50, ema200, rsi, atr, settings);

    // Update chart and dashboard
    const updatedLastCandle = state.candles[state.candles.length - 1];
    updateChart(updatedLastCandle, ema50[ema50.length - 1], ema200[ema200.length - 1], signals);
    updateDashboard(state.candles, ema50, ema200, rsi, atr, signals, settings);
}

// ===== MAIN DATA PIPELINE =====

async function loadData() {
    if (state.isLoading) return;
    state.isLoading = true;
    state.wsReconnectCount = 0; // Reset reconnect grace counter on fresh load

    // Close existing WebSocket intentionally to prevent async updates during history loading
    if (state.ws) {
        state.wsIntentionalClose = true;
        try {
            state.ws.close();
        } catch (e) {}
        state.ws = null;
        state.wsIntentionalClose = false;
    }

    try {
        // 1. Fetch candles from Binance
        const candles = await fetchKlines(state.symbol, state.interval, MAX_CANDLES);
        state.candles = candles;

        // 2. Extract price arrays
        const closes = candles.map(c => c.close);
        const highs = candles.map(c => c.high);
        const lows = candles.map(c => c.low);

        // 3. Calculate indicators
        const ema50 = calcEMA(closes, 50);
        const ema200 = calcEMA(closes, 200);
        const rsi = calcRSI(closes, 14);
        const atr = calcATR(highs, lows, closes, 14);

        // 4. Generate signals
        const settings = getSettings();
        const signals = generateSignals(candles, ema50, ema200, rsi, atr, settings);

        // 5. Update chart
        setChartData(candles, ema50, ema200, signals);

        // 6. Update dashboard
        updateDashboard(candles, ema50, ema200, rsi, atr, signals, settings);

        // 7. Hide loading & errors
        document.getElementById('chartLoading').classList.add('hidden');
        hideError();

        // 8. Connect to WebSocket for real-time updates
        connectWebSocket();

        // 9. Fetch accurate 24h price change (async, updates ticker when ready)
        fetch24hTicker(state.symbol);
    } catch (err) {
        console.error('Data load failed:', err);
        showError('Could not reach exchange API. Check your connection and retry.');
    } finally {
        state.isLoading = false;
    }
}

// ===== EVENT LISTENERS =====

function setupEventListeners() {
    // Symbol selector
    document.getElementById('symbolSelect').addEventListener('change', (e) => {
        state.symbol = e.target.value;
        state.lastSignal = null;
        state.lastProcessedSignalTime = null;
        state.signalHistory = [];
        state.apiIndex = 0;
        state.ticker24h = undefined; // Reset 24h cache for new symbol
        document.getElementById('signalHistory').innerHTML = '<div class="history-empty">No signals yet</div>';
        document.getElementById('chartLoading').classList.remove('hidden');
        loadData();
    });

    // Timeframe buttons
    document.getElementById('tfButtons').addEventListener('click', (e) => {
        const btn = e.target.closest('button[data-tf]');
        if (!btn) return;

        // Prevent re-loading the same timeframe
        if (btn.dataset.tf === state.interval) return;

        // Update active state
        document.querySelectorAll('.tf-buttons button').forEach(b => b.classList.remove('active'));
        btn.classList.add('active');

        state.interval = btn.dataset.tf;
        state.lastSignal = null;
        state.lastProcessedSignalTime = null;
        state.signalHistory = [];
        document.getElementById('signalHistory').innerHTML = '<div class="history-empty">No signals yet</div>';
        document.getElementById('chartLoading').classList.remove('hidden');
        loadData();
    });

    // Settings changes — recalculate on change
    ['walletBalance', 'riskPercent', 'tpMultiplier', 'slMultiplier'].forEach(id => {
        document.getElementById(id).addEventListener('change', () => {
            if (state.candles.length > 0) {
                // Recalculate with existing data
                const candles = state.candles;
                const closes = candles.map(c => c.close);
                const highs = candles.map(c => c.high);
                const lows = candles.map(c => c.low);

                const ema50 = calcEMA(closes, 50);
                const ema200 = calcEMA(closes, 200);
                const rsi = calcRSI(closes, 14);
                const atr = calcATR(highs, lows, closes, 14);

                const settings = getSettings();
                const signals = generateSignals(candles, ema50, ema200, rsi, atr, settings);

                setChartData(candles, ema50, ema200, signals);
                updateDashboard(candles, ema50, ema200, rsi, atr, signals, settings);
            }
        });
    });

    // Toast close button
    document.getElementById('toastClose').addEventListener('click', () => {
        document.getElementById('signalToast').className = 'signal-toast';
    });

    // Error retry button
    const errorRetryBtn = document.getElementById('errorRetry');
    if (errorRetryBtn) {
        errorRetryBtn.addEventListener('click', () => {
            state.apiIndex = 0; // Reset API endpoint
            loadData();
        });
    }

    // Exchange Card selector
    document.querySelectorAll('.exchange-card').forEach(card => {
        card.addEventListener('click', () => {
            document.querySelectorAll('.exchange-card').forEach(c => c.classList.remove('active'));
            card.classList.add('active');
        });
    });

    // Login Form submit
    document.getElementById('loginForm').addEventListener('submit', (e) => {
        e.preventDefault();

        const activeCard = document.querySelector('.exchange-card.active');
        if (activeCard) {
            state.activeExchange = activeCard.dataset.exchange;
        }

        // Hide login screen, show main application
        document.getElementById('loginScreen').classList.add('hidden');
        document.getElementById('mainApp').classList.remove('hidden');
        document.getElementById('chartLoading').classList.remove('hidden');

        // Reset signal tracking states
        state.lastSignal = null;
        state.lastProcessedSignalTime = null;
        state.signalHistory = [];
        document.getElementById('signalHistory').innerHTML = '<div class="history-empty">No signals yet</div>';

        // Initialize Lightweight Charts once visible
        initChart();
        loadData();
    });

    // Switch Exchange button
    document.getElementById('btnSwitchExchange').addEventListener('click', () => {
        // Disconnect WebSocket intentionally (suppress auto-reconnect)
        if (state.ws) {
            state.wsIntentionalClose = true;
            try {
                state.ws.close();
            } catch (e) {}
            state.ws = null;
            state.wsIntentionalClose = false;
        }

        // Reset all state
        state.candles = [];
        state.lastSignal = null;
        state.lastProcessedSignalTime = null;
        state.wsReconnectCount = 0;
        state.apiIndex = 0;
        hideError();

        // Toggle UI panels
        document.getElementById('mainApp').classList.add('hidden');
        document.getElementById('loginScreen').classList.remove('hidden');
    });
}

// ===== INITIALIZATION =====

function init() {
    setupEventListeners();

    // Pause WebSocket when tab is not visible (save bandwidth and connection limits)
    document.addEventListener('visibilitychange', () => {
        // Do nothing if we are on the login screen
        if (document.getElementById('mainApp').classList.contains('hidden')) {
            return;
        }

        if (document.hidden) {
            if (state.ws) {
                try {
                    state.ws.close();
                } catch (e) {}
                state.ws = null;
            }
        } else {
            loadData(); // Re-fetch history and open WebSocket
        }
    });
}

// Start the application
document.addEventListener('DOMContentLoaded', init);
