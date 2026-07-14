import { PitchDetector } from "./pitchy.js";

const CONFIG = {
  clarityMin: 0.85, // 有効ピッチとみなすclarity下限（実機調整値）
  pitchyPeakThreshold: 0.9, // Pitchy内部の候補ピーク選択は厳しめに維持
  gateRms: 0.006, // アタック検知の音量ゲート（標準感度）
  silenceRms: 0.0025, // 無音とみなすRMS（標準感度）
  lockStableMs: 70, // この時間、ピッチが安定して初めてロック
  lockStabilityCents: 15, // ロック判定中に許すピッチ変動幅
  lockMinSamples: 3, // 低フレームレート端末での誤ロック防止
  holdMs: 200, // 目標帯での保持時間 → ⭕
  overHoldMs: 150, // 目標帯超過の継続時間 → 「深い」
  silenceMs: 150, // 無音がこの時間続いたらリリース扱い
  resultMs: 700, // 判定表示の維持時間
  toleranceCents: 20, // 許容幅±（設定で15/20/30切替）
  targets: { half: 100, whole: 200, oneHalf: 300 }, // セント
  clampMinCents: -120, // f0比でこの範囲外の検出値は外れ値として無視
  clampMaxCents: 420,
  jumpRejectCents: 120, // 前フレーム比これ以上の跳びは無視（オクターブ誤検出対策）
  jumpConfirmCents: 30, // 急速な実ベンドを再捕捉する確認フレーム間の許容幅
  smoothing: 0.4, // 表示値のEMA係数
  centsComparisonEpsilon: 0.000001,
  minPitchHz: 70, // 誤ロックを避けるギター実用音域の下限
  maxPitchHz: 1600, // 1音半ベンドを含むギター実用音域の上限

  audioFftSize: 2048,
  audioResumeTimeoutMs: 1500,
  historySize: 10,
  meterMaxDefault: 250,
  meterMaxOneHalf: 350,
  concertAHz: 440,
  midiA4: 69,
  semitonesPerOctave: 12,
  centsPerOctave: 1200,
  defaultTarget: "whole",
  gateRmsLevels: {
    low: { gateRms: 0.012, silenceRms: 0.004 },
    standard: { gateRms: 0.006, silenceRms: 0.0025 },
    high: { gateRms: 0.003, silenceRms: 0.0015 },
  },
};

const STATES = Object.freeze({
  WAIT_MIC: "WAIT_MIC",
  IDLE: "IDLE",
  LOCKED: "LOCKED",
  RESULT: "RESULT",
});

const RESULT_META = Object.freeze({
  success: { overlay: "⭕", history: "○", spoken: "成功" },
  shallow: { overlay: "浅い", history: "浅", spoken: "浅い" },
  over: { overlay: "深い", history: "深", spoken: "深い" },
});

const TARGET_LABELS = Object.freeze({
  half: "半音",
  whole: "1音",
  oneHalf: "1音半",
});

const NOTE_NAMES = Object.freeze([
  "C",
  "C♯",
  "D",
  "D♯",
  "E",
  "F",
  "F♯",
  "G",
  "G♯",
  "A",
  "A♯",
  "B",
]);

const app = document.querySelector("#app");
const micButton = document.querySelector("#mic-button");
const settingsButton = document.querySelector("#settings-button");
const settingsDialog = document.querySelector("#settings-dialog");
const settingsCloseButton = document.querySelector("#settings-close");
const hintLine = document.querySelector("#hint-line");
const noteOutput = document.querySelector("#note-output");
const centsOutput = document.querySelector("#cents-output");
const meter = document.querySelector("#meter");
const scaleMaxLabel = document.querySelector("#scale-max-label");
const scaleTicks = [...document.querySelectorAll("[data-tick-cents]")];
const resultOverlay = document.querySelector("#result-overlay");
const resultLive = document.querySelector("#result-live");
const historyList = document.querySelector("#history-list");
const errorMessage = document.querySelector("#error-message");
const targetButtons = [...document.querySelectorAll("[data-target]")];
const toleranceButtons = [...document.querySelectorAll("[data-tolerance]")];
const sensitivityButtons = [...document.querySelectorAll("[data-sensitivity]")];
const debugPanel = document.querySelector("#debug-panel");
const debugPitch = document.querySelector("#debug-pitch");
const debugClarity = document.querySelector("#debug-clarity");
const debugRms = document.querySelector("#debug-rms");
const debugState = document.querySelector("#debug-state");
const debugGate = document.querySelector("#debug-gate");
const debugContext = document.querySelector("#debug-context");
const debugTrack = document.querySelector("#debug-track");
const supportsModalDialog = typeof settingsDialog.showModal === "function";

let state = STATES.WAIT_MIC;
let currentTargetKey = CONFIG.defaultTarget;
let currentToleranceCents = CONFIG.toleranceCents;
let currentGateRms = CONFIG.gateRms;
let currentSilenceRms = CONFIG.silenceRms;
let meterMaxCents = CONFIG.meterMaxDefault;

let audioContext = null;
let mediaStream = null;
let sourceNode = null;
let analyserNode = null;
let detector = null;
let waveformBuffer = null;
let animationFrameId = null;
let microphoneActive = false;
let microphonePending = false;
let microphoneRequestId = 0;
let lastFrameAt = null;

let rawPitchHz = 0;
let rawClarity = 0;
let rawRms = 0;
let lockCandidates = [];
let basePitchHz = null;
let lastAcceptedCents = 0;
let pendingJumpCents = null;
let smoothedCents = 0;
let targetHoldElapsedMs = 0;
let overElapsedMs = 0;
let peakCentsInAttempt = 0;
let silenceElapsedMs = 0;
let clarityLostElapsedMs = 0;
let resultStartedAt = 0;
let resultSilenceElapsedMs = 0;
let resultClarityLostElapsedMs = 0;
let history = [];

const debugEnabled = new URLSearchParams(window.location.search).get("debug") === "1";
debugPanel.hidden = !debugEnabled;

function setState(nextState) {
  state = nextState;
  app.dataset.state = nextState;
  debugState.textContent = nextState;
  updateHint();
}

function updateHint() {
  if (state === STATES.WAIT_MIC) {
    hintLine.textContent = "マイクを開始";
  } else if (state === STATES.IDLE) {
    hintLine.textContent = "弦を弾く";
  } else if (state === STATES.LOCKED) {
    hintLine.textContent = `${TARGET_LABELS[currentTargetKey]}上げる`;
  } else {
    hintLine.textContent = "";
  }
}

function isFinitePitch(pitchHz, clarity) {
  return (
    Number.isFinite(pitchHz) &&
    pitchHz > 0 &&
    Number.isFinite(clarity) &&
    clarity >= CONFIG.clarityMin
  );
}

function isLockablePitch(pitchHz, clarity) {
  return (
    isFinitePitch(pitchHz, clarity) &&
    pitchHz >= CONFIG.minPitchHz &&
    pitchHz <= CONFIG.maxPitchHz
  );
}

function calculateRms(buffer) {
  let sumOfSquares = 0;

  for (const sample of buffer) {
    sumOfSquares += sample * sample;
  }

  return Math.sqrt(sumOfSquares / buffer.length);
}

function frequencyToCents(frequencyHz, referenceHz) {
  return CONFIG.centsPerOctave * Math.log2(frequencyHz / referenceHz);
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const middle = Math.floor(sorted.length / 2);

  if (sorted.length % 2 === 0) {
    return (sorted[middle - 1] + sorted[middle]) / 2;
  }

  return sorted[middle];
}

function frequencyToNoteName(frequencyHz) {
  const midiNumber = Math.round(
    CONFIG.midiA4 +
      CONFIG.semitonesPerOctave * Math.log2(frequencyHz / CONFIG.concertAHz),
  );
  const noteIndex =
    ((midiNumber % CONFIG.semitonesPerOctave) + CONFIG.semitonesPerOctave) %
    CONFIG.semitonesPerOctave;
  const octave = Math.floor(midiNumber / CONFIG.semitonesPerOctave) - 1;

  return `${NOTE_NAMES[noteIndex]}${octave}`;
}

function formatCents(cents) {
  const rounded = Math.round(cents);

  if (rounded < 0) {
    return `−${Math.abs(rounded)}¢`;
  }

  return `+${rounded}¢`;
}

function centsAriaText(cents) {
  const rounded = Math.round(cents);

  if (rounded < 0) {
    return `マイナス${Math.abs(rounded)}セント`;
  }

  return `プラス${rounded}セント`;
}

function clamp(value, minimum, maximum) {
  return Math.min(Math.max(value, minimum), maximum);
}

function updateMeterDisplay(cents) {
  const visibleCents = clamp(cents, 0, meterMaxCents);
  const visiblePercent = (visibleCents / meterMaxCents) * 100;

  app.style.setProperty("--meter-percent", `${visiblePercent}%`);
  centsOutput.textContent = formatCents(cents);
  meter.setAttribute("aria-valuemax", String(meterMaxCents));
  meter.setAttribute("aria-valuenow", String(Math.round(visibleCents)));
  meter.setAttribute("aria-valuetext", centsAriaText(cents));
}

function updateMeterScale() {
  const targetCents = CONFIG.targets[currentTargetKey];
  meterMaxCents =
    currentTargetKey === "oneHalf" ? CONFIG.meterMaxOneHalf : CONFIG.meterMaxDefault;
  const targetLow = clamp(targetCents - currentToleranceCents, 0, meterMaxCents);
  const targetHigh = clamp(targetCents + currentToleranceCents, 0, meterMaxCents);
  const targetLowPercent = (targetLow / meterMaxCents) * 100;
  const targetBandPercent = ((targetHigh - targetLow) / meterMaxCents) * 100;

  app.style.setProperty("--target-low-percent", `${targetLowPercent}%`);
  app.style.setProperty("--target-band-percent", `${targetBandPercent}%`);
  scaleMaxLabel.textContent = `+${meterMaxCents}`;

  for (const tick of scaleTicks) {
    const tickCents = Number(tick.dataset.tickCents);
    tick.hidden = tickCents >= meterMaxCents;

    if (!tick.hidden) {
      tick.style.bottom = `${(tickCents / meterMaxCents) * 100}%`;
    }
  }

  updateMeterDisplay(smoothedCents);
}

function updatePressedButtons(buttons, activeButton) {
  for (const button of buttons) {
    button.setAttribute("aria-pressed", String(button === activeButton));
  }
}

function setError(message = "") {
  errorMessage.textContent = message;
}

function setMicrophoneButton({ active, disabled = false, label, busy = false }) {
  micButton.disabled = disabled;
  micButton.textContent = label;
  micButton.setAttribute("aria-pressed", String(active));
  micButton.setAttribute("aria-busy", String(busy));
}

function clearResultOverlay() {
  resultOverlay.classList.remove("is-visible");
  resultOverlay.removeAttribute("data-result");
  resultOverlay.textContent = "";
}

function resetAttemptTracking() {
  lockCandidates = [];
  basePitchHz = null;
  lastAcceptedCents = 0;
  pendingJumpCents = null;
  smoothedCents = 0;
  targetHoldElapsedMs = 0;
  overElapsedMs = 0;
  peakCentsInAttempt = 0;
  silenceElapsedMs = 0;
  clarityLostElapsedMs = 0;
  resultSilenceElapsedMs = 0;
  resultClarityLostElapsedMs = 0;
}

function enterIdle() {
  resetAttemptTracking();
  clearResultOverlay();
  noteOutput.textContent = "—";
  updateMeterDisplay(0);
  lastFrameAt = null;
  setState(STATES.IDLE);
}

function enterLocked(lockedPitchHz) {
  resetAttemptTracking();
  basePitchHz = lockedPitchHz;
  noteOutput.textContent = frequencyToNoteName(lockedPitchHz);
  updateMeterDisplay(0);
  lastFrameAt = null;
  setState(STATES.LOCKED);
}

function renderHistory() {
  const fragment = document.createDocumentFragment();

  for (let index = 0; index < CONFIG.historySize; index += 1) {
    const item = document.createElement("li");
    const dot = document.createElement("span");
    const result = history[index];

    dot.className = "history-dot";

    if (result) {
      const meta = RESULT_META[result];
      dot.dataset.result = result;
      dot.textContent = meta.history;
      item.setAttribute("aria-label", `${index + 1}件目: ${meta.spoken}`);
    } else {
      dot.textContent = "·";
      item.setAttribute("aria-hidden", "true");
    }

    item.append(dot);
    fragment.append(item);
  }

  historyList.replaceChildren(fragment);
}

function enterResult(result, now) {
  const meta = RESULT_META[result];
  const peakText = formatCents(peakCentsInAttempt);

  history = [...history, result].slice(-CONFIG.historySize);
  renderHistory();

  resultOverlay.dataset.result = result;
  resultOverlay.textContent =
    result === "success" ? meta.overlay : `${meta.overlay} ${peakText}`;
  resultOverlay.classList.add("is-visible");

  resultLive.textContent = "";
  queueMicrotask(() => {
    resultLive.textContent =
      result === "success"
        ? `判定: ${meta.spoken}`
        : `判定: ${meta.spoken} 最高 ${centsAriaText(peakCentsInAttempt)}`;
  });

  resultStartedAt = now;
  resultSilenceElapsedMs = 0;
  resultClarityLostElapsedMs = 0;
  lastFrameAt = now;
  setState(STATES.RESULT);
}

function processIdleFrame(pitchHz, clarity, rms, now) {
  if (rms < currentGateRms || !isLockablePitch(pitchHz, clarity)) {
    lockCandidates = [];
    return;
  }

  lockCandidates.push({ t: now, hz: pitchHz });

  const pitches = lockCandidates.map((candidate) => candidate.hz);
  const spreadCents = frequencyToCents(
    Math.max(...pitches),
    Math.min(...pitches),
  );

  if (spreadCents > CONFIG.lockStabilityCents) {
    lockCandidates = [{ t: now, hz: pitchHz }];
    return;
  }

  const spanMs = now - lockCandidates[0].t;

  if (
    spanMs >= CONFIG.lockStableMs &&
    lockCandidates.length >= CONFIG.lockMinSamples
  ) {
    enterLocked(median(pitches));
  }
}

function filterTrackedCents(pitchHz) {
  const candidateCents = frequencyToCents(pitchHz, basePitchHz);

  if (
    !Number.isFinite(candidateCents) ||
    candidateCents < CONFIG.clampMinCents ||
    candidateCents > CONFIG.clampMaxCents
  ) {
    pendingJumpCents = null;
    return null;
  }

  const jumpDistance = Math.abs(candidateCents - lastAcceptedCents);
  const jumpedFromLastAccepted =
    jumpDistance + CONFIG.centsComparisonEpsilon >= CONFIG.jumpRejectCents;

  if (jumpedFromLastAccepted) {
    const confirmsPreviousFrame =
      pendingJumpCents !== null &&
      Math.abs(candidateCents - pendingJumpCents) <= CONFIG.jumpConfirmCents;

    if (!confirmsPreviousFrame) {
      pendingJumpCents = candidateCents;
      return null;
    }
  }

  lastAcceptedCents = candidateCents;
  pendingJumpCents = null;
  return candidateCents;
}

function processLockedFrame(pitchHz, clarity, rms, deltaMs, now) {
  const validPitch = isFinitePitch(pitchHz, clarity);
  const silent = rms < currentSilenceRms;

  silenceElapsedMs = silent ? silenceElapsedMs + deltaMs : 0;
  clarityLostElapsedMs = validPitch ? 0 : clarityLostElapsedMs + deltaMs;

  if (
    silenceElapsedMs >= CONFIG.silenceMs ||
    clarityLostElapsedMs >= CONFIG.silenceMs
  ) {
    enterResult("shallow", now);
    return;
  }

  if (!validPitch || silent) {
    pendingJumpCents = null;
    overElapsedMs = 0;
    return;
  }

  const acceptedCents = filterTrackedCents(pitchHz);

  if (acceptedCents === null) {
    overElapsedMs = 0;
    return;
  }

  peakCentsInAttempt = Math.max(peakCentsInAttempt, acceptedCents);

  smoothedCents =
    CONFIG.smoothing * acceptedCents + (1 - CONFIG.smoothing) * smoothedCents;
  updateMeterDisplay(smoothedCents);

  const targetCents = CONFIG.targets[currentTargetKey];
  const targetLow = targetCents - currentToleranceCents;
  const targetHigh = targetCents + currentToleranceCents;

  if (acceptedCents >= targetLow && acceptedCents <= targetHigh) {
    targetHoldElapsedMs += deltaMs;
  }

  overElapsedMs =
    acceptedCents > targetHigh ? overElapsedMs + deltaMs : 0;

  if (targetHoldElapsedMs >= CONFIG.holdMs) {
    enterResult("success", now);
    return;
  }

  if (overElapsedMs >= CONFIG.overHoldMs) {
    enterResult("over", now);
  }
}

function processResultFrame(pitchHz, clarity, rms, deltaMs, now) {
  const validPitch = isFinitePitch(pitchHz, clarity);
  const silent = rms < currentSilenceRms;
  const resultElapsedMs = now - resultStartedAt;

  resultSilenceElapsedMs = silent ? resultSilenceElapsedMs + deltaMs : 0;
  resultClarityLostElapsedMs = validPitch ? 0 : resultClarityLostElapsedMs + deltaMs;

  if (resultElapsedMs >= CONFIG.resultMs) {
    resultOverlay.classList.remove("is-visible");
  }

  const released =
    resultSilenceElapsedMs >= CONFIG.silenceMs ||
    resultClarityLostElapsedMs >= CONFIG.silenceMs;

  if (resultElapsedMs >= CONFIG.resultMs && released) {
    enterIdle();
  }
}

function updateDebugPanel() {
  if (!debugEnabled) {
    return;
  }

  debugPitch.textContent = `${rawPitchHz.toFixed(1)} Hz`;
  debugClarity.textContent = rawClarity.toFixed(3);
  debugRms.textContent = rawRms.toFixed(4);
  debugState.textContent = state;
  debugGate.textContent = `${currentGateRms.toFixed(4)}/${currentSilenceRms.toFixed(4)}`;
  const contextTime = Number.isFinite(audioContext?.currentTime)
    ? audioContext.currentTime.toFixed(1)
    : "—";
  debugContext.textContent = audioContext
    ? `${audioContext.state}/${contextTime}`
    : "—";

  const track = mediaStream?.getAudioTracks()[0];
  debugTrack.textContent = track
    ? track.readyState === "live" && track.muted
      ? "live/muted"
      : track.readyState
    : "—";
}

function getActiveAudioTrack() {
  return mediaStream?.getAudioTracks()[0] ?? null;
}

function isAudioInputReady() {
  const track = getActiveAudioTrack();

  return (
    audioContext?.state === "running" &&
    track?.readyState === "live" &&
    !track.muted
  );
}

async function resumeAudioContext(context) {
  if (!context || context.state === "closed") {
    return false;
  }

  if (context.state === "running") {
    return true;
  }

  let timeoutId = null;

  try {
    await Promise.race([
      context.resume(),
      new Promise((resolve) => {
        timeoutId = window.setTimeout(resolve, CONFIG.audioResumeTimeoutMs);
      }),
    ]);
  } catch {
    // The state check below handles rejected resume attempts uniformly.
  } finally {
    if (timeoutId !== null) {
      window.clearTimeout(timeoutId);
    }
  }

  return context.state === "running";
}

function reconcileActiveAudioInput() {
  updateDebugPanel();

  if (!microphoneActive || microphonePending) {
    return false;
  }

  if (audioContext?.state !== "running") {
    stopAnalysisLoop();
    setError("音声入力を再開してください");
    setMicrophoneButton({
      active: true,
      label: "マイク再開",
    });
    return false;
  }

  setMicrophoneButton({
    active: true,
    label: "マイク停止",
  });

  if (!isAudioInputReady()) {
    stopAnalysisLoop();
    setError("マイク入力が一時停止しています");
    return false;
  }

  setError();
  lastFrameAt = null;
  startAnalysisLoop();
  return true;
}

function startAnalysisLoop() {
  if (
    animationFrameId !== null ||
    !microphoneActive ||
    document.hidden ||
    !analyserNode ||
    !waveformBuffer ||
    !detector ||
    !isAudioInputReady()
  ) {
    return;
  }

  animationFrameId = requestAnimationFrame(analyseFrame);
}

function stopAnalysisLoop() {
  if (animationFrameId !== null) {
    cancelAnimationFrame(animationFrameId);
    animationFrameId = null;
  }

  lastFrameAt = null;
  lockCandidates = [];
}

function analyseFrame(now) {
  animationFrameId = null;

  if (
    !microphoneActive ||
    !analyserNode ||
    !waveformBuffer ||
    !detector ||
    !isAudioInputReady()
  ) {
    updateDebugPanel();
    return;
  }

  analyserNode.getFloatTimeDomainData(waveformBuffer);
  rawRms = calculateRms(waveformBuffer);

  try {
    const [pitchHz, clarity] = detector.findPitch(waveformBuffer, audioContext.sampleRate);
    rawPitchHz = Number.isFinite(pitchHz) && pitchHz > 0 ? pitchHz : 0;
    rawClarity = Number.isFinite(clarity) ? clamp(clarity, 0, 1) : 0;
  } catch {
    rawPitchHz = 0;
    rawClarity = 0;
  }

  const deltaMs = lastFrameAt === null ? 0 : Math.max(0, now - lastFrameAt);
  lastFrameAt = now;

  if (state === STATES.IDLE) {
    processIdleFrame(rawPitchHz, rawClarity, rawRms, now);
  } else if (state === STATES.LOCKED) {
    processLockedFrame(rawPitchHz, rawClarity, rawRms, deltaMs, now);
  } else if (state === STATES.RESULT) {
    processResultFrame(rawPitchHz, rawClarity, rawRms, deltaMs, now);
  }

  updateDebugPanel();
  startAnalysisLoop();
}

async function disposeAudioResources({ context, stream, source, analyser }) {
  context?.removeEventListener("statechange", handleAudioContextStateChange);

  try {
    source?.disconnect();
  } catch {
    // The node may already be disconnected by the browser.
  }

  try {
    analyser?.disconnect();
  } catch {
    // The node may already be disconnected by the browser.
  }

  for (const track of stream?.getTracks() ?? []) {
    track.stop();
  }

  if (context && context.state !== "closed") {
    try {
      await context.close();
    } catch {
      // Closing is best-effort during teardown.
    }
  }
}

async function releaseAudioResources() {
  const resources = {
    context: audioContext,
    stream: mediaStream,
    source: sourceNode,
    analyser: analyserNode,
  };

  audioContext = null;
  mediaStream = null;
  sourceNode = null;
  analyserNode = null;
  detector = null;
  waveformBuffer = null;

  await disposeAudioResources(resources);
}

function resetToWaitMic() {
  resetAttemptTracking();
  clearResultOverlay();
  noteOutput.textContent = "—";
  updateMeterDisplay(0);
  rawPitchHz = 0;
  rawClarity = 0;
  rawRms = 0;
  updateDebugPanel();
  setState(STATES.WAIT_MIC);
}

function microphoneErrorMessage(error) {
  if (error?.name === "NotAllowedError" || error?.name === "SecurityError") {
    return "マイクの使用を許可してください";
  }

  if (error?.name === "NotFoundError") {
    return "マイクが見つかりません";
  }

  return "マイクを開始できませんでした";
}

async function startMicrophone() {
  if (microphonePending || microphoneActive) {
    return;
  }

  setError();

  if (!window.isSecureContext) {
    setError("マイクを使うにはHTTPSで開いてください");
    return;
  }

  if (!navigator.mediaDevices?.getUserMedia) {
    setError("このブラウザはマイク入力に対応していません");
    return;
  }

  const AudioContextClass = window.AudioContext ?? window.webkitAudioContext;

  if (!AudioContextClass) {
    setError("このブラウザは音声解析に対応していません");
    return;
  }

  microphonePending = true;
  const requestId = ++microphoneRequestId;
  let pendingContext = null;
  let pendingStream = null;
  let pendingSource = null;
  let pendingAnalyser = null;
  let resourcesCommitted = false;

  setMicrophoneButton({
    active: false,
    disabled: true,
    label: "待機中…",
    busy: true,
  });

  try {
    // iOS Safari requires construction/resume in the direct click call stack.
    pendingContext = new AudioContextClass();
    await resumeAudioContext(pendingContext);

    if (requestId !== microphoneRequestId) {
      await disposeAudioResources({
        context: pendingContext,
        stream: pendingStream,
        source: pendingSource,
        analyser: pendingAnalyser,
      });
      return;
    }

    pendingStream = await navigator.mediaDevices.getUserMedia({
      audio: {
        echoCancellation: false,
        noiseSuppression: false,
        autoGainControl: false,
      },
    });

    if (requestId !== microphoneRequestId) {
      await disposeAudioResources({
        context: pendingContext,
        stream: pendingStream,
        source: pendingSource,
        analyser: pendingAnalyser,
      });
      return;
    }

    pendingAnalyser = pendingContext.createAnalyser();
    pendingAnalyser.fftSize = CONFIG.audioFftSize;
    pendingSource = pendingContext.createMediaStreamSource(pendingStream);
    pendingSource.connect(pendingAnalyser);

    // The iOS permission sheet can suspend/interrupt an already-unlocked context.
    // Resume again after the MediaStream graph exists, before committing it.
    await resumeAudioContext(pendingContext);

    if (requestId !== microphoneRequestId) {
      await disposeAudioResources({
        context: pendingContext,
        stream: pendingStream,
        source: pendingSource,
        analyser: pendingAnalyser,
      });
      return;
    }

    const pendingWaveformBuffer = new Float32Array(pendingAnalyser.fftSize);
    const pendingDetector = PitchDetector.forFloat32Array(pendingAnalyser.fftSize);
    pendingDetector.clarityThreshold = CONFIG.pitchyPeakThreshold;

    audioContext = pendingContext;
    mediaStream = pendingStream;
    sourceNode = pendingSource;
    analyserNode = pendingAnalyser;
    waveformBuffer = pendingWaveformBuffer;
    detector = pendingDetector;
    resourcesCommitted = true;

    audioContext.addEventListener("statechange", handleAudioContextStateChange);

    for (const track of mediaStream.getAudioTracks()) {
      track.addEventListener(
        "ended",
        () => {
          if (microphoneActive) {
            void stopMicrophone("マイクが停止しました");
          }
        },
        { once: true },
      );

      track.addEventListener("mute", () => {
        if (!microphoneActive || !mediaStream?.getAudioTracks().includes(track)) {
          return;
        }

        reconcileActiveAudioInput();
      });

      track.addEventListener("unmute", () => {
        if (!microphoneActive || !mediaStream?.getAudioTracks().includes(track)) {
          return;
        }

        reconcileActiveAudioInput();
      });
    }

    microphoneActive = true;
    microphonePending = false;
    enterIdle();
    reconcileActiveAudioInput();
  } catch (error) {
    if (resourcesCommitted) {
      await releaseAudioResources();
    } else {
      await disposeAudioResources({
        context: pendingContext,
        stream: pendingStream,
        source: pendingSource,
        analyser: pendingAnalyser,
      });
    }

    if (requestId !== microphoneRequestId) {
      return;
    }

    microphoneActive = false;
    microphonePending = false;
    stopAnalysisLoop();
    resetToWaitMic();
    setError(microphoneErrorMessage(error));
    setMicrophoneButton({
      active: false,
      label: "マイク開始",
    });
  }
}

async function stopMicrophone(message = "") {
  if (microphonePending || !microphoneActive) {
    return;
  }

  microphoneRequestId += 1;
  const stopRequestId = microphoneRequestId;
  microphonePending = true;
  microphoneActive = false;
  stopAnalysisLoop();
  setMicrophoneButton({
    active: false,
    disabled: true,
    label: "停止中…",
    busy: true,
  });

  await releaseAudioResources();

  if (stopRequestId !== microphoneRequestId) {
    return;
  }

  microphonePending = false;
  resetToWaitMic();
  setError(message);
  setMicrophoneButton({
    active: false,
    label: "マイク開始",
  });
}

function openSettings() {
  if (supportsModalDialog) {
    settingsDialog.showModal();
  } else {
    document.body.classList.add("settings-fallback-open");
    settingsDialog.setAttribute("open", "");
    settingsCloseButton.focus();
  }
}

function closeSettings() {
  if (supportsModalDialog) {
    settingsDialog.close();
  } else {
    settingsDialog.removeAttribute("open");
    document.body.classList.remove("settings-fallback-open");
    settingsButton.focus();
  }
}

async function resumeActiveMicrophone() {
  if (microphonePending || !microphoneActive || !audioContext) {
    return;
  }

  const contextToResume = audioContext;
  const requestId = microphoneRequestId;
  microphonePending = true;
  setError();
  setMicrophoneButton({
    active: true,
    disabled: true,
    label: "再開中…",
    busy: true,
  });

  const resumed = await resumeAudioContext(contextToResume);

  if (
    requestId !== microphoneRequestId ||
    !microphoneActive ||
    audioContext !== contextToResume
  ) {
    return;
  }

  microphonePending = false;

  if (!resumed && contextToResume.state === "closed") {
    await stopMicrophone("マイクが停止しました");
    return;
  }

  reconcileActiveAudioInput();
}

function handleAudioContextStateChange(event) {
  updateDebugPanel();

  if (
    event.target !== audioContext ||
    !microphoneActive ||
    microphonePending
  ) {
    return;
  }

  if (audioContext.state === "closed") {
    void stopMicrophone("マイクが停止しました");
    return;
  }

  reconcileActiveAudioInput();
}

micButton.addEventListener("click", () => {
  if (!microphoneActive) {
    void startMicrophone();
  } else if (audioContext?.state !== "running") {
    void resumeActiveMicrophone();
  } else {
    void stopMicrophone();
  }
});

settingsButton.addEventListener("click", openSettings);
settingsCloseButton.addEventListener("click", closeSettings);

settingsDialog.addEventListener("click", (event) => {
  if (event.target === settingsDialog) {
    closeSettings();
  }
});

settingsDialog.addEventListener("close", () => {
  settingsButton.focus();
});

settingsDialog.addEventListener("keydown", (event) => {
  if (event.key === "Escape") {
    event.preventDefault();
    closeSettings();
    return;
  }

  if (supportsModalDialog) {
    return;
  }

  if (event.key !== "Tab") {
    return;
  }

  const focusableButtons = [...settingsDialog.querySelectorAll("button:not(:disabled)")];
  const firstButton = focusableButtons[0];
  const lastButton = focusableButtons[focusableButtons.length - 1];

  if (event.shiftKey && document.activeElement === firstButton) {
    event.preventDefault();
    lastButton.focus();
  } else if (!event.shiftKey && document.activeElement === lastButton) {
    event.preventDefault();
    firstButton.focus();
  }
});

for (const button of targetButtons) {
  button.addEventListener("click", () => {
    currentTargetKey = button.dataset.target;
    targetHoldElapsedMs = 0;
    overElapsedMs = 0;
    updatePressedButtons(targetButtons, button);
    updateMeterScale();
    updateHint();
  });
}

for (const button of toleranceButtons) {
  button.addEventListener("click", () => {
    currentToleranceCents = Number(button.dataset.tolerance);
    targetHoldElapsedMs = 0;
    overElapsedMs = 0;
    updatePressedButtons(toleranceButtons, button);
    updateMeterScale();
  });
}

for (const button of sensitivityButtons) {
  button.addEventListener("click", () => {
    const sensitivity = CONFIG.gateRmsLevels[button.dataset.sensitivity];
    currentGateRms = sensitivity.gateRms;
    currentSilenceRms = sensitivity.silenceRms;
    lockCandidates = [];
    updatePressedButtons(sensitivityButtons, button);
    updateDebugPanel();
  });
}

async function handleVisibilityChange() {
  if (document.hidden) {
    stopAnalysisLoop();
    return;
  }

  if (!microphoneActive || microphonePending) {
    return;
  }

  const contextToResume = audioContext;

  if (!contextToResume) {
    await stopMicrophone("マイクを再開できません。もう一度開始してください");
    return;
  }

  await resumeAudioContext(contextToResume);

  if (
    document.hidden ||
    !microphoneActive ||
    audioContext !== contextToResume
  ) {
    return;
  }

  if (contextToResume.state !== "running") {
    reconcileActiveAudioInput();
    return;
  }

  reconcileActiveAudioInput();
}

document.addEventListener("visibilitychange", () => {
  void handleVisibilityChange();
});

window.addEventListener("pagehide", () => {
  microphoneRequestId += 1;
  microphoneActive = false;
  microphonePending = false;
  stopAnalysisLoop();
  void releaseAudioResources();
  resetToWaitMic();
  setError();
  setMicrophoneButton({
    active: false,
    label: "マイク開始",
  });
});

window.addEventListener("pageshow", (event) => {
  if (!event.persisted) {
    return;
  }

  microphoneRequestId += 1;
  microphoneActive = false;
  microphonePending = false;
  stopAnalysisLoop();
  void releaseAudioResources();
  resetToWaitMic();
  setMicrophoneButton({
    active: false,
    label: "マイク開始",
  });
});

renderHistory();
updateMeterScale();
updateDebugPanel();
