import React, { useState, useEffect, useRef, useCallback, useMemo } from 'react';
import { Upload, ZoomIn, ZoomOut, Maximize, CheckCircle2, AlertTriangle, Download, Settings, SlidersHorizontal, Image as ImageIcon, Trash2, FileJson, BadgeInfo, Eye, Copy, X, RotateCcw, LayoutGrid, MousePointerSquareDashed, ArrowLeft, ArrowRight } from 'lucide-react';

// ==========================================
// 1. 核心图像算法引擎
// ==========================================

const findIslands = (data, w, h, b, th) => {
  const v = new Uint8Array(w * h), isl = [], qX = new Int32Array(w*h), qY = new Int32Array(w*h);
  for (let y = b.minY; y <= b.maxY; y++) {
    for (let x = b.minX; x <= b.maxX; x++) {
      const idx = y * w + x;
      if (!v[idx] && data[idx * 4 + 3] > th) {
        let iMinX = x, iMaxX = x, iMinY = y, iMaxY = y, hd = 0, tl = 0;
        qX[tl] = x; qY[tl] = y; tl++; v[idx] = 1;
        while (hd < tl) {
          const cx = qX[hd], cy = qY[hd]; hd++;
          if (cx < iMinX) iMinX = cx; if (cx > iMaxX) iMaxX = cx; if (cy < iMinY) iMinY = cy; if (cy > iMaxY) iMaxY = cy;
          for (let [dx, dy] of [[1,0],[-1,0],[0,1],[0,-1]]) {
            const nx = cx + dx, ny = cy + dy;
            if (nx >= b.minX && nx <= b.maxX && ny >= b.minY && ny <= b.maxY && !v[ny*w+nx] && data[(ny*w+nx)*4+3] > th) { 
              v[ny*w+nx] = 1; qX[tl] = nx; qY[tl] = ny; tl++; 
            }
          }
        }
        if ((iMaxX - iMinX + 1) * (iMaxY - iMinY + 1) > 20) {
          isl.push({ minX: iMinX, minY: iMinY, maxX: iMaxX, maxY: iMaxY, w: iMaxX - iMinX + 1, h: iMaxY - iMinY + 1, offsetX: iMinX, offsetY: iMinY });
        }
      }
    }
  }
  return isl;
};

const detectSymmetry = (data, w, b) => {
  const tw = b.maxX - b.minX + 1, th = b.maxY - b.minY + 1, tol = tw * th * 0.02, colTol = 15;
  if (tw < 10 || th < 10) return 'None';
  const check = (isX) => {
    for (let off = -2; off <= 2; off++) {
      let diffs = 0, match = true;
      for (let y = 0; y < (isX ? th : Math.floor(th/2)); y++) {
        for (let x = 0; x < (isX ? Math.floor(tw/2) : tw); x++) {
          let py1 = b.minY + y, px1 = b.minX + x, py2 = isX ? py1 : b.maxY - y + off, px2 = isX ? b.maxX - x + off : px1;
          if (px2 < b.minX || px2 > b.maxX || py2 < b.minY || py2 > b.maxY) { diffs++; continue; }
          let i1 = (py1*w+px1)*4, i2 = (py2*w+px2)*4, a1 = data[i1+3], a2 = data[i2+3];
          if (Math.abs(a1-a2)>colTol) diffs++; else if (a1>10 || a2>10) { if (Math.abs(data[i1]-data[i2])>colTol || Math.abs(data[i1+1]-data[i2+1])>colTol || Math.abs(data[i1+2]-data[i2+2])>colTol) diffs++; }
          if (diffs > tol) { match = false; break; }
        }
        if (!match) break;
      }
      if (match) return true;
    } return false;
  };
  const sx = check(true), sy = check(false);
  return sx && sy ? 'Both' : sx ? 'X' : sy ? 'Y' : 'None';
};

const detect9Slice = (data, w, b, step = 1, minMatch = 13, colorTol = 29) => {
  const findLongestStretch = (axis) => {
    let maxStart = -1, maxLen = 0;
    const lim1 = axis === 'Y' ? b.maxY : b.maxX, lim2 = axis === 'Y' ? b.maxX : b.maxY;
    const min1 = axis === 'Y' ? b.minY : b.minX, min2 = axis === 'Y' ? b.minX : b.minY;
    let currentStart = min1, currentLen = 0;

    for (let i = min1 + step; i <= lim1; i += step) {
      let isIdentical = true;
      let anchor = currentLen === 0 ? i - step : currentStart;
      for (let k = min2; k <= lim2; k++) {
        let idx1 = axis === 'Y' ? (anchor * w + k) * 4 : (k * w + anchor) * 4;
        let idx2 = axis === 'Y' ? (i * w + k) * 4 : (k * w + i) * 4;
        let a1 = data[idx1+3], a2 = data[idx2+3];
        if (Math.abs(a1 - a2) > colorTol) { isIdentical = false; break; }
        if (a1 > 10 || a2 > 10) {
          if (Math.abs(data[idx1] - data[idx2]) > colorTol || Math.abs(data[idx1+1] - data[idx2+1]) > colorTol || Math.abs(data[idx1+2] - data[idx2+2]) > colorTol) {
            isIdentical = false; break;
          }
        }
      }
      if (isIdentical) {
        if (currentLen === 0) currentStart = i - step;
        currentLen += step;
      } else {
        if (currentLen >= minMatch && currentLen > maxLen) { maxLen = currentLen; maxStart = currentStart; }
        currentLen = 0;
      }
    }
    if (currentLen >= minMatch && currentLen > maxLen) { maxLen = currentLen; maxStart = currentStart; }
    return maxLen > 0 ? { start: maxStart, end: maxStart + maxLen } : null;
  };

  const rX = findLongestStretch('X'), rY = findLongestStretch('Y');
  if (rX || rY) {
    const tw = b.maxX - b.minX + 1, th = b.maxY - b.minY + 1;
    return {
      left: rX ? rX.start - b.minX : Math.floor(tw / 2), right: rX ? b.maxX - rX.end : Math.floor(tw / 2),
      top: rY ? rY.start - b.minY : Math.floor(th / 2), bottom: rY ? b.maxY - rY.end : Math.floor(th / 2),
      stretchX: rX, stretchY: rY
    };
  }
  return null;
};

const processImageAlgorithms = (imgData, w, h, config) => {
  const res = { 
    valid: true, bounds: { minX: 0, minY: 0, maxX: w - 1, maxY: h - 1 }, 
    shouldSplit: false, islands: [], 
    symType: 'None', symBounds: null,
    is9Slice: false, margins: null, 
    offsetX: 0, offsetY: 0, flags: { evenPadded: false }
  };
  
  if (config.trim) {
    let minX = 0, minY = 0, maxX = w - 1, maxY = h - 1, found = false;
    for (let y = 0; y < h; y++) { let r = false; for (let x = 0; x < w; x++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {r=true; break;} } if (r) {minY=y; found=true; break;} }
    if (!found) { res.valid = false; return res; }
    for (let y = h - 1; y >= minY; y--) { let r = false; for (let x = 0; x < w; x++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {r=true; break;} } if (r) {maxY=y; break;} }
    for (let x = 0; x < w; x++) { let c = false; for (let y = minY; y <= maxY; y++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {c=true; break;} } if (c) {minX=x; break;} }
    for (let x = w - 1; x >= minX; x--) { let c = false; for (let y = minY; y <= maxY; y++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {c=true; break;} } if (c) {maxX=x; break;} }
    res.bounds = { minX, minY, maxX, maxY }; res.offsetX = minX; res.offsetY = minY;
  }

  if (config.forceEven) {
    let bw = res.bounds.maxX - res.bounds.minX + 1, bh = res.bounds.maxY - res.bounds.minY + 1, padded = false;
    if (bw % 2 !== 0 && res.bounds.maxX < w - 1) { res.bounds.maxX += 1; padded = true; }
    if (bh % 2 !== 0 && res.bounds.maxY < h - 1) { res.bounds.maxY += 1; padded = true; }
    res.flags.evenPadded = padded;
  }

  if (config.split) {
    const islands = findIslands(imgData, w, h, res.bounds, config.threshold);
    if (islands.length > 1 && islands.length <= 4) {
      const totalArea = (res.bounds.maxX - res.bounds.minX + 1) * (res.bounds.maxY - res.bounds.minY + 1);
      const subAreaSum = islands.reduce((sum, isl) => sum + (isl.w + 2) * (isl.h + 2), 0);
      if ((totalArea - subAreaSum) / totalArea > 0.15) { res.shouldSplit = true; res.islands = islands; }
    }
  }

  if (!res.shouldSplit) {
    if (config.sym) res.symType = detectSymmetry(imgData, w, res.bounds);
    
    let sBounds = { ...res.bounds };
    if (res.symType !== 'None') {
      let cw = res.bounds.maxX - res.bounds.minX + 1, ch = res.bounds.maxY - res.bounds.minY + 1;
      if (res.symType === 'Both') { sBounds.maxX = res.bounds.minX + Math.ceil(cw / 2) - 1; sBounds.maxY = res.bounds.minY + Math.ceil(ch / 2) - 1; }
      else if (res.symType === 'X') { sBounds.maxX = res.bounds.minX + Math.ceil(cw / 2) - 1; }
      else if (res.symType === 'Y') { sBounds.maxY = res.bounds.minY + Math.ceil(ch / 2) - 1; }
    }
    res.symBounds = sBounds;

    if (config.slice9) {
      const margins = detect9Slice(imgData, w, sBounds, config.slice9Step, config.slice9Min, config.slice9Tol);
      if (margins) { res.is9Slice = true; res.margins = margins; }
    }
  }

  return res;
};

const loadJSZip = async () => {
  if (window.JSZip) return window.JSZip;
  return new Promise((resolve, reject) => {
    const script = document.createElement('script');
    script.src = 'https://cdnjs.cloudflare.com/ajax/libs/jszip/3.10.1/jszip.min.js';
    script.onload = () => resolve(window.JSZip);
    script.onerror = () => reject(new Error('无法加载 JSZip，请检查网络'));
    document.head.appendChild(script);
  });
};

// ==========================================
// 2. 主应用组件 App
// ==========================================
export default function App() {
  const [config, setConfig] = useState({
    threshold: 10, trim: true, forceEven: true, split: true, sym: true, 
    slice9: true, slice9Step: 1, slice9Min: 13, slice9Tol: 29
  });
  
  const [assets, setAssets] = useState([]);
  const [selectedId, setSelectedId] = useState(null);
  const [viewMode, setViewMode] = useState('batch');

  const [ui, setUi] = useState({ zoom: 1.0, panX: 0, panY: 0 });
  const [isExporting, setIsExporting] = useState(false);
  const [exportResult, setExportResult] = useState(null);

  // 新增：当切换选中的图层时，自动将画布位置与缩放重置回默认的居中状态
  useEffect(() => {
    setUi({ zoom: 1.0, panX: 0, panY: 0 });
  }, [selectedId]);

  const [past, setPast] = useState([]);
  const stateRef = useRef({ assets, config });
  
  useEffect(() => { stateRef.current = { assets, config }; }, [assets, config]);

  const takeSnapshot = useCallback(() => {
    setPast(prev => {
      const newPast = [...prev, JSON.parse(JSON.stringify(stateRef.current))];
      if (newPast.length > 50) newPast.shift(); 
      return newPast;
    });
  }, []);

  const handleUndo = useCallback(() => {
    setPast(prev => {
      if (prev.length === 0) return prev;
      const newPast = [...prev];
      const previousState = newPast.pop();
      setAssets(previousState.assets);
      setConfig(previousState.config);
      
      const savedRules = JSON.parse(localStorage.getItem('uiCrafterHeuristics') || '{}');
      previousState.assets.forEach(a => {
        if (a.manualOverrides.bounds || a.manualOverrides.margins || a.manualOverrides.ignore9Slice !== undefined || a.manualOverrides.ignoreSym !== undefined) { 
          savedRules[a.name] = { overrides: a.manualOverrides }; 
        } 
        else { delete savedRules[a.name]; }
      });
      localStorage.setItem('uiCrafterHeuristics', JSON.stringify(savedRules));
      return newPast;
    });
  }, []);

  useEffect(() => {
    const handleKeyDown = (e) => {
      if ((e.metaKey || e.ctrlKey) && e.key === 'z') { e.preventDefault(); handleUndo(); }
    };
    window.addEventListener('keydown', handleKeyDown);
    return () => window.removeEventListener('keydown', handleKeyDown);
  }, [handleUndo]);

  const activeAsset = useMemo(() => assets.find(a => a.id === selectedId), [assets, selectedId]);

  const handleFileUpload = (e) => {
    const files = Array.from(e.target.files);
    const savedRules = JSON.parse(localStorage.getItem('uiCrafterHeuristics') || '{}');

    files.forEach(file => {
      const reader = new FileReader();
      reader.onload = (event) => {
        const img = new Image();
        img.onload = () => {
          const canvas = document.createElement('canvas'); canvas.width = img.width; canvas.height = img.height;
          canvas.getContext('2d').drawImage(img, 0, 0);
          const imgData = canvas.getContext('2d').getImageData(0, 0, img.width, img.height).data;
          
          const rawName = file.name.replace(/\.[^/.]+$/, "");
          const analysis = processImageAlgorithms(imgData, img.width, img.height, config);
          const heuristic = savedRules[rawName];

          const newAsset = {
            id: 'asset_' + Date.now() + Math.floor(Math.random()*1000),
            name: rawName, imgObj: img, src: event.target.result, dimensions: { w: img.width, h: img.height },
            analysis: analysis, manualOverrides: heuristic ? heuristic.overrides : { bounds: null, margins: null },
            flags: { ...analysis.flags, appliedHeuristic: !!heuristic }
          };

          setAssets(prev => {
            takeSnapshot(); 
            const next = [...prev, newAsset];
            if (next.length === 1) setSelectedId(newAsset.id);
            return next;
          });
        };
        img.src = event.target.result;
      };
      reader.readAsDataURL(file);
    });
  };

  const handleManualOverride = useCallback((assetId, type, newData) => {
    setAssets(prev => prev.map(a => {
      if (a.id !== assetId) return a;
      
      let newOverrides = { ...a.manualOverrides };
      if (typeof newData === 'object' && newData !== null) {
          newOverrides[type] = { ...(a.manualOverrides[type] || a.analysis[type]), ...newData };
      } else {
          newOverrides[type] = newData;
      }

      const savedRules = JSON.parse(localStorage.getItem('uiCrafterHeuristics') || '{}');
      savedRules[a.name] = { overrides: newOverrides };
      localStorage.setItem('uiCrafterHeuristics', JSON.stringify(savedRules));
      return { ...a, manualOverrides: newOverrides, flags: { ...a.flags, appliedHeuristic: false } };
    }));
  }, []);

  const handleResetOverride = useCallback((assetId) => {
    takeSnapshot();
    setAssets(prev => prev.map(a => {
      if (a.id !== assetId) return a;
      const savedRules = JSON.parse(localStorage.getItem('uiCrafterHeuristics') || '{}');
      delete savedRules[a.name];
      localStorage.setItem('uiCrafterHeuristics', JSON.stringify(savedRules));
      return { ...a, manualOverrides: { bounds: null, margins: null }, flags: { ...a.flags, appliedHeuristic: false } };
    }));
  }, [takeSnapshot]);

  const clearMemory = () => { localStorage.removeItem('uiCrafterHeuristics'); alert("已清空本地切图学习记忆库"); };

  const handleExport = async () => {
    if (assets.length === 0) return;
    setIsExporting(true);
    
    try {
      const JSZip = await loadJSZip();
      const zip = new JSZip();
      const jsonConfig = { tool: "UI-Crafter Pro", exportTime: new Date().toISOString(), sprites: [] };
      let htmlRecipeItems = "";

      for (let a of assets) {
        const an = a.analysis;
        const mo = a.manualOverrides || {};
        if (!an.valid) continue;

        if (an.shouldSplit) {
          for (let i = 0; i < an.islands.length; i++) {
            const isl = an.islands[i];
            let fW = isl.w, fH = isl.h;
            if (config.forceEven) { if (fW % 2 !== 0) fW += 1; if (fH % 2 !== 0) fH += 1; }
            const c = document.createElement('canvas'); c.width = fW; c.height = fH;
            c.getContext('2d').drawImage(a.imgObj, isl.minX, isl.minY, isl.w, isl.h, 0, 0, isl.w, isl.h);
            zip.file(`${a.name}_p${i}.png`, await new Promise(r => c.toBlob(r, 'image/png')));
            jsonConfig.sprites.push({ file: `${a.name}_p${i}.png`, offset: {x: isl.offsetX, y: isl.offsetY}, size: {w: fW, h: fH} });
          }
        } else {
          const bounds = mo.bounds || an.bounds;
          const activeSym = mo.ignoreSym ? 'None' : an.symType;
          const active9Slice = mo.ignore9Slice ? false : an.is9Slice;
          
          let sBounds = { ...bounds };
          let cw = bounds.maxX - bounds.minX + 1, ch = bounds.maxY - bounds.minY + 1;
          
          if (activeSym !== 'None') {
            if (activeSym === 'Both') { cw = Math.ceil(cw / 2); ch = Math.ceil(ch / 2); sBounds.maxX = bounds.minX + cw - 1; sBounds.maxY = bounds.minY + ch - 1; } 
            else if (activeSym === 'X') { cw = Math.ceil(cw / 2); sBounds.maxX = bounds.minX + cw - 1; } 
            else if (activeSym === 'Y') { ch = Math.ceil(ch / 2); sBounds.maxY = bounds.minY + ch - 1; }
          }
          
          const margins = mo.margins || an.margins;
          let ext = "", meta = { originalSize: a.dimensions, offset: { x: bounds.minX, y: bounds.minY }, size: { w: cw, h: ch } };
          
          if (activeSym === 'Both') { ext += "_mirBoth"; meta.sym = "Both"; } 
          else if (activeSym === 'X') { ext += "_mirX"; meta.sym = "X"; } 
          else if (activeSym === 'Y') { ext += "_mirY"; meta.sym = "Y"; }

          let c, finalW = cw, finalH = ch;
          if (active9Slice && margins) {
            ext += "_9s";
            meta.nineSlice = { left: margins.left, right: margins.right, top: margins.top, bottom: margins.bottom };
            let cW = margins.stretchX ? 1 : (cw - margins.left - margins.right), cH = margins.stretchY ? 1 : (ch - margins.top - margins.bottom);
            if (cW < 0) cW = 0; if (cH < 0) cH = 0;

            finalW = margins.left + cW + margins.right; finalH = margins.top + cH + margins.bottom;
            if (config.forceEven) { if (finalW % 2 !== 0) { finalW += 1; cW += 1; } if (finalH % 2 !== 0) { finalH += 1; cH += 1; } }
            meta.size = { w: finalW, h: finalH }; 
            
            c = document.createElement('canvas'); c.width = finalW; c.height = finalH; const cx = c.getContext('2d');
            cx.drawImage(a.imgObj, sBounds.minX, sBounds.minY, margins.left, margins.top, 0, 0, margins.left, margins.top); 
            cx.drawImage(a.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY, margins.right, margins.top, margins.left + cW, 0, margins.right, margins.top); 
            cx.drawImage(a.imgObj, sBounds.minX, sBounds.maxY - margins.bottom + 1, margins.left, margins.bottom, 0, margins.top + cH, margins.left, margins.bottom); 
            cx.drawImage(a.imgObj, sBounds.maxX - margins.right + 1, sBounds.maxY - margins.bottom + 1, margins.right, margins.bottom, margins.left + cW, margins.top + cH, margins.right, margins.bottom); 
            
            if (margins.stretchX) {
              cx.drawImage(a.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY, 1, margins.top, margins.left, 0, cW, margins.top);
              cx.drawImage(a.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, 1, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom);
            } else if (cW > 0) {
              cx.drawImage(a.imgObj, sBounds.minX + margins.left, sBounds.minY, cW, margins.top, margins.left, 0, cW, margins.top);
              cx.drawImage(a.imgObj, sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, cW, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom);
            }
            if (margins.stretchY) {
              cx.drawImage(a.imgObj, sBounds.minX, margins.stretchY.start || sBounds.minY + margins.top, margins.left, 1, 0, margins.top, margins.left, cH);
              cx.drawImage(a.imgObj, sBounds.maxX - margins.right + 1, margins.stretchY.start || sBounds.minY + margins.top, margins.right, 1, margins.left + cW, margins.top, margins.right, cH);
            } else if (cH > 0) {
              cx.drawImage(a.imgObj, sBounds.minX, sBounds.minY + margins.top, margins.left, cH, 0, margins.top, margins.left, cH);
              cx.drawImage(a.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY + margins.top, margins.right, cH, margins.left + cW, margins.top, margins.right, cH);
            }
            if (margins.stretchX && margins.stretchY) {
              cx.drawImage(a.imgObj, margins.stretchX.start || sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, 1, 1, margins.left, margins.top, cW, cH);
            } else if (margins.stretchX && !margins.stretchY && cH > 0) {
              cx.drawImage(a.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY + margins.top, 1, cH, margins.left, margins.top, cW, cH);
            } else if (!margins.stretchX && margins.stretchY && cW > 0) {
              cx.drawImage(a.imgObj, sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, cW, 1, margins.left, margins.top, cW, cH);
            } else if (!margins.stretchX && !margins.stretchY && cW > 0 && cH > 0) {
              cx.drawImage(a.imgObj, sBounds.minX + margins.left, sBounds.minY + margins.top, cW, cH, margins.left, margins.top, cW, cH);
            }
          } else {
            if (config.forceEven) { if (finalW % 2 !== 0) finalW += 1; if (finalH % 2 !== 0) finalH += 1; }
            meta.size = { w: finalW, h: finalH };
            c = document.createElement('canvas'); c.width = finalW; c.height = finalH;
            c.getContext('2d').drawImage(a.imgObj, sBounds.minX, sBounds.minY, cw, ch, 0, 0, cw, ch);
          }

          const fn = `${a.name}${ext}.png`;
          zip.file(fn, await new Promise(r => c.toBlob(r, 'image/png')));
          jsonConfig.sprites.push({ file: fn, ...meta });

          const marginStr = margins ? `T:${margins.top} R:${margins.right} B:${margins.bottom} L:${margins.left}` : 'N/A';
          htmlRecipeItems += `<div style="border: 1px solid #e5e7eb; border-radius: 8px; padding: 16px; margin-bottom: 16px; display: flex; gap: 20px; background: white; box-shadow: 0 1px 3px rgba(0,0,0,0.05);"><div style="flex: 0 0 120px; text-align: center;"><div style="background: repeating-conic-gradient(#f3f4f6 0 25%, transparent 0 50%) 50% / 16px 16px; border: 1px solid #e5e7eb; border-radius: 4px; padding: 8px; height: 100px; display:flex; align-items:center; justify-content:center;"><img src="${a.src}" style="max-width: 100%; max-height: 100%; object-fit: contain;" /></div></div><div style="flex: 1; font-family: system-ui, sans-serif;"><h3 style="margin: 0 0 8px 0; color: #111827; font-size: 16px;">${fn}</h3><table style="width: 100%; font-size: 13px; text-align: left; border-collapse: collapse;"><tr style="border-bottom: 1px solid #f3f4f6;"><th style="padding: 4px 0; color: #6b7280; font-weight: normal; width: 100px;">引擎偏移</th><td style="padding: 4px 0; font-family: monospace; color: #0ea5e9;">X: ${bounds.minX}, Y: ${bounds.minY}</td></tr><tr style="border-bottom: 1px solid #f3f4f6;"><th style="padding: 4px 0; color: #6b7280; font-weight: normal;">物理输出尺寸</th><td style="padding: 4px 0; font-family: monospace;">W: ${finalW}, H: ${finalH}</td></tr><tr><th style="padding: 4px 0; color: #6b7280; font-weight: normal;">引擎处理</th><td style="padding: 4px 0; font-family: monospace; color: #f59e0b;">${activeSym !== 'None' ? `Symmetry: ${activeSym} | ` : ''}${active9Slice ? `9-Slice: [${marginStr}]` : 'Normal'}</td></tr></table></div></div>`;
        }
      }

      const recipeHtml = `<!DOCTYPE html><html><head><meta charset="utf-8"><title>UI-Crafter 还原说明书</title></head><body style="background: #f9fafb; padding: 40px; max-width: 900px; margin: 0 auto; color: #374151;"><h1 style="color: #111827; margin-bottom: 8px; border-bottom: 2px solid #e5e7eb; padding-bottom: 16px;">📚 引擎还原说明书 (Recipe)</h1><p style="font-size: 14px; color: #6b7280; margin-bottom: 30px;">导出时间: ${new Date().toLocaleString()} | 共 ${assets.length} 个文件</p>${htmlRecipeItems}</body></html>`;
      const finalJsonStr = JSON.stringify(jsonConfig, null, 2);
      zip.file("config.json", finalJsonStr);
      zip.file("recipe.html", recipeHtml);
      const zipBlob = await zip.generateAsync({type:"blob"});
      setExportResult({ url: URL.createObjectURL(zipBlob), json: finalJsonStr });

    } catch(e) { alert("导出打包失败：" + e.message); } finally { setIsExporting(false); }
  };

  const enterDetailMode = (id) => {
    setSelectedId(id);
    setViewMode('detail');
  };

  return (
    <div className="flex flex-col h-screen w-full bg-zinc-950 text-zinc-300 font-sans overflow-hidden select-none">
      
      <header className="h-[56px] bg-zinc-900 border-b border-zinc-800 flex items-center justify-between px-5 shrink-0 z-20">
        <div className="flex items-center gap-3">
          <div className="w-7 h-7 bg-sky-500 rounded flex items-center justify-center font-bold text-white text-sm shadow-sm">U</div>
          <h1 className="text-[15px] font-semibold text-zinc-100 tracking-wide hidden sm:block">UI-Crafter</h1>
        </div>

        <div className="absolute left-1/2 -translate-x-1/2 flex bg-zinc-950 p-1 rounded-lg border border-zinc-800/80 shadow-inner">
          <button 
            onClick={() => setViewMode('batch')} 
            className={`flex items-center gap-2 px-4 py-1.5 text-xs font-medium rounded-md transition-all duration-200 ${viewMode === 'batch' ? 'bg-zinc-800 text-white shadow' : 'text-zinc-500 hover:text-zinc-300'}`}
          >
            <LayoutGrid size={14} /> 瀑布流画廊
          </button>
          <button 
            onClick={() => setViewMode('detail')} 
            className={`flex items-center gap-2 px-4 py-1.5 text-xs font-medium rounded-md transition-all duration-200 ${viewMode === 'detail' ? 'bg-zinc-800 text-white shadow' : 'text-zinc-500 hover:text-zinc-300'}`}
          >
            <MousePointerSquareDashed size={14} /> 单图精修
          </button>
        </div>

        <div className="flex items-center gap-4">
          {past.length > 0 && <span className="text-[10px] text-zinc-500 hidden md:block">提示: Cmd+Z/Ctrl+Z 撤销操作</span>}
          <button onClick={handleExport} disabled={isExporting || assets.length === 0} className="bg-sky-500 hover:bg-sky-600 disabled:bg-zinc-700 disabled:text-zinc-500 text-white text-xs font-semibold px-5 py-2 rounded-md transition-colors flex items-center gap-2 shadow shadow-sky-500/20">
            {isExporting ? '处理打包中...' : <><Download size={14} /> 打包导出 ZIP</>}
          </button>
        </div>
      </header>

      <main className="flex flex-1 overflow-hidden relative">
        
        <aside className={`bg-zinc-900 border-r border-zinc-800 flex flex-col z-10 shrink-0 shadow-xl transition-all duration-300 ${viewMode === 'batch' ? 'w-[240px]' : 'w-[280px]'}`}>
          <div className="p-4 border-b border-zinc-800">
            <label className="border border-dashed border-zinc-700 hover:border-sky-500 hover:bg-sky-500/5 rounded-lg p-5 flex flex-col items-center justify-center cursor-pointer transition-colors group">
              <Upload className="text-zinc-500 group-hover:text-sky-400 mb-2 transition-colors" size={20} />
              <span className="text-xs text-zinc-400 group-hover:text-sky-400 font-medium">拖拽上传批量图层</span>
              <input type="file" className="hidden" accept="image/png" multiple onChange={handleFileUpload} />
            </label>
          </div>
          <div className="flex-1 overflow-y-auto p-2 space-y-1">
            {assets.map(asset => {
              const bounds = asset.manualOverrides.bounds || asset.analysis.bounds;
              const cutW = bounds.maxX - bounds.minX + 1, cutH = bounds.maxY - bounds.minY + 1;
              const savedPct = Math.round((1 - (cutW * cutH) / (asset.dimensions.w * asset.dimensions.h)) * 100);

              return (
                <div key={asset.id} onClick={() => viewMode === 'detail' ? setSelectedId(asset.id) : null} onDoubleClick={() => enterDetailMode(asset.id)}
                  className={`p-2 rounded-md cursor-pointer flex gap-3 transition-colors group relative ${selectedId === asset.id ? 'bg-zinc-800 border-l-2 border-sky-500' : 'hover:bg-zinc-800/50 border-l-2 border-transparent'}`}
                >
                  <div className="w-10 h-10 shrink-0 rounded bg-zinc-950 border border-zinc-800 flex items-center justify-center p-1 relative checkerboard">
                     <img src={asset.src} alt="" className="max-w-full max-h-full object-contain" />
                  </div>
                  <div className="flex-1 min-w-0 flex flex-col justify-center">
                    <div className="text-xs text-zinc-200 truncate font-medium">{asset.name}</div>
                    <div className="text-[10px] text-zinc-500 truncate mt-1 flex items-center gap-1">
                      <span className="line-through opacity-70">{asset.dimensions.w}x{asset.dimensions.h}</span> ➔ <span className="text-green-400 font-mono">{cutW}x{cutH}</span>
                      {savedPct > 0 && <span className="ml-1 text-green-500 bg-green-500/10 px-1 rounded">-{savedPct}%</span>}
                    </div>
                  </div>
                </div>
              )
            })}
          </div>
        </aside>

        {viewMode === 'batch' ? (
          <section className="flex-1 bg-[#0e0e11] overflow-y-auto p-8">
            <div className="max-w-7xl mx-auto">
              <h2 className="text-xl font-bold text-white mb-6">批量审查图集 ({assets.length})</h2>
              {assets.length === 0 ? (
                <div className="flex flex-col items-center justify-center h-[50vh] text-zinc-600">
                  <ImageIcon size={48} className="mb-4 opacity-20" />
                  <p>左侧上传图片开始批量处理</p>
                </div>
              ) : (
                <div className="grid grid-cols-1 md:grid-cols-2 lg:grid-cols-3 xl:grid-cols-4 gap-6">
                  {assets.map(asset => (
                    <div key={asset.id} className="bg-zinc-900 border border-zinc-800 rounded-xl overflow-hidden shadow-lg flex flex-col hover:border-zinc-700 transition-colors group">
                      <div className="p-4 flex-1 flex flex-col items-center bg-zinc-950 border-b border-zinc-800 relative">
                        <div className="w-full flex justify-between items-center mb-4">
                          <span className="text-[10px] text-zinc-500 font-mono uppercase">Original</span>
                          <ArrowRight size={14} className="text-zinc-600" />
                          <span className="text-[10px] text-green-500 font-mono uppercase">Optimized</span>
                        </div>
                        <div className="flex gap-4 items-center justify-center w-full flex-1">
                          <div className="w-20 h-20 bg-zinc-900 rounded border border-zinc-800 p-1 flex items-center justify-center checkerboard shadow-inner shadow-black/50">
                            <img src={asset.src} className="max-w-full max-h-full object-contain" />
                          </div>
                          <GalleryResultCanvas asset={asset} config={config} />
                        </div>
                        
                        <div className="absolute inset-0 bg-black/60 opacity-0 group-hover:opacity-100 transition-opacity flex items-center justify-center backdrop-blur-sm">
                           <button onClick={() => enterDetailMode(asset.id)} className="bg-white text-black font-bold text-xs px-4 py-2 rounded-full shadow-lg hover:scale-105 transition-transform flex items-center gap-2">
                             <SlidersHorizontal size={14} /> 进入精修
                           </button>
                        </div>
                      </div>
                      
                      <div className="p-4 bg-zinc-900">
                        <div className="text-sm font-bold text-white truncate mb-2">{asset.name}</div>
                        <div className="flex flex-wrap gap-1.5">
                          {(() => {
                            const bounds = asset.manualOverrides.bounds || asset.analysis.bounds;
                            const savedPct = Math.round((1 - ((bounds.maxX-bounds.minX)*(bounds.maxY-bounds.minY)) / (asset.dimensions.w * asset.dimensions.h)) * 100);
                            return savedPct > 0 ? <span className="text-[9px] bg-green-500/10 text-green-400 border border-green-500/20 px-1.5 py-0.5 rounded">节省 {savedPct}%</span> : null;
                          })()}
                          {asset.analysis.is9Slice && !asset.manualOverrides?.ignore9Slice && <span className="text-[9px] bg-yellow-500/10 text-yellow-500 border border-yellow-500/20 px-1.5 py-0.5 rounded">9-Slice</span>}
                          {asset.manualOverrides?.ignore9Slice && <span className="text-[9px] bg-zinc-800 text-zinc-500 border border-zinc-700 px-1.5 py-0.5 rounded line-through">9-Slice</span>}
                          {asset.analysis.symType !== 'None' && !asset.manualOverrides?.ignoreSym && <span className="text-[9px] bg-blue-500/10 text-blue-400 border border-blue-500/20 px-1.5 py-0.5 rounded">Sym: {asset.analysis.symType}</span>}
                          {asset.flags.evenPadded && <span className="text-[9px] bg-indigo-500/10 text-indigo-400 border border-indigo-500/20 px-1.5 py-0.5 rounded">偶数校正</span>}
                          {(asset.manualOverrides.bounds || asset.manualOverrides.margins || asset.manualOverrides.ignore9Slice !== undefined || asset.manualOverrides.ignoreSym !== undefined) && <span className="text-[9px] bg-sky-500/10 text-sky-400 border border-sky-500/20 px-1.5 py-0.5 rounded">手动校正</span>}
                        </div>
                      </div>
                    </div>
                  ))}
                </div>
              )}
            </div>
          </section>
        ) : (
          <>
            <section className="flex-1 relative bg-[#0e0e11] overflow-hidden flex flex-col">
              
              <button onClick={() => setViewMode('batch')} className="absolute top-4 left-4 z-30 flex items-center gap-1.5 text-xs text-zinc-400 hover:text-white bg-zinc-900/80 px-3 py-1.5 rounded border border-zinc-800 backdrop-blur transition-colors shadow-lg">
                <ArrowLeft size={14} /> 返回画廊
              </button>
              
              <div className="absolute top-4 left-1/2 -translate-x-1/2 z-30 pointer-events-none">
                 <SlicedPreview asset={activeAsset} config={config} />
              </div>

              <CanvasEngine asset={activeAsset} ui={ui} setUi={setUi} onOverrideChange={handleManualOverride} onActionStart={takeSnapshot} />
              
              <div className="absolute bottom-6 left-1/2 -translate-x-1/2 bg-zinc-800/90 backdrop-blur border border-zinc-700/50 rounded-lg p-1.5 flex items-center gap-1 shadow-2xl z-20">
                <button onClick={() => setUi(p => ({ ...p, zoom: Math.max(0.1, p.zoom - 0.2) }))} className="p-1.5 hover:bg-zinc-700 rounded text-zinc-400 hover:text-white transition-colors"><ZoomOut size={16} /></button>
                <span className="text-xs text-zinc-300 w-14 text-center font-mono cursor-ns-resize select-none">{Math.round(ui.zoom * 100)}%</span>
                <button onClick={() => setUi(p => ({ ...p, zoom: Math.min(30, p.zoom + 0.2) }))} className="p-1.5 hover:bg-zinc-700 rounded text-zinc-400 hover:text-white transition-colors"><ZoomIn size={16} /></button>
                <div className="w-px h-4 bg-zinc-600/50 mx-1"></div>
                <button onClick={() => setUi(p => ({ ...p, panX: 0, panY: 0, zoom: 1 }))} className="p-1.5 hover:bg-zinc-700 rounded text-zinc-400 hover:text-white transition-colors"><Maximize size={16} /></button>
              </div>
            </section>

            <aside className="w-[320px] bg-zinc-900 border-l border-zinc-800 flex flex-col z-10 shrink-0 overflow-y-auto">
              {!activeAsset ? (
                <div className="flex-1 flex flex-col items-center justify-center text-zinc-600">
                  <SlidersHorizontal size={32} className="mb-3 opacity-20" />
                  <span className="text-xs font-medium">请在左侧选择图层</span>
                </div>
              ) : (
                <PropertiesPanel asset={activeAsset} config={config} setConfig={setConfig} onClearMemory={clearMemory} onManualOverride={handleManualOverride} onActionStart={takeSnapshot} onResetOverride={handleResetOverride} />
              )}
            </aside>
          </>
        )}
      </main>

      {exportResult && (
        <div className="fixed inset-0 z-50 flex items-center justify-center bg-black/80 backdrop-blur-sm">
          <div className="bg-zinc-900 border border-zinc-800 rounded-xl shadow-2xl w-[500px] overflow-hidden flex flex-col animate-in fade-in zoom-in duration-200">
            <div className="p-5 border-b border-zinc-800 flex justify-between items-center bg-zinc-900">
              <h2 className="text-lg font-bold text-white flex items-center gap-2"><CheckCircle2 className="text-green-500" /> 打包导出成功</h2>
              <button onClick={() => setExportResult(null)} className="text-zinc-500 hover:text-white transition-colors"><X size={20}/></button>
            </div>
            <div className="p-6 bg-zinc-950 flex flex-col gap-6">
              <p className="text-sm text-zinc-400 leading-relaxed">
                包含切图碎片、配置文件 <code>config.json</code> 以及可视化说明书 <code>recipe.html</code> 的压缩包已经准备就绪。由于浏览器安全限制，请手动点击下方按钮进行保存。
              </p>
              <div className="flex gap-3">
                <a href={exportResult.url} download="UI_Crafter_Assets.zip" className="flex-1 bg-sky-500 hover:bg-sky-600 text-white font-bold py-3 rounded-lg flex items-center justify-center gap-2 transition-colors">
                  <Download size={18} /> 保存 ZIP 包到本地
                </a>
                <button onClick={handleCopyJson} className="px-6 bg-zinc-800 hover:bg-zinc-700 border border-zinc-700 text-white font-medium py-3 rounded-lg flex items-center justify-center gap-2 transition-colors">
                  <Copy size={18} /> 仅复制 JSON
                </button>
              </div>
            </div>
          </div>
        </div>
      )}
    </div>
  );
}

// ==========================================
// 专用组件：画廊卡片里的微缩结果渲染器
// ==========================================
function GalleryResultCanvas({ asset, config }) {
  const canvasRef = useRef(null);

  useEffect(() => {
    if (!asset || !canvasRef.current) return;
    const bounds = asset.manualOverrides.bounds || asset.analysis.bounds;
    const margins = asset.manualOverrides.margins || asset.analysis.margins;
    const an = asset.analysis;
    const c = canvasRef.current;
    const ctx2 = c.getContext('2d');
    
    const activeSym = an.symType !== 'None' && !asset.manualOverrides?.ignoreSym ? an.symType : 'None';
    const active9Slice = an.is9Slice && !asset.manualOverrides?.ignore9Slice;

    if (an.shouldSplit && an.islands.length > 0) {
      const isl = an.islands.reduce((prev, current) => (prev.w * prev.h > current.w * current.h) ? prev : current);
      let fW = isl.w, fH = isl.h;
      if (config.forceEven) { if (fW % 2 !== 0) fW += 1; if (fH % 2 !== 0) fH += 1; }
      c.width = fW; c.height = fH;
      ctx2.drawImage(asset.imgObj, isl.minX, isl.minY, isl.w, isl.h, 0, 0, isl.w, isl.h);
      return;
    }

    let sBounds = { ...bounds };
    let cw = bounds.maxX - bounds.minX + 1, ch = bounds.maxY - bounds.minY + 1;
    
    if (activeSym !== 'None') {
      if (activeSym === 'Both') { cw = Math.ceil(cw / 2); ch = Math.ceil(ch / 2); sBounds.maxX = bounds.minX + cw - 1; sBounds.maxY = bounds.minY + ch - 1; } 
      else if (activeSym === 'X') { cw = Math.ceil(cw / 2); sBounds.maxX = bounds.minX + cw - 1; } 
      else if (activeSym === 'Y') { ch = Math.ceil(ch / 2); sBounds.maxY = bounds.minY + ch - 1; }
    }

    let finalW = cw, finalH = ch;

    if (active9Slice && margins) {
      let cW = margins.stretchX ? 1 : (cw - margins.left - margins.right);
      let cH = margins.stretchY ? 1 : (ch - margins.top - margins.bottom);
      if(cW < 0) cW = 0; if(cH < 0) cH = 0;
      finalW = margins.left + cW + margins.right; finalH = margins.top + cH + margins.bottom;
      if (config.forceEven) { if (finalW % 2 !== 0) { finalW += 1; cW += 1; } if (finalH % 2 !== 0) { finalH += 1; cH += 1; } }
      c.width = finalW; c.height = finalH;
      
      ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.minY, margins.left, margins.top, 0, 0, margins.left, margins.top); 
      ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY, margins.right, margins.top, margins.left + cW, 0, margins.right, margins.top); 
      ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.maxY - margins.bottom + 1, margins.left, margins.bottom, 0, margins.top + cH, margins.left, margins.bottom); 
      ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.maxY - margins.bottom + 1, margins.right, margins.bottom, margins.left + cW, margins.top + cH, margins.right, margins.bottom); 
      if (margins.stretchX) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY, 1, margins.top, margins.left, 0, cW, margins.top); ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, 1, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom); }
      else if (cW > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.minY, cW, margins.top, margins.left, 0, cW, margins.top); ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, cW, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom); }
      if (margins.stretchY) { ctx2.drawImage(asset.imgObj, sBounds.minX, margins.stretchY.start || sBounds.minY + margins.top, margins.left, 1, 0, margins.top, margins.left, cH); ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, margins.stretchY.start || sBounds.minY + margins.top, margins.right, 1, margins.left + cW, margins.top, margins.right, cH); }
      else if (cH > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.minY + margins.top, margins.left, cH, 0, margins.top, margins.left, cH); ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY + margins.top, margins.right, cH, margins.left + cW, margins.top, margins.right, cH); }
      if (margins.stretchX && margins.stretchY) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, 1, 1, margins.left, margins.top, cW, cH); }
      else if (margins.stretchX && !margins.stretchY && cH > 0) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY + margins.top, 1, cH, margins.left, margins.top, cW, cH); }
      else if (!margins.stretchX && margins.stretchY && cW > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, cW, 1, margins.left, margins.top, cW, cH); }
      else if (!margins.stretchX && !margins.stretchY && cW > 0 && cH > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.minY + margins.top, cW, cH, margins.left, margins.top, cW, cH); }
    } else {
      if (config.forceEven) { if (finalW % 2 !== 0) finalW += 1; if (finalH % 2 !== 0) finalH += 1; }
      c.width = finalW; c.height = finalH;
      ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.minY, cw, ch, 0, 0, cw, ch);
    }
  }, [asset, config]);

  return (
    <div className="w-20 h-20 bg-zinc-900 rounded border border-sky-500/50 p-1 flex items-center justify-center relative checkerboard shadow-inner shadow-black/50">
      <canvas ref={canvasRef} className="max-w-full max-h-full object-contain" />
    </div>
  );
}


// ==========================================
// 3. CanvasEngine 组件
// ==========================================
function CanvasEngine({ asset, ui, setUi, onOverrideChange, onActionStart }) {
  const containerRef = useRef(null);
  const [isDraggingCanvas, setIsDraggingCanvas] = useState(false);

  const currentBounds = asset?.manualOverrides?.bounds || asset?.analysis?.bounds;
  const currentSymBounds = asset?.analysis?.symBounds || currentBounds;
  const currentMargins = asset?.manualOverrides?.margins || asset?.analysis?.margins;

  useEffect(() => {
    const handleWheel = (e) => {
      if (!containerRef.current) return;
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) {
        const zoomDelta = -e.deltaY * 0.005;
        setUi(p => ({ ...p, zoom: Math.min(Math.max(0.1, p.zoom + zoomDelta), 30) }));
      } else {
        setUi(p => ({ ...p, panX: p.panX - e.deltaX, panY: p.panY - e.deltaY }));
      }
    };
    const node = containerRef.current;
    if (node) node.addEventListener('wheel', handleWheel, { passive: false });
    return () => { if (node) node.removeEventListener('wheel', handleWheel); };
  }, [setUi]);

  const handlePointerDown = (e) => { if (e.button === 1 || e.spaceKey) { setIsDraggingCanvas(true); document.body.style.cursor = 'grabbing'; } };

  useEffect(() => {
    const handlePointerMove = (e) => { if (isDraggingCanvas) setUi(p => ({ ...p, panX: p.panX + e.movementX, panY: p.panY + e.movementY })); };
    const handlePointerUp = () => { setIsDraggingCanvas(false); document.body.style.cursor = 'default'; };
    if (isDraggingCanvas) { window.addEventListener('pointermove', handlePointerMove); window.addEventListener('pointerup', handlePointerUp); }
    return () => { window.removeEventListener('pointermove', handlePointerMove); window.removeEventListener('pointerup', handlePointerUp); };
  }, [isDraggingCanvas, setUi]);

  const gridStyle = useMemo(() => {
    // 修复：背景网格的坐标同样采用 50% 居中偏移对齐
    if (ui.zoom > 8) {
      return {
        backgroundImage: `linear-gradient(to right, rgba(255,255,255,0.06) 1px, transparent 1px), linear-gradient(to bottom, rgba(255,255,255,0.06) 1px, transparent 1px)`,
        backgroundSize: `${ui.zoom}px ${ui.zoom}px`, backgroundPosition: `calc(50% + ${ui.panX}px) calc(50% + ${ui.panY}px)`
      };
    } else {
      const step = ui.zoom * 20;
      return {
        backgroundImage: `linear-gradient(to right, rgba(255,255,255,0.02) 1px, transparent 1px), linear-gradient(to bottom, rgba(255,255,255,0.02) 1px, transparent 1px)`,
        backgroundSize: `${step}px ${step}px`, backgroundPosition: `calc(50% + ${ui.panX}px) calc(50% + ${ui.panY}px)`
      };
    }
  }, [ui.zoom, ui.panX, ui.panY]);

  if (!asset) return <div className="absolute inset-0 flex items-center justify-center text-zinc-700 text-xs">暂无内容</div>;

  return (
    <div ref={containerRef} className="absolute inset-0 overflow-hidden cursor-grab active:cursor-grabbing" onPointerDown={handlePointerDown} style={gridStyle}>
      {/* 修复：将 origin-top-left 修改为 top: 50% left: 50%，剥离 vw 和 vh 的错误影响 */}
      <div className="absolute" style={{ top: '50%', left: '50%', transform: `translate(${ui.panX}px, ${ui.panY}px) scale(${ui.zoom})` }}>
        <div className="relative shadow-2xl" style={{ width: asset.dimensions.w, height: asset.dimensions.h, transform: 'translate(-50%, -50%)', backgroundColor: '#27272a' }}>
          <img src={asset.src} className="absolute inset-0 w-full h-full opacity-90 pointer-events-none" style={{ imageRendering: ui.zoom > 3 ? 'pixelated' : 'auto' }} alt="" />
          <svg className="absolute inset-0 w-full h-full overflow-visible z-10 pointer-events-auto">
            {currentBounds && <InteractiveBounds bounds={currentBounds} assetId={asset.id} zoom={ui.zoom} onChange={onOverrideChange} onActionStart={onActionStart} />}
            
            {asset.analysis.symType !== 'None' && currentBounds && (
               <g className="sym-layer pointer-events-none">
                 {['X', 'Both'].includes(asset.analysis.symType) && <line x1={currentBounds.minX + (currentBounds.maxX - currentBounds.minX)/2} y1={currentBounds.minY} x2={currentBounds.minX + (currentBounds.maxX - currentBounds.minX)/2} y2={currentBounds.maxY} stroke="#3b82f6" strokeWidth={Math.max(1/ui.zoom, 0.5)} />}
                 {['Y', 'Both'].includes(asset.analysis.symType) && <line x1={currentBounds.minX} y1={currentBounds.minY + (currentBounds.maxY - currentBounds.minY)/2} x2={currentBounds.maxX} y2={currentBounds.minY + (currentBounds.maxY - currentBounds.minY)/2} stroke="#3b82f6" strokeWidth={Math.max(1/ui.zoom, 0.5)} />}
               </g>
            )}

            {asset.analysis.is9Slice && currentMargins && currentSymBounds && <InteractiveMargins margins={currentMargins} bounds={currentSymBounds} assetId={asset.id} zoom={ui.zoom} onChange={onOverrideChange} onActionStart={onActionStart} />}
          </svg>
        </div>
      </div>
    </div>
  );
}

// ==========================================
// 4. Interactive SVGs
// ==========================================
function InteractiveBounds({ bounds, assetId, zoom, onChange, onActionStart }) {
  const strokeWidth = Math.max(1 / zoom, 0.5), handleSize = Math.max(8 / zoom, 2);

  const createDragHandler = (edge) => (e) => {
    e.stopPropagation(); if (onActionStart) onActionStart(); 
    const startValue = bounds[edge], startMouse = edge === 'minX' || edge === 'maxX' ? e.clientX : e.clientY;
    const onMove = (moveEvent) => {
      const deltaScreen = (edge === 'minX' || edge === 'maxX' ? moveEvent.clientX : moveEvent.clientY) - startMouse;
      let newValue = startValue + Math.round(deltaScreen / zoom);
      if (edge === 'minX') newValue = Math.min(newValue, bounds.maxX - 1); if (edge === 'maxX') newValue = Math.max(newValue, bounds.minX + 1);
      if (edge === 'minY') newValue = Math.min(newValue, bounds.maxY - 1); if (edge === 'maxY') newValue = Math.max(newValue, bounds.minY + 1);
      onChange(assetId, 'bounds', { [edge]: newValue });
    };
    const onUp = () => { window.removeEventListener('pointermove', onMove); window.removeEventListener('pointerup', onUp); };
    window.addEventListener('pointermove', onMove); window.addEventListener('pointerup', onUp);
  };

  return (
    <g className="bounds-layer">
      <rect x={bounds.minX} y={bounds.minY} width={bounds.maxX - bounds.minX} height={bounds.maxY - bounds.minY} fill="none" stroke="#22c55e" strokeWidth={strokeWidth} strokeDasharray={`${4/zoom},${4/zoom}`} />
      <line x1={bounds.minX} y1={bounds.minY} x2={bounds.minX} y2={bounds.maxY} stroke="transparent" strokeWidth={handleSize} className="cursor-col-resize hover:stroke-green-500/50" onPointerDown={createDragHandler('minX')} />
      <line x1={bounds.maxX} y1={bounds.minY} x2={bounds.maxX} y2={bounds.maxY} stroke="transparent" strokeWidth={handleSize} className="cursor-col-resize hover:stroke-green-500/50" onPointerDown={createDragHandler('maxX')} />
      <line x1={bounds.minX} y1={bounds.minY} x2={bounds.maxX} y2={bounds.minY} stroke="transparent" strokeWidth={handleSize} className="cursor-row-resize hover:stroke-green-500/50" onPointerDown={createDragHandler('minY')} />
      <line x1={bounds.minX} y1={bounds.maxY} x2={bounds.maxX} y2={bounds.maxY} stroke="transparent" strokeWidth={handleSize} className="cursor-row-resize hover:stroke-green-500/50" onPointerDown={createDragHandler('maxY')} />
    </g>
  );
}

function InteractiveMargins({ margins, bounds, assetId, zoom, onChange, onActionStart }) {
  const strokeWidth = Math.max(1 / zoom, 0.5), handleSize = Math.max(10 / zoom, 3);
  const lineLeftX = bounds.minX + margins.left, lineRightX = bounds.maxX - margins.right, lineTopY = bounds.minY + margins.top, lineBottomY = bounds.maxY - margins.bottom;

  const createDragHandler = (marginType) => (e) => {
    e.stopPropagation(); if (onActionStart) onActionStart(); 
    const startValue = margins[marginType], startMouse = (marginType === 'left' || marginType === 'right') ? e.clientX : e.clientY;
    const onMove = (moveEvent) => {
      let deltaImage = Math.round(((marginType === 'left' || marginType === 'right' ? moveEvent.clientX : moveEvent.clientY) - startMouse) / zoom);
      if (marginType === 'right' || marginType === 'bottom') deltaImage = -deltaImage;
      onChange(assetId, 'margins', { [marginType]: Math.max(0, startValue + deltaImage) });
    };
    const onUp = () => { window.removeEventListener('pointermove', onMove); window.removeEventListener('pointerup', onUp); };
    window.addEventListener('pointermove', onMove); window.addEventListener('pointerup', onUp);
  };

  return (
    <g className="margins-layer opacity-80 hover:opacity-100">
      <line x1={lineLeftX} y1={bounds.minY} x2={lineLeftX} y2={bounds.maxY} stroke="#ef4444" strokeWidth={strokeWidth} strokeDasharray={`${2/zoom},${2/zoom}`} pointerEvents="none"/>
      <line x1={lineRightX} y1={bounds.minY} x2={lineRightX} y2={bounds.maxY} stroke="#ef4444" strokeWidth={strokeWidth} strokeDasharray={`${2/zoom},${2/zoom}`} pointerEvents="none"/>
      <line x1={bounds.minX} y1={lineTopY} x2={bounds.maxX} y2={lineTopY} stroke="#ef4444" strokeWidth={strokeWidth} strokeDasharray={`${2/zoom},${2/zoom}`} pointerEvents="none"/>
      <line x1={bounds.minX} y1={lineBottomY} x2={bounds.maxX} y2={lineBottomY} stroke="#ef4444" strokeWidth={strokeWidth} strokeDasharray={`${2/zoom},${2/zoom}`} pointerEvents="none"/>

      <g className="cursor-col-resize hover:stroke-red-500/50" onPointerDown={createDragHandler('left')}><line x1={lineLeftX} y1={bounds.minY} x2={lineLeftX} y2={bounds.maxY} stroke="transparent" strokeWidth={handleSize} /><circle cx={lineLeftX} cy={bounds.minY + (bounds.maxY-bounds.minY)/2} r={handleSize*0.6} fill="#ef4444" /></g>
      <g className="cursor-col-resize hover:stroke-red-500/50" onPointerDown={createDragHandler('right')}><line x1={lineRightX} y1={bounds.minY} x2={lineRightX} y2={bounds.maxY} stroke="transparent" strokeWidth={handleSize} /><circle cx={lineRightX} cy={bounds.minY + (bounds.maxY-bounds.minY)/2} r={handleSize*0.6} fill="#ef4444" /></g>
      <g className="cursor-row-resize hover:stroke-red-500/50" onPointerDown={createDragHandler('top')}><line x1={bounds.minX} y1={lineTopY} x2={bounds.maxX} y2={lineTopY} stroke="transparent" strokeWidth={handleSize} /><circle cx={bounds.minX + (bounds.maxX-bounds.minX)/2} cy={lineTopY} r={handleSize*0.6} fill="#ef4444" /></g>
      <g className="cursor-row-resize hover:stroke-red-500/50" onPointerDown={createDragHandler('bottom')}><line x1={bounds.minX} y1={lineBottomY} x2={bounds.maxX} y2={lineBottomY} stroke="transparent" strokeWidth={handleSize} /><circle cx={bounds.minX + (bounds.maxX-bounds.minX)/2} cy={lineBottomY} r={handleSize*0.6} fill="#ef4444" /></g>
    </g>
  );
}

// ==========================================
// 5. 实时结果预览组件 SlicedPreview
// ==========================================
function SlicedPreview({ asset, config }) {
  const containerRef = useRef(null);

  useEffect(() => {
    if (!asset || !containerRef.current) return;
    const container = containerRef.current;
    container.innerHTML = '';

    const bounds = asset.manualOverrides.bounds || asset.analysis.bounds;
    const margins = asset.manualOverrides.margins || asset.analysis.margins;
    const an = asset.analysis;
    const activeSym = an.symType !== 'None' && !asset.manualOverrides?.ignoreSym ? an.symType : 'None';
    const active9Slice = an.is9Slice && !asset.manualOverrides?.ignore9Slice;

    const createNode = (cElem, w, h, name) => {
      const item = document.createElement('div');
      item.className = 'flex flex-col items-center gap-1 bg-zinc-950/50 rounded p-1.5 border border-zinc-700/50';
      cElem.className = 'max-w-[120px] max-h-[120px] object-contain checkerboard shadow-sm rounded-sm';
      item.innerHTML = `<div class="text-[9px] text-zinc-400 font-mono text-center truncate max-w-[120px]" title="${name}">${name}</div><div class="text-[9px] text-zinc-500 font-bold">${w} × ${h}</div>`;
      item.insertBefore(cElem, item.lastChild); container.appendChild(item);
    };

    if (an.shouldSplit) {
      an.islands.forEach((isl, idx) => {
        let fW = isl.w, fH = isl.h;
        if (config.forceEven) { if (fW % 2 !== 0) fW += 1; if (fH % 2 !== 0) fH += 1; }
        const c = document.createElement('canvas'); c.width = fW; c.height = fH;
        c.getContext('2d').drawImage(asset.imgObj, isl.minX, isl.minY, isl.w, isl.h, 0, 0, isl.w, isl.h);
        createNode(c, fW, fH, `${asset.name}_p${idx}.png`);
      });
      return;
    }

    let sBounds = { ...bounds };
    let cw = bounds.maxX - bounds.minX + 1, ch = bounds.maxY - bounds.minY + 1, ext = "";
    
    if (activeSym !== 'None') {
      if (activeSym === 'Both') { ext += "_mirBoth"; cw = Math.ceil(cw/2); ch = Math.ceil(ch/2); sBounds.maxX = bounds.minX + cw - 1; sBounds.maxY = bounds.minY + ch - 1; } 
      else if (activeSym === 'X') { ext += "_mirX"; cw = Math.ceil(cw/2); sBounds.maxX = bounds.minX + cw - 1; } 
      else if (activeSym === 'Y') { ext += "_mirY"; ch = Math.ceil(ch/2); sBounds.maxY = bounds.minY + ch - 1; }
    }

    let finalW = cw, finalH = ch;

    if (active9Slice && margins) {
      ext += "_9s";
      let cW = margins.stretchX ? 1 : (cw - margins.left - margins.right);
      let cH = margins.stretchY ? 1 : (ch - margins.top - margins.bottom);
      if(cW < 0) cW = 0; if(cH < 0) cH = 0;
      finalW = margins.left + cW + margins.right; finalH = margins.top + cH + margins.bottom;
      if (config.forceEven) { if (finalW % 2 !== 0) { finalW += 1; cW += 1; } if (finalH % 2 !== 0) { finalH += 1; cH += 1; } }
      
      const c = document.createElement('canvas'); c.width = finalW; c.height = finalH; const ctx2 = c.getContext('2d');
      ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.minY, margins.left, margins.top, 0, 0, margins.left, margins.top); 
      ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY, margins.right, margins.top, margins.left + cW, 0, margins.right, margins.top); 
      ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.maxY - margins.bottom + 1, margins.left, margins.bottom, 0, margins.top + cH, margins.left, margins.bottom); 
      ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.maxY - margins.bottom + 1, margins.right, margins.bottom, margins.left + cW, margins.top + cH, margins.right, margins.bottom); 
      if (margins.stretchX) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY, 1, margins.top, margins.left, 0, cW, margins.top); ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, 1, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom); }
      else if (cW > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.minY, cW, margins.top, margins.left, 0, cW, margins.top); ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.maxY - margins.bottom + 1, cW, margins.bottom, margins.left, margins.top + cH, cW, margins.bottom); }
      if (margins.stretchY) { ctx2.drawImage(asset.imgObj, sBounds.minX, margins.stretchY.start || sBounds.minY + margins.top, margins.left, 1, 0, margins.top, margins.left, cH); ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, margins.stretchY.start || sBounds.minY + margins.top, margins.right, 1, margins.left + cW, margins.top, margins.right, cH); }
      else if (cH > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX, sBounds.minY + margins.top, margins.left, cH, 0, margins.top, margins.left, cH); ctx2.drawImage(asset.imgObj, sBounds.maxX - margins.right + 1, sBounds.minY + margins.top, margins.right, cH, margins.left + cW, margins.top, margins.right, cH); }
      if (margins.stretchX && margins.stretchY) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, 1, 1, margins.left, margins.top, cW, cH); }
      else if (margins.stretchX && !margins.stretchY && cH > 0) { ctx2.drawImage(asset.imgObj, margins.stretchX.start || sBounds.minX + margins.left, sBounds.minY + margins.top, 1, cH, margins.left, margins.top, cW, cH); }
      else if (!margins.stretchX && margins.stretchY && cW > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, margins.stretchY.start || sBounds.minY + margins.top, cW, 1, margins.left, margins.top, cW, cH); }
      else if (!margins.stretchX && !margins.stretchY && cW > 0 && cH > 0) { ctx2.drawImage(asset.imgObj, sBounds.minX + margins.left, sBounds.minY + margins.top, cW, cH, margins.left, margins.top, cW, cH); }
      createNode(c, finalW, finalH, `${asset.name}${ext}.png`);
    } else {
      if (config.forceEven) { if (finalW % 2 !== 0) finalW += 1; if (finalH % 2 !== 0) finalH += 1; }
      const c = document.createElement('canvas'); c.width = finalW; c.height = finalH;
      c.getContext('2d').drawImage(asset.imgObj, sBounds.minX, sBounds.minY, cw, ch, 0, 0, cw, ch);
      createNode(c, finalW, finalH, `${asset.name}${ext}.png`);
    }
  }, [asset, config.forceEven]);

  if (!asset) return null;

  return (
    <div className="p-3 border border-zinc-700/60 bg-zinc-900/80 backdrop-blur-md rounded-xl shadow-2xl flex flex-col items-center min-w-[140px] pointer-events-auto">
      <div className="flex items-center gap-1.5 text-[10px] text-zinc-400 font-bold tracking-wider uppercase mb-3">
        <Eye size={12} className="text-sky-400" /> 最终引擎切片预览
      </div>
      <div ref={containerRef} className="flex flex-wrap gap-2 justify-center max-w-[400px] max-h-[300px] overflow-auto custom-scrollbar"></div>
    </div>
  );
}

// ==========================================
// 6. PropertiesPanel 右侧面板
// ==========================================
function PropertiesPanel({ asset, config, setConfig, onClearMemory, onManualOverride, onActionStart, onResetOverride }) {
  const currentBounds = asset?.manualOverrides?.bounds || asset?.analysis?.bounds;
  const currentMargins = asset?.manualOverrides?.margins || asset?.analysis?.margins;
  const activeSym = asset?.analysis?.symType !== 'None' && !asset?.manualOverrides?.ignoreSym ? asset?.analysis?.symType : 'None';
  const active9Slice = asset?.analysis?.is9Slice && !asset?.manualOverrides?.ignore9Slice;
  const hasManual = asset?.manualOverrides?.bounds || asset?.manualOverrides?.margins || asset?.manualOverrides?.ignore9Slice !== undefined || asset?.manualOverrides?.ignoreSym !== undefined;

  let finalW = '-', finalH = '-';
  if (asset?.analysis?.valid && currentBounds) {
    let cw = currentBounds.maxX - currentBounds.minX + 1, ch = currentBounds.maxY - currentBounds.minY + 1;
    if (activeSym === 'Both') { cw = Math.ceil(cw/2); ch = Math.ceil(ch/2); }
    else if (activeSym === 'X') { cw = Math.ceil(cw/2); }
    else if (activeSym === 'Y') { ch = Math.ceil(ch/2); }

    if (active9Slice && currentMargins) {
        let cW = currentMargins.stretchX ? 1 : (cw - currentMargins.left - currentMargins.right);
        let cH = currentMargins.stretchY ? 1 : (ch - currentMargins.top - currentMargins.bottom);
        if(cW < 0) cW = 0; if(cH < 0) cH = 0;
        finalW = currentMargins.left + cW + currentMargins.right; finalH = currentMargins.top + cH + currentMargins.bottom;
        if (config.forceEven) { if (finalW % 2 !== 0) finalW += 1; if (finalH % 2 !== 0) finalH += 1; }
    } else {
        finalW = cw; finalH = ch;
        if (config.forceEven) { if (finalW % 2 !== 0) finalW += 1; if (finalH % 2 !== 0) finalH += 1; }
    }
  }

  const updateConfig = (key, val) => { onActionStart(); setConfig(prev => ({ ...prev, [key]: val })); };

  // 处理面板中边距的更新
  const handleMarginUpdate = (marginType, newValue) => {
      onActionStart();
      // 获取当前最新的 margins，如果没有则初始化一个默认值
      const current = asset?.manualOverrides?.margins || asset?.analysis?.margins || { top: 0, right: 0, bottom: 0, left: 0 };
      
      // 简单边界保护，防止负数
      const safeValue = Math.max(0, newValue);
      onManualOverride(asset.id, 'margins', { ...current, [marginType]: safeValue });
  };

  return (
    <div className="flex flex-col bg-zinc-900 pb-12">
      {/* ... 记忆与校正提示保持不变 ... */}
      {asset.flags.appliedHeuristic ? (
        <div className="bg-amber-500/10 border-b border-amber-500/20 px-4 py-3 flex items-start gap-3">
          <BadgeInfo className="text-amber-500 mt-0.5 shrink-0" size={16} />
          <div className="flex-1">
            <div className="text-xs text-amber-500 font-bold leading-tight">已套用本地记忆规则</div>
            <div className="text-[10px] text-amber-500/70 mt-1 leading-relaxed">系统已自动套用您历史拖拽的红绿辅助线或忽略配置。</div>
            <button onClick={() => onResetOverride(asset.id)} className="mt-2 px-2 py-1 bg-red-500/20 hover:bg-red-500/40 text-red-400 text-[9px] rounded border border-red-500/30 transition-colors flex items-center gap-1">
              <RotateCcw size={10} /> 恢复默认并清除记忆
            </button>
          </div>
        </div>
      ) : hasManual && (
        <div className="bg-sky-500/10 border-b border-sky-500/20 px-4 py-3 flex items-start gap-3">
          <AlertTriangle className="text-sky-500 mt-0.5 shrink-0" size={16} />
          <div className="flex-1">
            <div className="text-xs text-sky-500 font-bold leading-tight">已记录人工校正</div>
            <div className="text-[10px] text-sky-500/70 mt-1 leading-relaxed">此修改已存入本地记忆库。下次处理相似图片将自动生效。</div>
            <button onClick={() => onResetOverride(asset.id)} className="mt-2 px-2 py-1 bg-red-500/20 hover:bg-red-500/40 text-red-400 text-[9px] rounded border border-red-500/30 transition-colors flex items-center gap-1">
              <RotateCcw size={10} /> 撤销校正
            </button>
          </div>
        </div>
      )}

      {/* ... 全局配置保持不变 ... */}
      <div className="p-4 border-b border-zinc-800">
        <div className="flex items-center justify-between mb-4">
          <h3 className="text-xs font-bold text-zinc-400 uppercase tracking-wider flex items-center gap-2"><Settings size={14}/> 全局管线配置</h3>
          <button onClick={onClearMemory} className="text-[9px] text-zinc-500 hover:text-red-400 flex items-center gap-1 transition-colors"><Trash2 size={10} /> 清空全部</button>
        </div>
        <div className="mb-4"><FigmaNumberInput label="全局 Alpha 容差" value={config.threshold} min={0} max={255} onChange={v => updateConfig('threshold', v)} onActionStart={onActionStart} /></div>
        <div className="space-y-4">
           <ToggleRow label="自动收缩包围盒 (Trim)" checked={config.trim} onChange={v => updateConfig('trim', v)} />
           <ToggleRow label="强制偶数像素对齐" checked={config.forceEven} onChange={v => updateConfig('forceEven', v)} highlight />
           <ToggleRow label="孤岛连通域拆分 (Split)" checked={config.split} onChange={v => updateConfig('split', v)} />
           <ToggleRow label="二维对称检测 (Symmetry)" checked={config.sym} onChange={v => updateConfig('sym', v)} />
           <div className="flex flex-col">
             <ToggleRow label="九宫格极限压缩 (9-Slice)" checked={config.slice9} onChange={v => updateConfig('slice9', v)} />
             {config.slice9 && (
               <div className="pl-3 py-1 border-l-2 border-zinc-700 ml-1 mt-2 mb-1 bg-zinc-800/30 rounded-r-md">
                 <FigmaNumberInput label="检测步长 (Step)" title="按像素跨度进行扫描，大跨度可忽略微弱材质变化" value={config.slice9Step} min={1} max={20} onChange={v => updateConfig('slice9Step', v)} onActionStart={onActionStart} />
                 <FigmaNumberInput label="最小连击 (Min)" title="连续多少像素一致才算有效平铺区域" value={config.slice9Min} min={2} max={100} onChange={v => updateConfig('slice9Min', v)} onActionStart={onActionStart} />
                 <FigmaNumberInput label="色彩容差 (Tol)" title="判断像素相同时允许的RGB色彩容差" value={config.slice9Tol} min={0} max={255} onChange={v => updateConfig('slice9Tol', v)} onActionStart={onActionStart} />
               </div>
             )}
           </div>
        </div>
      </div>

      <div className="p-4">
        {/* ... 输出数据与忽略按钮保持不变 ... */}
        <h3 className="text-xs font-bold text-zinc-400 uppercase tracking-wider mb-3 flex items-center gap-2"><FileJson size={14}/> 最终输出数据</h3>
        
        <div className="flex gap-2 mb-3">
          {asset.analysis.symType !== 'None' && (
            <button onClick={() => { onActionStart(); onManualOverride(asset.id, 'ignoreSym', !asset.manualOverrides?.ignoreSym); }} className={`flex-1 py-1.5 rounded text-[10px] font-bold border transition-colors ${asset.manualOverrides?.ignoreSym ? 'bg-zinc-800 text-zinc-500 border-zinc-700' : 'bg-blue-500/10 text-blue-400 border-blue-500/30 hover:bg-blue-500/20'}`}>
              {asset.manualOverrides?.ignoreSym ? '🚫 已禁用对称' : '✓ 启用对称切片'}
            </button>
          )}
          {asset.analysis.is9Slice && (
            <button onClick={() => { onActionStart(); onManualOverride(asset.id, 'ignore9Slice', !asset.manualOverrides?.ignore9Slice); }} className={`flex-1 py-1.5 rounded text-[10px] font-bold border transition-colors ${asset.manualOverrides?.ignore9Slice ? 'bg-zinc-800 text-zinc-500 border-zinc-700' : 'bg-yellow-500/10 text-yellow-500 border-yellow-500/30 hover:bg-yellow-500/20'}`}>
              {asset.manualOverrides?.ignore9Slice ? '🚫 已禁用 9-Slice' : '✓ 启用 9-Slice'}
            </button>
          )}
        </div>

        <div className="grid grid-cols-2 gap-2 mb-4">
          <DataBox label="W (输出)" value={finalW} />
          <DataBox label="H (输出)" value={finalH} />
          <DataBox label="OffsetX" value={currentBounds ? currentBounds.minX : '-'} highlight />
          <DataBox label="OffsetY" value={currentBounds ? currentBounds.minY : '-'} highlight />
        </div>

        {/* 核心修改：将九宫格边距展示改为可拖拽输入的 FigmaNumberInput */}
        {active9Slice && currentMargins && (
          <div className="border border-red-500/20 bg-red-500/5 rounded-md p-3 mb-4">
            <div className="text-[10px] text-red-400 font-medium mb-3 flex justify-between items-center">
              <span>9-SLICE 边距微调</span>
              <button className="text-[9px] underline hover:text-red-300" onClick={() => { onActionStart(); onManualOverride(asset.id, 'margins', { top: 10, right: 10, bottom: 10, left: 10 }); }}>重置为10px</button>
            </div>
            <div className="grid grid-cols-2 gap-x-4 gap-y-2">
                 <FigmaNumberInput 
                    label="Top (上)" 
                    value={currentMargins.top} 
                    min={0} 
                    onChange={v => handleMarginUpdate('top', v)} 
                    onActionStart={onActionStart} 
                 />
                 <FigmaNumberInput 
                    label="Right (右)" 
                    value={currentMargins.right} 
                    min={0} 
                    onChange={v => handleMarginUpdate('right', v)} 
                    onActionStart={onActionStart} 
                 />
                 <FigmaNumberInput 
                    label="Bottom (下)" 
                    value={currentMargins.bottom} 
                    min={0} 
                    onChange={v => handleMarginUpdate('bottom', v)} 
                    onActionStart={onActionStart} 
                 />
                 <FigmaNumberInput 
                    label="Left (左)" 
                    value={currentMargins.left} 
                    min={0} 
                    onChange={v => handleMarginUpdate('left', v)} 
                    onActionStart={onActionStart} 
                 />
            </div>
          </div>
        )}
      </div>
    </div>
  );
}

const ToggleRow = ({ label, checked, onChange, highlight }) => (
  <label className="flex items-center justify-between cursor-pointer group py-1">
    <span className={`text-xs transition-colors ${highlight ? 'text-sky-400 font-medium' : 'text-zinc-300 group-hover:text-white'}`}>{label}</span>
    <div className="relative">
      <input type="checkbox" className="sr-only toggle-checkbox" checked={checked} onChange={e => onChange(e.target.checked)} />
      <div className={`block w-8 h-4 rounded-full transition-colors ${checked ? 'bg-sky-500' : 'bg-zinc-700'}`}></div>
      <div className={`absolute left-0.5 top-0.5 bg-white w-3 h-3 rounded-full transition-transform ${checked ? 'translate-x-4' : ''}`}></div>
    </div>
  </label>
);

const DataBox = ({ label, value, highlight }) => (
  <div className="bg-zinc-800 border border-zinc-700 rounded px-3 py-2 flex justify-between items-center shadow-inner">
    <span className="text-[10px] text-zinc-500 font-mono">{label}</span>
    <span className={`text-xs font-mono ${highlight ? 'text-sky-400' : 'text-zinc-200'}`}>{value}</span>
  </div>
);

const FigmaNumberInput = ({ label, value, onChange, onActionStart, min = -Infinity, max = Infinity, title }) => {
  const [isEditing, setIsEditing] = useState(false);
  const [tempValue, setTempValue] = useState(value);
  const dragRef = useRef({ startX: 0, startVal: 0 });

  useEffect(() => { if (!isEditing) setTempValue(value); }, [value, isEditing]);

  const handlePointerDown = (e) => {
    e.preventDefault(); if (onActionStart) onActionStart();
    document.body.style.cursor = 'ew-resize';
    dragRef.current = { startX: e.clientX, startVal: value };
    const handlePointerMove = (moveEvent) => {
      const deltaX = moveEvent.clientX - dragRef.current.startX;
      let newVal = Math.round(dragRef.current.startVal + deltaX * 0.8);
      onChange(Math.max(min, Math.min(max, newVal)));
    };
    const handlePointerUp = () => { document.body.style.cursor = 'default'; window.removeEventListener('pointermove', handlePointerMove); window.removeEventListener('pointerup', handlePointerUp); };
    window.addEventListener('pointermove', handlePointerMove); window.addEventListener('pointerup', handlePointerUp);
  };

  const handleInputBlur = () => {
    setIsEditing(false); let parsed = parseInt(tempValue, 10);
    if (isNaN(parsed)) parsed = value;
    onChange(Math.max(min, Math.min(max, parsed)));
  };

  const handleInputKeyDown = (e) => {
    if (e.key === 'Enter') handleInputBlur();
    if (e.key === 'ArrowUp') { e.preventDefault(); onChange(Math.min(max, value + 1)); }
    if (e.key === 'ArrowDown') { e.preventDefault(); onChange(Math.max(min, value - 1)); }
  };

  return (
    <div className="flex items-center justify-between py-1.5 group">
      <span className="text-[10px] text-zinc-400 hover:text-zinc-200 transition-colors select-none cursor-ew-resize flex-1" title={title} onPointerDown={handlePointerDown}>{label}</span>
      <div className="w-12 ml-2 relative">
        {isEditing ? <input autoFocus type="number" className="w-full bg-zinc-950 border border-sky-500 rounded text-[10px] font-mono text-zinc-200 outline-none text-right px-1 py-0.5" value={tempValue} onChange={e => setTempValue(e.target.value)} onBlur={handleInputBlur} onKeyDown={handleInputKeyDown} />
        : <div className="w-full bg-transparent border border-transparent group-hover:border-zinc-700 hover:bg-zinc-800/50 rounded text-[10px] font-mono text-zinc-300 text-right px-1 py-0.5 cursor-text transition-colors" onClick={() => { if(onActionStart) onActionStart(); setIsEditing(true); }}>{value}</div>}
      </div>
    </div>
  );
};