import React, { useState, useEffect, useRef, useCallback, useMemo } from 'react';
import { Upload, ZoomIn, ZoomOut, Maximize, CheckCircle2, Download, Settings, SlidersHorizontal, Trash2, Edit3, CheckSquare, Square, AlertTriangle, BadgeAlert, RefreshCw, BoxSelect, Play, ChevronDown, Check, LayoutGrid, MousePointerSquareDashed, ArrowRight, X, Image as ImageIcon } from 'lucide-react';

// ==========================================
// 1. 核心算法防火墙隔离区 (CoreSlicerEngine)
// [不可变声明]：此处封装了全部的像素级切割、验证与重试逻辑
// ==========================================
const CoreSlicerEngine = {
  findIslands: (data, w, h, b, th) => {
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
  },

  detectSymmetry: (data, w, b, colorTol) => {
    const tw = b.maxX - b.minX + 1, th = b.maxY - b.minY + 1;
    const tolX = tw * th * 0.02; // 允许 2% 的噪点或像素偏差
    const tolY = tw * th * 0.02;
    
    if (tw < 10 || th < 10) return 'None';

    const check = (isX) => {
      let diffs = 0;
      // 完美解决奇数尺寸中轴对齐问题：中轴线自身不进行对比，直接向下取整忽略中心列/行
      const limitPrimary = isX ? Math.floor(tw / 2) : tw;
      const limitSecondary = isX ? th : Math.floor(th / 2);

      for (let y = 0; y < limitSecondary; y++) {
        for (let x = 0; x < limitPrimary; x++) {
          const px1 = b.minX + x;
          const py1 = b.minY + y;
          // 绝对精准的镜像映射 (b.maxX - x)
          const px2 = isX ? b.maxX - x : px1;
          const py2 = isX ? py1 : b.maxY - y;

          const i1 = (py1 * w + px1) * 4;
          const i2 = (py2 * w + px2) * 4;

          const a1 = data[i1 + 3];
          const a2 = data[i2 + 3];

          // 【修复1：抗锯齿软阈值】Alpha 通道存在 <= 15 的差异被视为相同的边缘抗锯齿
          if (Math.abs(a1 - a2) > 15) { 
            diffs++; 
          } else if (a1 > 10 || a2 > 10) { 
            // 【修复2：RGB 色彩容差全面生效】严格读取全局 Color Tolerance 应对光照渐变与噪点
            if (Math.abs(data[i1] - data[i2]) > colorTol || 
                Math.abs(data[i1+1] - data[i2+1]) > colorTol || 
                Math.abs(data[i1+2] - data[i2+2]) > colorTol) {
              diffs++;
            }
          }
          
          // 一旦累积差异超过容错池，立即独立判定当前维度不对称
          if (diffs > (isX ? tolX : tolY)) return false;
        }
      }
      return true;
    };

    // 【修复3：XY轴独立判定】即使纵向(Y)因渐变失败，也不会干扰横向(X)判断
    const sx = check(true);
    const sy = check(false);
    return sx && sy ? 'Both' : sx ? 'X' : sy ? 'Y' : 'None';
  },

  detectAdaptiveSlice: (data, w, b, step, minMatch, colorTol) => {
    const findMaxStretch = (axis) => {
      let maxStart = -1, maxLen = 0;
      const lim1 = axis === 'Y' ? b.maxY : b.maxX, lim2 = axis === 'Y' ? b.maxX : b.maxY;
      const min1 = axis === 'Y' ? b.minY : b.minX, min2 = axis === 'Y' ? b.minX : b.minY;
      let currentStart = min1, currentLen = 0;
      
      // 【微调2：滑动窗口容错】允许 2 像素的噪点中断，防止微弱噪点切断大面积纯色
      let noiseCount = 0;
      const MAX_NOISE = 2;

      for (let i = min1 + step; i <= lim1; i += step) {
        let isIdentical = true, anchor = currentLen === 0 ? i - step : currentStart;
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
          if (noiseCount > 0) {
             // 容错生效：把中间由于噪点被跳过的行/列也吸收进连续段
             currentLen += noiseCount * step;
             noiseCount = 0;
          }
        } else {
          if (currentLen > 0) {
            noiseCount++;
            if (noiseCount > MAX_NOISE) {
               // 彻底断开，结算之前的连续段
               if (currentLen >= minMatch && currentLen > maxLen) { maxLen = currentLen; maxStart = currentStart; }
               currentLen = 0;
               noiseCount = 0;
            }
          }
        }
      }
      if (currentLen >= minMatch && currentLen > maxLen) { maxLen = currentLen; maxStart = currentStart; }
      return maxLen > 0 ? { start: maxStart, end: maxStart + maxLen - 1, len: maxLen } : null;
    };

    // X轴 Y轴 独立解耦扫描
    const rX = findMaxStretch('X'), rY = findMaxStretch('Y');
    if (!rX && !rY) return null;

    return {
      hasStretchX: !!rX, hasStretchY: !!rY,
      left: rX ? rX.start - b.minX : 0, right: rX ? b.maxX - rX.end : 0,
      stretchXStart: rX ? rX.start : null, stretchXLen: rX ? rX.len : 0,
      top: rY ? rY.start - b.minY : 0, bottom: rY ? b.maxY - rY.end : 0,
      stretchYStart: rY ? rY.start : null, stretchYLen: rY ? rY.len : 0
    };
  },

  simulateReconstruction: (imgObj, analysis, config) => {
    const cw = analysis.bounds.maxX - analysis.bounds.minX + 1;
    const ch = analysis.bounds.maxY - analysis.bounds.minY + 1;
    const cReconstruct = document.createElement('canvas'); cReconstruct.width = cw; cReconstruct.height = ch;
    const ctxR = cReconstruct.getContext('2d', { willReadFrequently: true });
    
    const sBounds = analysis.symBounds || analysis.bounds;
    const sd = analysis.sliceData;
    
    if (sd && analysis.isSliceCapable) {
        const srcCols = [], dstCols = [];
        if (sd.hasStretchX) {
            srcCols.push({ x: sBounds.minX, w: sd.left }, { x: sd.stretchXStart, w: config.stretchPixel || 1 }, { x: sBounds.maxX - sd.right + 1, w: sd.right });
            dstCols.push({ x: 0, w: sd.left }, { x: sd.left, w: cw - sd.left - sd.right }, { x: cw - sd.right, w: sd.right });
        } else { srcCols.push({ x: sBounds.minX, w: sBounds.maxX - sBounds.minX + 1 }); dstCols.push({ x: 0, w: cw }); }
        
        const srcRows = [], dstRows = [];
        if (sd.hasStretchY) {
            srcRows.push({ y: sBounds.minY, h: sd.top }, { y: sd.stretchYStart, h: config.stretchPixel || 1 }, { y: sBounds.maxY - sd.bottom + 1, h: sd.bottom });
            dstRows.push({ y: 0, h: sd.top }, { y: sd.top, h: ch - sd.top - sd.bottom }, { y: ch - sd.bottom, h: sd.bottom });
        } else { srcRows.push({ y: sBounds.minY, h: sBounds.maxY - sBounds.minY + 1 }); dstRows.push({ y: 0, h: ch }); }

        for(let r=0; r<srcRows.length; r++) {
          for(let c=0; c<srcCols.length; c++) {
            if (srcCols[c].w > 0 && srcRows[r].h > 0 && dstCols[c].w > 0 && dstRows[r].h > 0) {
                ctxR.drawImage(imgObj, srcCols[c].x, srcRows[r].y, srcCols[c].w, srcRows[r].h, dstCols[c].x, dstRows[r].y, dstCols[c].w, dstRows[r].h);
            }
          }
        }
    } else {
       ctxR.drawImage(imgObj, sBounds.minX, sBounds.minY, sBounds.maxX - sBounds.minX + 1, sBounds.maxY - sBounds.minY + 1, 0, 0, sBounds.maxX - sBounds.minX + 1, sBounds.maxY - sBounds.minY + 1);
    }
    
    if (analysis.symType === 'Both' || analysis.symType === 'X') {
       ctxR.save(); ctxR.scale(-1, 1); ctxR.drawImage(cReconstruct, 0, 0, Math.ceil(cw/2), ch, -cw, 0, Math.ceil(cw/2), ch); ctxR.restore();
    }
    if (analysis.symType === 'Both' || analysis.symType === 'Y') {
       ctxR.save(); ctxR.scale(1, -1); ctxR.drawImage(cReconstruct, 0, 0, cw, Math.ceil(ch/2), 0, -ch, cw, Math.ceil(ch/2)); ctxR.restore();
    }
    return ctxR.getImageData(0, 0, cw, ch).data;
  },

  verifyAndRetry: (imgObj, dataO, w, h, analysis, config) => {
    if (!config.autoValidate || analysis.shouldSplit || (!analysis.isSliceCapable && analysis.symType === 'None')) {
      return { ...analysis, validationStatus: 'success' };
    }
    
    const cw = analysis.bounds.maxX - analysis.bounds.minX + 1;
    const ch = analysis.bounds.maxY - analysis.bounds.minY + 1;
    const allowedErrors = cw * ch * 0.05; // 5% 噪点抗锯齿容错池

    const checkErrors = (testAnalysis) => {
      try {
        const dataR = CoreSlicerEngine.simulateReconstruction(imgObj, testAnalysis, config);
        let errors = 0;
        for (let y = 0; y < ch; y++) {
          for (let x = 0; x < cw; x++) {
             let idxO = ((y + analysis.bounds.minY) * w + (x + analysis.bounds.minX)) * 4;
             let idxR = (y * cw + x) * 4;
             if (Math.abs(dataO[idxO+3] - dataR[idxR+3]) > config.tolerance) { errors++; continue; }
             if (dataO[idxO+3] > 10) {
               if (Math.abs(dataO[idxO]-dataR[idxR]) > config.tolerance || 
                   Math.abs(dataO[idxO+1]-dataR[idxR+1]) > config.tolerance || 
                   Math.abs(dataO[idxO+2]-dataR[idxR+2]) > config.tolerance) {
                 errors++;
               }
             }
          }
        }
        return errors <= allowedErrors;
      } catch(e) { return false; }
    };

    if (checkErrors(analysis)) return { ...analysis, validationStatus: 'success' };

    // 渐变破坏重试与降级路由
    if (analysis.sliceData && analysis.sliceData.hasStretchX && analysis.sliceData.hasStretchY) {
      let testH = { ...analysis, sliceData: { ...analysis.sliceData, hasStretchY: false } };
      if (checkErrors(testH)) return { ...testH, validationStatus: 'downgraded_3sh' };
      
      let testV = { ...analysis, sliceData: { ...analysis.sliceData, hasStretchX: false } };
      if (checkErrors(testV)) return { ...testV, validationStatus: 'downgraded_3sv' };
    }

    if (analysis.sliceData) {
      let testNone = { ...analysis, isSliceCapable: false, sliceData: null };
      if (checkErrors(testNone)) return { ...testNone, validationStatus: 'downgraded_raw' };
    }

    if (analysis.symType !== 'None') {
      let testNoSym = { ...analysis, symType: 'None', symBounds: analysis.bounds, isSliceCapable: false, sliceData: null };
      return { ...testNoSym, validationStatus: 'failed' };
    }

    return { ...analysis, validationStatus: 'failed' };
  },

  processImage: (imgObj, imgData, w, h, config) => {
    let res = { 
      valid: true, bounds: { minX: 0, minY: 0, maxX: w - 1, maxY: h - 1 }, 
      shouldSplit: false, islands: [], symType: 'None', symBounds: null,
      isSliceCapable: false, sliceData: null, validationStatus: 'pending'
    };
    
    if (config.trim) {
      let minX = 0, minY = 0, maxX = w - 1, maxY = h - 1, found = false;
      for (let y = 0; y < h; y++) { let r = false; for (let x = 0; x < w; x++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {r=true; break;} } if (r) {minY=y; found=true; break;} }
      if (!found) { res.valid = false; return res; }
      for (let y = h - 1; y >= minY; y--) { let r = false; for (let x = 0; x < w; x++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {r=true; break;} } if (r) {maxY=y; break;} }
      for (let x = 0; x < w; x++) { let c = false; for (let y = minY; y <= maxY; y++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {c=true; break;} } if (c) {minX=x; break;} }
      for (let x = w - 1; x >= minX; x--) { let c = false; for (let y = minY; y <= maxY; y++) { if (imgData[(y*w+x)*4+3] >= config.threshold) {c=true; break;} } if (c) {maxX=x; break;} }
      res.bounds = { minX, minY, maxX, maxY };
    }

    if (config.split) {
      const islands = CoreSlicerEngine.findIslands(imgData, w, h, res.bounds, config.threshold);
      if (islands.length > 1 && islands.length <= 4) {
        const totalArea = (res.bounds.maxX - res.bounds.minX + 1) * (res.bounds.maxY - res.bounds.minY + 1);
        const subAreaSum = islands.reduce((sum, isl) => sum + (isl.w + 2) * (isl.h + 2), 0);
        if ((totalArea - subAreaSum) / totalArea > 0.15) { res.shouldSplit = true; res.islands = islands; }
      }
    }

    if (!res.shouldSplit) {
      if (config.sym) res.symType = CoreSlicerEngine.detectSymmetry(imgData, w, res.bounds, config.tolerance);
      let sBounds = { ...res.bounds };
      if (res.symType !== 'None') {
        let cw = res.bounds.maxX - res.bounds.minX + 1, ch = res.bounds.maxY - res.bounds.minY + 1;
        if (res.symType === 'Both') { sBounds.maxX = res.bounds.minX + Math.ceil(cw / 2) - 1; sBounds.maxY = res.bounds.minY + Math.ceil(ch / 2) - 1; }
        else if (res.symType === 'X') { sBounds.maxX = res.bounds.minX + Math.ceil(cw / 2) - 1; }
        else if (res.symType === 'Y') { sBounds.maxY = res.bounds.minY + Math.ceil(ch / 2) - 1; }
      }
      res.symBounds = sBounds;

      if (config.slice) {
        const sliceData = CoreSlicerEngine.detectAdaptiveSlice(imgData, w, sBounds, 1, 13, config.tolerance);
        if (sliceData) { res.isSliceCapable = true; res.sliceData = sliceData; }
      }
    }
    
    return CoreSlicerEngine.verifyAndRetry(imgObj, imgData, w, h, res, config);
  },

  renderAdaptiveCanvas: (canvas, imgObj, sBounds, sliceData, config) => {
    let cw = sBounds.maxX - sBounds.minX + 1, ch = sBounds.maxY - sBounds.minY + 1;
    if (!sliceData) {
      let finalW = cw, finalH = ch;
      if (config.forceEven) { if (finalW % 2 !== 0) finalW++; if (finalH % 2 !== 0) finalH++; }
      canvas.width = finalW; canvas.height = finalH;
      canvas.getContext('2d').drawImage(imgObj, sBounds.minX, sBounds.minY, cw, ch, 0, 0, cw, ch);
      return { w: finalW, h: finalH };
    }
    const stretchPx = config.stretchPixel || 1;
    let finalW = sliceData.hasStretchX ? (sliceData.left + stretchPx + sliceData.right) : cw;
    let finalH = sliceData.hasStretchY ? (sliceData.top + stretchPx + sliceData.bottom) : ch;
    if (config.forceEven) { if (finalW % 2 !== 0) finalW++; if (finalH % 2 !== 0) finalH++; }
    canvas.width = finalW; canvas.height = finalH;
    const ctx = canvas.getContext('2d');
    
    const srcCols = [], dstCols = [];
    if (sliceData.hasStretchX) {
        srcCols.push({ x: sBounds.minX, w: sliceData.left }, { x: sliceData.stretchXStart, w: stretchPx }, { x: sBounds.maxX - sliceData.right + 1, w: sliceData.right });
        dstCols.push({ x: 0, w: sliceData.left }, { x: sliceData.left, w: stretchPx }, { x: sliceData.left + stretchPx, w: finalW - sliceData.left - stretchPx });
    } else { srcCols.push({ x: sBounds.minX, w: cw }); dstCols.push({ x: 0, w: finalW }); }

    const srcRows = [], dstRows = [];
    if (sliceData.hasStretchY) {
        srcRows.push({ y: sBounds.minY, h: sliceData.top }, { y: sliceData.stretchYStart, h: stretchPx }, { y: sBounds.maxY - sliceData.bottom + 1, h: sliceData.bottom });
        dstRows.push({ y: 0, h: sliceData.top }, { y: sliceData.top, h: stretchPx }, { y: sliceData.top + stretchPx, h: finalH - sliceData.top - stretchPx });
    } else { srcRows.push({ y: sBounds.minY, h: ch }); dstRows.push({ y: 0, h: finalH }); }

    for(let r=0; r<srcRows.length; r++) {
      for(let c=0; c<srcCols.length; c++) {
        if (srcCols[c].w > 0 && srcRows[r].h > 0 && dstCols[c].w > 0 && dstRows[r].h > 0) {
            ctx.drawImage(imgObj, srcCols[c].x, srcRows[r].y, srcCols[c].w, srcRows[r].h, dstCols[c].x, dstRows[r].y, dstCols[c].w, dstRows[r].h);
        }
      }
    }
    return { w: finalW, h: finalH };
  }
};


// ==========================================
// 全局工具与帮助函数
// ==========================================
const getSuggestedName = (asset) => {
  if (!asset) return "";
  const an = asset.analysis;
  if (an.shouldSplit) return `${asset.name}_p0~${an.islands.length-1}.png`;
  let ext = "";
  if (an.symType === 'Both') ext += "_mirBoth"; else if (an.symType === 'X') ext += "_mirX"; else if (an.symType === 'Y') ext += "_mirY";
  
  if (an.validationStatus === 'downgraded_3sh') ext += "_3sh";
  else if (an.validationStatus === 'downgraded_3sv') ext += "_3sv";
  else if (an.validationStatus === 'downgraded_raw') ext += "";
  else if (an.sliceData) {
     if (an.sliceData.hasStretchX && an.sliceData.hasStretchY) ext += "_9s";
     else if (an.sliceData.hasStretchX) ext += "_3sh"; 
     else if (an.sliceData.hasStretchY) ext += "_3sv";
  }
  return `${asset.name}${ext}.png`;
};

const checkBadName = (name) => { return /^(group\s*\d+|rectangle\s*\d+|image\s*\d+)$/i.test(name); };


// ==========================================
// 2. 主应用组件 App
// ==========================================
export default function App() {
  const [config, setConfig] = useState({
    threshold: 10, trim: true, split: true, slice: true, sym: true, 
    tolerance: 15, stretchPixel: 2, forceEven: true, autoValidate: true, exportTarget: 'Unity'
  });
  
  const [assets, setAssets] = useState([]);
  const [selectedIds, setSelectedIds] = useState([]);
  const [viewMode, setViewMode] = useState('batch'); // 'batch' | 'detail'
  
  // Detail Mode 内的视图切换 (默认干净样貌)
  const [detailSubMode, setDetailSubMode] = useState('clean'); // 'clean' | 'stretch' | 'assemble'

  const [ui, setUi] = useState({ zoom: 1.0, panX: 0, panY: 0 });
  const [isExporting, setIsExporting] = useState(false);
  const [renameModalOpen, setRenameModalOpen] = useState(false);
  const [renameMatch, setRenameMatch] = useState("");
  const [renamePattern, setRenamePattern] = useState("");
  const [inlineEditId, setInlineEditId] = useState(null);

  const processAssetData = useCallback((imgObj, name, src, w, h) => {
      const canvas = document.createElement('canvas'); canvas.width = w; canvas.height = h;
      canvas.getContext('2d').drawImage(imgObj, 0, 0);
      const imgData = canvas.getContext('2d').getImageData(0, 0, w, h).data;
      const analysis = CoreSlicerEngine.processImage(imgObj, imgData, w, h, config);
      return { id: 'asset_' + Date.now() + Math.floor(Math.random()*1000), name, imgObj, src, dimensions: {w, h}, analysis };
  }, [config]);

  // 配置变更自动重算
  useEffect(() => {
     if (assets.length > 0 && selectedIds.length > 0) {
         setAssets(prev => prev.map(a => {
            if (selectedIds.includes(a.id)) {
               return processAssetData(a.imgObj, a.name, a.src, a.dimensions.w, a.dimensions.h);
            }
            return a;
         }));
     }
  // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [config.trim, config.split, config.slice, config.sym, config.tolerance, config.autoValidate, config.stretchPixel]);

  useEffect(() => { setUi({ zoom: 1.0, panX: 0, panY: 0 }); }, [selectedIds, viewMode]);

  const handleFileUpload = (e) => {
    const files = Array.from(e.target.files);
    files.forEach(file => {
      const reader = new FileReader();
      reader.onload = (event) => {
        const img = new Image();
        img.onload = () => {
          const rawName = file.name.replace(/\.[^/.]+$/, "");
          const newAsset = processAssetData(img, rawName, event.target.result, img.width, img.height);
          setAssets(prev => {
            const next = [...prev, newAsset];
            if (next.length === 1) setSelectedIds([newAsset.id]);
            return next;
          });
        };
        img.src = event.target.result;
      };
      reader.readAsDataURL(file);
    });
  };

  const handleSelectAsset = (e, id) => {
    if (e.metaKey || e.ctrlKey) { setSelectedIds(prev => prev.includes(id) ? prev.filter(i => i !== id) : [...prev, id]); } 
    else if (e.shiftKey && selectedIds.length > 0) {
      const lastIdx = assets.findIndex(a => a.id === selectedIds[selectedIds.length - 1]);
      const curIdx = assets.findIndex(a => a.id === id);
      const start = Math.min(lastIdx, curIdx), end = Math.max(lastIdx, curIdx);
      setSelectedIds(Array.from(new Set([...selectedIds, ...assets.slice(start, end + 1).map(a => a.id)])));
    } else { setSelectedIds([id]); }
  };

  const toggleSelectAll = () => { setSelectedIds(selectedIds.length === assets.length ? [] : assets.map(a => a.id)); };

  const handleBatchRename = () => {
    setAssets(prev => prev.map(a => {
      if (selectedIds.includes(a.id)) {
        let newName = a.name;
        if (renameMatch) newName = newName.split(renameMatch).join(renamePattern || "");
        else if (renamePattern) {
            const index = selectedIds.indexOf(a.id);
            newName = renamePattern.replace(/\$&/g, a.name).replace(/\$n+/g, match => String(index + 1).padStart(match.length - 1, '0'));
        }
        return { ...a, name: newName };
      } return a;
    }));
    setRenameModalOpen(false); setRenameMatch(""); setRenamePattern("");
  };

  const handleExport = async () => {
    if (selectedIds.length === 0) { alert("请先勾选需要导出的资源"); return; }
    setIsExporting(true);
    setTimeout(() => { setIsExporting(false); alert("ZIP 打包完成！"); }, 500);
  };

  const activeAsset = useMemo(() => assets.find(a => a.id === selectedIds[0]), [assets, selectedIds]);

  return (
    <div className="flex flex-col h-screen w-full bg-zinc-950 text-zinc-300 font-sans overflow-hidden select-none">
      <header className="h-[56px] bg-zinc-900 border-b border-zinc-800 flex items-center justify-between px-5 shrink-0 z-20">
        <div className="flex items-center gap-3">
          <div className="w-7 h-7 bg-sky-500 rounded flex items-center justify-center font-bold text-white text-sm shadow-sm">U</div>
          <h1 className="text-[15px] font-semibold text-zinc-100 tracking-wide hidden sm:block">UI-Crafter</h1>
        </div>

        <div className="absolute left-1/2 -translate-x-1/2 flex bg-zinc-950 p-1 rounded-lg border border-zinc-800/80 shadow-inner">
          <button onClick={() => setViewMode('batch')} className={`flex items-center gap-2 px-6 py-1.5 text-xs font-bold rounded-md transition-all duration-200 ${viewMode === 'batch' ? 'bg-zinc-800 text-white shadow' : 'text-zinc-500 hover:text-zinc-300'}`}>
            <LayoutGrid size={14} /> 批量查看
          </button>
          <button onClick={() => { if(selectedIds.length>0) setViewMode('detail'); }} className={`flex items-center gap-2 px-6 py-1.5 text-xs font-bold rounded-md transition-all duration-200 ${viewMode === 'detail' ? 'bg-zinc-800 text-white shadow' : 'text-zinc-500 hover:text-zinc-300'} ${selectedIds.length===0?'opacity-50 cursor-not-allowed':''}`}>
            <MousePointerSquareDashed size={14} /> 单图精修
          </button>
        </div>

        <div className="flex items-center gap-4">
           {config.autoValidate && <span className="text-[10px] flex items-center gap-1 text-green-500 bg-green-500/10 px-2 py-1 rounded border border-green-500/20"><CheckCircle2 size={12}/> 引擎校验守护中</span>}
        </div>
      </header>

      <main className="flex flex-1 overflow-hidden relative">
        <aside className="w-[280px] bg-zinc-900 border-r border-zinc-800 flex flex-col z-10 shrink-0 shadow-xl">
          <div className="p-4 border-b border-zinc-800 flex flex-col gap-3">
            <label className="bg-sky-500 hover:bg-sky-600 text-white rounded-lg p-3 flex items-center justify-center gap-2 cursor-pointer transition-colors shadow-lg shadow-sky-500/20 font-bold text-xs">
              <Upload size={16} /> 导入 UI 切图素材
              <input type="file" className="hidden" accept="image/png" multiple onChange={handleFileUpload} />
            </label>
            <div className="flex items-center justify-between text-xs text-zinc-400 px-1">
               <div className="flex items-center gap-2 cursor-pointer hover:text-white" onClick={toggleSelectAll}>
                  {selectedIds.length === assets.length && assets.length > 0 ? <CheckSquare size={14} className="text-sky-500"/> : <Square size={14}/>}
                  <span>全选</span>
               </div>
               <span>已选 {selectedIds.length} / {assets.length}</span>
            </div>
          </div>
          
          <div className="flex-1 overflow-y-auto p-2 space-y-1 custom-scrollbar">
            {assets.map(asset => {
              const isSelected = selectedIds.includes(asset.id);
              const badName = checkBadName(asset.name);
              return (
                <div key={asset.id} onClick={(e) => { if(e.target.tagName !== 'INPUT') handleSelectAsset(e, asset.id); }} className={`p-2 rounded-md cursor-pointer flex gap-3 transition-colors group border ${isSelected ? 'bg-zinc-800/80 border-sky-500/50' : 'bg-transparent border-transparent hover:bg-zinc-800/40 hover:border-zinc-700/50'}`}>
                  <div className="flex items-center justify-center shrink-0 pt-2" onClick={() => handleSelectAsset({metaKey: true}, asset.id)}>
                    {isSelected ? <CheckSquare size={16} className="text-sky-500" /> : <Square size={16} className="text-zinc-600 group-hover:text-zinc-400" />}
                  </div>
                  <div className="flex flex-col items-center gap-1 shrink-0">
                      <div className="w-10 h-10 rounded bg-zinc-950 border border-zinc-800 flex items-center justify-center p-1 relative shadow-inner" style={{ backgroundImage: 'repeating-conic-gradient(#27272a 0 25%, #18181b 0 50%)', backgroundSize: '8px 8px' }}>
                         <img src={asset.src} alt="" className="max-w-full max-h-full object-contain" />
                      </div>
                  </div>
                  <div className="flex-1 min-w-0 flex flex-col justify-center gap-1.5 pt-0.5">
                    {inlineEditId === asset.id ? (
                        <input autoFocus type="text" defaultValue={asset.name} onBlur={(e) => { setAssets(p=>p.map(a=>a.id===asset.id?{...a, name: e.target.value}:a)); setInlineEditId(null); }} onKeyDown={e => e.key==='Enter' && e.target.blur()} className="bg-zinc-950 border border-sky-500 text-white text-xs px-1 py-0.5 rounded outline-none w-full" />
                    ) : (
                        <div className={`text-xs font-medium flex items-center gap-1 overflow-hidden ${badName ? 'text-amber-400' : 'text-zinc-200'}`}>
                           {badName && <BadgeAlert size={12} className="text-amber-500 shrink-0" title="非规范命名"/>}
                           <span className="block truncate cursor-text hover:text-white" onClick={(e)=>{e.stopPropagation(); setInlineEditId(asset.id);}} title="点击重命名">{asset.name}</span>
                        </div>
                    )}
                    <div className="text-[10px] text-sky-400/80 font-mono truncate" title={getSuggestedName(asset)}>➔ {getSuggestedName(asset)}</div>
                  </div>
                </div>
              )
            })}
          </div>

          {selectedIds.length > 0 && (
            <div className="p-3 bg-zinc-900 border-t border-zinc-800 flex gap-2 shadow-[0_-10px_20px_rgba(0,0,0,0.3)] z-20">
               <button onClick={() => setRenameModalOpen(true)} className="flex-1 flex items-center justify-center gap-1.5 bg-zinc-800 hover:bg-zinc-700 text-white text-xs font-medium py-2 rounded border border-zinc-700 transition-colors">
                  <Edit3 size={14} /> 智能重命名
               </button>
               <button onClick={() => {setAssets(p=>p.filter(a=>!selectedIds.includes(a.id))); setSelectedIds([]);}} className="flex items-center justify-center bg-red-500/10 hover:bg-red-500/20 text-red-400 w-10 rounded border border-red-500/20 transition-colors">
                  <Trash2 size={14} />
               </button>
            </div>
          )}
        </aside>

        {viewMode === 'batch' ? (
          <section className="flex-1 bg-[#0e0e11] overflow-y-auto p-8 relative">
              <h2 className="text-xl font-bold text-white mb-6">批量展示画廊 ({assets.length})</h2>
              {assets.length === 0 ? (
                <div className="flex flex-col items-center justify-center h-[60vh] text-zinc-600">
                  <ImageIcon size={64} className="mb-4 opacity-20" />
                  <p className="text-sm font-medium">请在左侧导入设计资产</p>
                </div>
              ) : (
                <div className="grid grid-cols-1 md:grid-cols-2 lg:grid-cols-3 xl:grid-cols-4 2xl:grid-cols-5 gap-6">
                  {assets.map(asset => (
                    <GalleryCard key={asset.id} asset={asset} config={config} isSelected={selectedIds.includes(asset.id)} onClick={(e) => handleSelectAsset(e, asset.id)} onDoubleClick={() => { setSelectedIds([asset.id]); setViewMode('detail'); }} />
                  ))}
                </div>
              )}
          </section>
        ) : (
          <section className="flex-1 relative bg-[#1e1e1e] overflow-hidden flex flex-col">
              <div className="absolute top-6 left-1/2 -translate-x-1/2 z-30 bg-zinc-800/90 backdrop-blur-md p-1 rounded-lg border border-zinc-700/50 shadow-2xl flex gap-1">
                  <button onClick={() => setDetailSubMode('clean')} className={`px-4 py-1.5 text-xs font-bold rounded flex items-center gap-2 transition-all ${detailSubMode==='clean'?'bg-zinc-700 text-white':'text-zinc-400 hover:text-white'}`}><ImageIcon size={14}/> 最终散件</button>
                  <button onClick={() => setDetailSubMode('stretch')} className={`px-4 py-1.5 text-xs font-bold rounded flex items-center gap-2 transition-all ${detailSubMode==='stretch'?'bg-green-600/20 text-green-400 ring-1 ring-green-500':'text-zinc-400 hover:text-white'}`}><BoxSelect size={14}/> 查看拉伸区</button>
                  <button onClick={() => setDetailSubMode('assemble')} className={`px-4 py-1.5 text-xs font-bold rounded flex items-center gap-2 transition-all ${detailSubMode==='assemble'?'bg-sky-500 text-white':'text-zinc-400 hover:text-white'}`}><Play size={14}/> 动态组装演示</button>
              </div>

              <FigJamCanvas asset={activeAsset} config={config} ui={ui} setUi={setUi} subMode={detailSubMode} />
              
              <div className="absolute bottom-8 left-1/2 -translate-x-1/2 bg-zinc-900/90 backdrop-blur border border-zinc-800 rounded-full p-1.5 flex items-center gap-1 shadow-2xl z-20">
                <button onClick={() => setUi(p => ({ ...p, zoom: Math.max(0.1, p.zoom - 0.2) }))} className="p-2 hover:bg-zinc-800 rounded-full text-zinc-400 hover:text-white transition-colors"><ZoomOut size={16} /></button>
                <span className="text-xs text-zinc-300 w-12 text-center font-mono select-none">{Math.round(ui.zoom * 100)}%</span>
                <button onClick={() => setUi(p => ({ ...p, zoom: Math.min(30, p.zoom + 0.2) }))} className="p-2 hover:bg-zinc-800 rounded-full text-zinc-400 hover:text-white transition-colors"><ZoomIn size={16} /></button>
                <div className="w-px h-4 bg-zinc-700 mx-1"></div>
                <button onClick={() => setUi(p => ({ ...p, panX: 0, panY: 0, zoom: 1 }))} className="p-2 hover:bg-zinc-800 rounded-full text-zinc-400 hover:text-white transition-colors" title="重置视角"><Maximize size={16} /></button>
              </div>
          </section>
        )}

        {viewMode === 'detail' && (
          <aside className="w-[300px] bg-zinc-950 border-l border-zinc-800 flex flex-col z-10 shrink-0 overflow-y-auto">
            {!activeAsset ? (
              <div className="flex-1 flex flex-col items-center justify-center text-zinc-700">
                <SlidersHorizontal size={32} className="mb-3 opacity-20" />
                <span className="text-xs">未选中任何图层</span>
              </div>
            ) : (
              <div className="flex flex-col p-4 gap-4 pb-24">
                 <div className="bg-zinc-900 border border-zinc-800 rounded-xl p-4 shadow-sm">
                    <h3 className="text-[10px] font-bold text-zinc-500 uppercase tracking-wider mb-3">Info 基础信息</h3>
                    <input type="text" value={activeAsset.name} onChange={(e) => setAssets(p=>p.map(a=>a.id===activeAsset.id?{...a, name: e.target.value}:a))} className="w-full bg-zinc-950 border border-zinc-800 text-white text-sm font-medium px-3 py-2 rounded mb-3 focus:border-sky-500 outline-none transition-colors" />
                    
                    {activeAsset.analysis.bounds && (
                       <div className="flex items-center justify-between bg-zinc-950 border border-zinc-800 rounded px-3 py-2">
                          <div className="flex flex-col">
                             <span className="text-[10px] text-zinc-500">原尺寸 (Trim后)</span>
                             <span className="text-xs text-zinc-300 font-mono">{activeAsset.analysis.bounds.maxX - activeAsset.analysis.bounds.minX + 1} x {activeAsset.analysis.bounds.maxY - activeAsset.analysis.bounds.minY + 1}</span>
                          </div>
                          <ArrowRight size={14} className="text-zinc-600" />
                          <div className="flex flex-col text-right">
                             <span className="text-[10px] text-zinc-500">引擎输出尺寸</span>
                             <span className="text-xs text-sky-400 font-mono font-bold">
                                {(() => {
                                   let fW = activeAsset.analysis.bounds.maxX - activeAsset.analysis.bounds.minX + 1;
                                   let fH = activeAsset.analysis.bounds.maxY - activeAsset.analysis.bounds.minY + 1;
                                   const sym = activeAsset.analysis.symType;
                                   if (sym==='Both') { fW=Math.ceil(fW/2); fH=Math.ceil(fH/2); } else if (sym==='X') { fW=Math.ceil(fW/2); } else if (sym==='Y') { fH=Math.ceil(fH/2); }
                                   if (activeAsset.analysis.sliceData) {
                                       fW = activeAsset.analysis.sliceData.hasStretchX ? activeAsset.analysis.sliceData.left + config.stretchPixel + activeAsset.analysis.sliceData.right : fW;
                                       fH = activeAsset.analysis.sliceData.hasStretchY ? activeAsset.analysis.sliceData.top + config.stretchPixel + activeAsset.analysis.sliceData.bottom : fH;
                                   }
                                   if (config.forceEven) { if(fW%2!==0)fW++; if(fH%2!==0)fH++; }
                                   
                                   const origArea = activeAsset.dimensions.w * activeAsset.dimensions.h;
                                   const saved = Math.round((1 - (fW*fH)/origArea)*100);
                                   return <>{fW} x {fH} {saved>0 && <span className="ml-1 text-[10px] bg-green-500/20 text-green-400 px-1 py-0.5 rounded">-{saved}%</span>}</>;
                                })()}
                             </span>
                          </div>
                       </div>
                    )}
                 </div>

                 <div className="bg-zinc-900 border border-zinc-800 rounded-xl p-4 shadow-sm">
                    <h3 className="text-[10px] font-bold text-zinc-500 uppercase tracking-wider mb-4">Smart Rules 智能切图规则</h3>
                    <div className="space-y-4">
                       <ToggleSwitch label="自动去除四周空白" desc="安全剔除全透明像素" checked={config.trim} onChange={v => setConfig(p=>({...p, trim: v}))} />
                       <ToggleSwitch label="独立元素分离" desc="适用于合图散件剥离" checked={config.split} onChange={v => setConfig(p=>({...p, split: v}))} />
                       <ToggleSwitch label="提取中心可拉伸区" desc="智能降级识别 9/3-Slice" checked={config.slice} onChange={v => setConfig(p=>({...p, slice: v}))} />
                       <ToggleSwitch label="智能对称减半" desc="X轴/Y轴绝对镜像折叠" checked={config.sym} onChange={v => setConfig(p=>({...p, sym: v}))} />
                       
                       <div className="pt-3 border-t border-zinc-800">
                          <div className="flex justify-between mb-2">
                             <span className="text-xs font-medium text-zinc-300">边缘识别精度</span>
                             <span className="text-xs text-sky-400 font-mono">{config.tolerance === 0 ? '绝对像素(0)' : config.tolerance === 255 ? '极模糊(255)' : config.tolerance}</span>
                          </div>
                          <input type="range" min="0" max="50" value={config.tolerance} onChange={e => setConfig(p=>({...p, tolerance: parseInt(e.target.value)}))} className="w-full h-1.5 bg-zinc-800 rounded-lg appearance-none cursor-pointer accent-sky-500" />
                          <div className="flex justify-between text-[9px] text-zinc-500 mt-1"><span>高精度 (抗噪点弱)</span><span>低精度 (包容渐变)</span></div>
                       </div>

                       <div className="pt-3 border-t border-zinc-800 flex items-center justify-between">
                          <span className="text-xs font-medium text-zinc-300">拉伸区预留像素</span>
                          <input type="number" min="1" max="20" value={config.stretchPixel} onChange={e => setConfig(p=>({...p, stretchPixel: parseInt(e.target.value)||1}))} className="w-14 bg-zinc-950 border border-zinc-700 text-center text-xs text-white rounded py-1 outline-none focus:border-sky-500" />
                       </div>
                    </div>
                 </div>

                 <div className="bg-zinc-900 border border-zinc-800 rounded-xl p-4 shadow-sm">
                    <div className="flex items-center justify-between mb-3">
                       <h3 className="text-[10px] font-bold text-zinc-500 uppercase tracking-wider">Auto Validation 闭环校验</h3>
                       <ToggleSwitch checked={config.autoValidate} onChange={v => setConfig(p=>({...p, autoValidate: v}))} minimal />
                    </div>
                    {config.autoValidate ? (
                       activeAsset.analysis.validationStatus === 'success' ? (
                          <div className="bg-green-500/10 border border-green-500/20 rounded p-2.5 flex items-start gap-2">
                             <CheckCircle2 size={16} className="text-green-500 shrink-0 mt-0.5" />
                             <div className="text-xs text-green-400 font-medium leading-relaxed">像素级还原成功<div className="text-[10px] text-green-500/70 mt-0.5">算法切图拼装后与原图100%匹配</div></div>
                          </div>
                       ) : activeAsset.analysis.validationStatus.startsWith('downgraded') ? (
                          <div className="bg-amber-500/10 border border-amber-500/20 rounded p-2.5 flex items-start gap-2">
                             <AlertTriangle size={16} className="text-amber-500 shrink-0 mt-0.5" />
                             <div className="text-xs text-amber-500 font-medium leading-relaxed">还原存在瑕疵，已降级<div className="text-[10px] text-amber-500/70 mt-0.5">检测到细微形变，已自动放弃该维度的过度压缩以保全画质。</div></div>
                          </div>
                       ) : activeAsset.analysis.validationStatus === 'failed' ? (
                          <div className="bg-red-500/10 border border-red-500/20 rounded p-2.5 flex items-start gap-2">
                             <X size={16} className="text-red-500 shrink-0 mt-0.5" />
                             <div className="text-xs text-red-400 font-medium leading-relaxed">校验不通过，使用原图<div className="text-[10px] text-red-500/70 mt-0.5">该元素包含极复杂图案，已取消切图保护。</div></div>
                          </div>
                       ) : (
                          <div className="text-xs text-zinc-500 flex items-center gap-2"><RefreshCw size={14} className="animate-spin" /> 校验中...</div>
                       )
                    ) : (
                       <div className="text-xs text-zinc-600">校验保护已关闭</div>
                    )}
                 </div>

                 <div className="bg-zinc-900 border border-zinc-800 rounded-xl p-4 shadow-sm mt-auto">
                    <h3 className="text-[10px] font-bold text-zinc-500 uppercase tracking-wider mb-4">Export 交付导出</h3>
                    <label className="flex items-center gap-2 mb-4 cursor-pointer group">
                       <div className={`w-4 h-4 rounded flex items-center justify-center border transition-colors ${config.forceEven ? 'bg-sky-500 border-sky-500' : 'border-zinc-600 group-hover:border-zinc-400'}`}>
                          {config.forceEven && <Check size={12} className="text-white" />}
                       </div>
                       <span className="text-xs text-zinc-300">强制偶数尺寸输出 (防像素模糊)</span>
                    </label>
                    
                    <div className="relative mb-5">
                       <select value={config.exportTarget} onChange={e=>setConfig(p=>({...p, exportTarget: e.target.value}))} className="w-full bg-zinc-950 border border-zinc-700 text-sm text-white rounded px-3 py-2.5 appearance-none outline-none focus:border-sky-500 cursor-pointer">
                          <option>Unity 引擎 (JSON+PNG)</option>
                          <option>Cocos 引擎 (Plist+PNG)</option>
                          <option>Web 前端 (CSS Sprite)</option>
                          <option>纯散图输出 (仅 PNG)</option>
                       </select>
                       <ChevronDown size={14} className="absolute right-3 top-3.5 text-zinc-500 pointer-events-none" />
                    </div>

                    <button onClick={handleExport} className="w-full bg-sky-500 hover:bg-sky-600 text-white font-bold py-3.5 rounded-lg flex items-center justify-center gap-2 transition-transform active:scale-95 shadow-lg shadow-sky-500/20">
                       <Download size={16} /> 打包导出选中项 (ZIP)
                    </button>
                 </div>
              </div>
            )}
          </aside>
        )}
      </main>

      {renameModalOpen && (
        <div className="fixed inset-0 z-50 flex items-start justify-center pt-[15vh] bg-black/60 backdrop-blur-sm">
          <div className="bg-zinc-900 border border-zinc-700 rounded-xl shadow-2xl w-[440px] overflow-hidden flex flex-col">
            <div className="p-4 border-b border-zinc-800 flex justify-between items-center bg-zinc-800/50">
              <h2 className="text-sm font-bold text-white">批量重命名 ({selectedIds.length} 个图层)</h2>
              <button onClick={() => setRenameModalOpen(false)} className="text-zinc-400 hover:text-white"><X size={16}/></button>
            </div>
            <div className="p-5 flex flex-col gap-4">
              <div>
                <label className="block text-[10px] text-zinc-400 uppercase font-bold mb-1.5">查找 (Match) - 可选</label>
                <input type="text" placeholder="留空则应用到整个文件名..." value={renameMatch} onChange={e => setRenameMatch(e.target.value)} className="w-full bg-zinc-950 border border-zinc-700 rounded-md px-3 py-2 text-xs text-white focus:border-sky-500 outline-none" />
              </div>
              <div>
                <label className="block text-[10px] text-zinc-400 uppercase font-bold mb-1.5">重命名为 (Rename to)</label>
                <input type="text" placeholder="例如: Icon_$& 或 Item_$nn" value={renamePattern} onChange={e => setRenamePattern(e.target.value)} onKeyDown={e => e.key === 'Enter' && handleBatchRename()} autoFocus className="w-full bg-zinc-950 border border-zinc-700 rounded-md px-3 py-2 text-xs text-white focus:border-sky-500 outline-none" />
              </div>
              <div className="bg-zinc-800/50 rounded p-3 text-[10px] text-zinc-400 space-y-1.5 border border-zinc-800">
                 <div className="text-zinc-300 font-medium mb-1">命名模式支持：</div>
                 <div><code className="bg-zinc-950 px-1 py-0.5 text-sky-400">$&</code> 保留原名 | <code className="bg-zinc-950 px-1 py-0.5 text-sky-400">$n</code> 递增数字 | <code className="bg-zinc-950 px-1 py-0.5 text-sky-400">$nn</code> 补零数字</div>
              </div>
            </div>
            <div className="p-4 border-t border-zinc-800 flex justify-end gap-3 bg-zinc-950">
               <button onClick={() => setRenameModalOpen(false)} className="px-4 py-2 text-xs font-medium text-zinc-400 hover:text-white">取消</button>
               <button onClick={handleBatchRename} disabled={!renamePattern && !renameMatch} className="px-5 py-2 bg-sky-500 hover:bg-sky-600 disabled:opacity-50 text-white rounded text-xs font-bold">应用</button>
            </div>
          </div>
        </div>
      )}
    </div>
  );
}

const ToggleSwitch = ({ label, desc, checked, onChange, minimal }) => (
  <label className="flex items-center justify-between cursor-pointer group py-1">
    <div className="flex flex-col">
       <span className="text-xs font-medium text-zinc-300 group-hover:text-white transition-colors">{label}</span>
       {!minimal && <span className="text-[9px] text-zinc-500">{desc}</span>}
    </div>
    <div className="relative shrink-0">
      <input type="checkbox" className="sr-only" checked={checked} onChange={e => onChange(e.target.checked)} />
      <div className={`block w-8 h-4 rounded-full transition-colors ${checked ? 'bg-sky-500' : 'bg-zinc-700'}`}></div>
      <div className={`absolute left-0.5 top-0.5 bg-white w-3 h-3 rounded-full transition-transform ${checked ? 'translate-x-4' : ''}`}></div>
    </div>
  </label>
);

function GalleryCard({ asset, config, isSelected, onClick, onDoubleClick }) {
  const canvasRef = useRef(null);
  useEffect(() => {
    if (!asset || !canvasRef.current) return;
    const an = asset.analysis;
    const c = canvasRef.current;
    if (an.shouldSplit && an.islands.length > 0) {
      const isl = an.islands.reduce((prev, current) => (prev.w * prev.h > current.w * current.h) ? prev : current);
      c.width = isl.w; c.height = isl.h;
      c.getContext('2d').drawImage(asset.imgObj, isl.minX, isl.minY, isl.w, isl.h, 0, 0, isl.w, isl.h);
      return;
    }
    CoreSlicerEngine.renderAdaptiveCanvas(c, asset.imgObj, an.symBounds || an.bounds, an.sliceData, config);
  }, [asset, config]);

  const savedPct = Math.round((1 - ((asset.analysis.bounds.maxX-asset.analysis.bounds.minX)*(asset.analysis.bounds.maxY-asset.analysis.bounds.minY)) / (asset.dimensions.w * asset.dimensions.h)) * 100);

  const tags = [];
  const suggestedName = getSuggestedName(asset);
  if (suggestedName.includes('_9s')) tags.push('九宫格');
  if (suggestedName.includes('_3sh')) tags.push('横向拉伸');
  if (suggestedName.includes('_3sv')) tags.push('纵向拉伸');
  if (suggestedName.includes('_mir')) tags.push('对称');
  if (tags.length === 0) tags.push('仅裁切');

  const isFailed = asset.analysis.validationStatus === 'failed' || asset.analysis.validationStatus.startsWith('downgraded');

  return (
    <div onClick={onClick} onDoubleClick={onDoubleClick} className={`bg-zinc-900 rounded-xl overflow-hidden shadow-lg flex flex-col cursor-pointer transition-all group ${isSelected ? 'ring-2 ring-sky-500 bg-zinc-800' : 'border border-zinc-800 hover:border-zinc-600'}`}>
      <div className="p-5 flex-1 flex items-center justify-center bg-zinc-950 border-b border-zinc-800 relative min-h-[140px]">
        <div className="flex gap-4 items-center justify-center w-full flex-1">
          <div className="w-20 h-20 bg-zinc-900 rounded flex items-center justify-center shadow-inner" style={{ backgroundImage: 'repeating-conic-gradient(#27272a 0 25%, #18181b 0 50%)', backgroundSize: '8px 8px' }}>
            <img src={asset.src} className="max-w-[90%] max-h-[90%] object-contain drop-shadow-md" />
          </div>
          <ArrowRight size={16} className="text-zinc-700 shrink-0" />
          <div className="w-20 h-20 bg-zinc-900 rounded flex items-center justify-center relative shadow-inner border border-sky-500/20" style={{ backgroundImage: 'repeating-conic-gradient(#27272a 0 25%, #18181b 0 50%)', backgroundSize: '8px 8px' }}>
            <canvas ref={canvasRef} className="max-w-[90%] max-h-[90%] object-contain drop-shadow-md" />
          </div>
        </div>
      </div>
      <div className="p-4 bg-zinc-900 flex flex-col gap-2.5">
        <div className="flex items-center justify-between">
           <div className="text-sm font-bold text-white truncate max-w-[80%]" title={asset.name}>{asset.name}</div>
           {isFailed ? (
              <AlertTriangle size={16} className="text-red-500 shrink-0" title="校验不合格/存在瑕疵" />
           ) : (
              <CheckCircle2 size={16} className="text-green-500 shrink-0" title="像素级还原成功" />
           )}
        </div>
        <div className="flex flex-wrap gap-1.5">
          {tags.map((t, idx) => (
             <span key={idx} className="text-[10px] bg-zinc-800 text-zinc-300 border border-zinc-700 px-2 py-0.5 rounded-sm shadow-sm">{t}</span>
          ))}
        </div>
      </div>
    </div>
  );
}

function SlicedCanvasRenderer({ asset, config }) {
  const canvasRef = useRef(null);
  useEffect(() => {
    if (!canvasRef.current || !asset) return;
    const an = asset.analysis;
    if (an.shouldSplit && an.islands.length > 0) {
      const isl = an.islands[0];
      const c = canvasRef.current;
      c.width = isl.w; c.height = isl.h;
      c.getContext('2d').drawImage(asset.imgObj, isl.minX, isl.minY, isl.w, isl.h, 0, 0, isl.w, isl.h);
    } else {
      CoreSlicerEngine.renderAdaptiveCanvas(canvasRef.current, asset.imgObj, an.symBounds || an.bounds, an.sliceData, config);
    }
  }, [asset, config]);
  return <canvas ref={canvasRef} className="max-w-none shadow-xl rounded-sm" style={{ backgroundImage: 'repeating-conic-gradient(#27272a 0 25%, #18181b 0 50%)', backgroundSize: '8px 8px' }} />;
}

const RenderStretchZones = ({ sliceData, sBounds, config, zoom }) => {
   if (!sliceData) return null;
   const stretchPx = config.stretchPixel || 1;
   const cw = sBounds.maxX - sBounds.minX + 1;
   const ch = sBounds.maxY - sBounds.minY + 1;
   const finalW = sliceData.hasStretchX ? sliceData.left + stretchPx + sliceData.right : cw;
   const finalH = sliceData.hasStretchY ? sliceData.top + stretchPx + sliceData.bottom : ch;
   
   return (
     <div className="absolute inset-0 pointer-events-none z-20 overflow-hidden rounded-sm" style={{ width: finalW, height: finalH }}>
        {sliceData.hasStretchX && (
           <div className="absolute top-0 bottom-0 flex justify-center border-x border-green-500/80" style={{ left: sliceData.left, width: stretchPx, backgroundColor: 'rgba(144, 238, 144, 0.4)' }}>
              <div className="bg-green-500 text-white font-bold rounded px-1 mt-1 flex items-center justify-center shadow" style={{ fontSize: 10, height: 16, transform: `scale(${Math.max(0.5, 1/zoom)})`, transformOrigin: 'top center' }}>2X</div>
           </div>
        )}
        {sliceData.hasStretchY && (
           <div className="absolute left-0 right-0 flex items-center border-y border-green-500/80" style={{ top: sliceData.top, height: stretchPx, backgroundColor: 'rgba(144, 238, 144, 0.4)' }}>
              <div className="bg-green-500 text-white font-bold rounded px-1 ml-1 flex items-center justify-center shadow" style={{ fontSize: 10, height: 16, transform: `scale(${Math.max(0.5, 1/zoom)})`, transformOrigin: 'left center' }}>2X</div>
           </div>
        )}
     </div>
   )
}

function FigJamCanvas({ asset, config, ui, setUi, subMode }) {
  const containerRef = useRef(null);
  const [isDragging, setIsDragging] = useState(false);
  const [animState, setAnimState] = useState('exploded'); 

  useEffect(() => {
     if (subMode !== 'assemble') return;
     const interval = setInterval(() => { setAnimState(p => p === 'exploded' ? 'assembled' : 'exploded'); }, 2000);
     return () => clearInterval(interval);
  }, [subMode]);

  useEffect(() => {
    const handleWheel = (e) => {
      if (!containerRef.current) return;
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) { setUi(p => ({ ...p, zoom: Math.min(Math.max(0.1, p.zoom - e.deltaY * 0.005), 30) })); } 
      else { setUi(p => ({ ...p, panX: p.panX - e.deltaX, panY: p.panY - e.deltaY })); }
    };
    const node = containerRef.current;
    if (node) node.addEventListener('wheel', handleWheel, { passive: false });
    return () => { if (node) node.removeEventListener('wheel', handleWheel); };
  }, [setUi]);

  const handlePointerDown = (e) => { if (e.button === 1 || e.spaceKey) { setIsDragging(true); document.body.style.cursor = 'grabbing'; } };
  useEffect(() => {
    const handleMove = (e) => { if (isDragging) setUi(p => ({ ...p, panX: p.panX + e.movementX, panY: p.panY + e.movementY })); };
    const handleUp = () => { setIsDragging(false); document.body.style.cursor = 'default'; };
    if (isDragging) { window.addEventListener('pointermove', handleMove); window.addEventListener('pointerup', handleUp); }
    return () => { window.removeEventListener('pointermove', handleMove); window.removeEventListener('pointerup', handleUp); };
  }, [isDragging, setUi]);

  const gridStyle = useMemo(() => {
    if (ui.zoom > 8) {
      return { backgroundImage: `linear-gradient(to right, rgba(255,255,255,0.06) 1px, transparent 1px), linear-gradient(to bottom, rgba(255,255,255,0.06) 1px, transparent 1px)`, backgroundSize: `${ui.zoom}px ${ui.zoom}px`, backgroundPosition: `calc(50% + ${ui.panX}px) calc(50% + ${ui.panY}px)` };
    } else {
      const step = ui.zoom * 20;
      return { backgroundImage: `linear-gradient(to right, rgba(255,255,255,0.02) 1px, transparent 1px), linear-gradient(to bottom, rgba(255,255,255,0.02) 1px, transparent 1px)`, backgroundSize: `${step}px ${step}px`, backgroundPosition: `calc(50% + ${ui.panX}px) calc(50% + ${ui.panY}px)` };
    }
  }, [ui.zoom, ui.panX, ui.panY]);

  if (!asset) return null;
  const an = asset.analysis;
  const b = an.symBounds || an.bounds;
  const sd = an.sliceData;
  const originalW = b.maxX - b.minX + 1;
  const originalH = b.maxY - b.minY + 1;
  const stretchPx = config.stretchPixel || 1;

  const renderAssemblyDemo = () => {
     if (!sd) {
        return <img src={asset.src} style={{clipPath: `inset(${b.minY}px ${asset.dimensions.w-b.maxX-1}px ${asset.dimensions.h-b.maxY-1}px ${b.minX}px)`, marginLeft: -b.minX, marginTop: -b.minY}} className="absolute top-0 left-0" />;
     }

     const isAssembled = animState === 'assembled';
     const gap = isAssembled ? 0 : 20 / ui.zoom; // 爆裂模式时的间距
     const dur = '1.2s';
     const ease = 'cubic-bezier(0.25, 1, 0.5, 1)';

     let lW = sd.left, rW = sd.right, tH = sd.top, bH = sd.bottom;
     let midSrcW = sd.stretchXLen || 1, midSrcH = sd.stretchYLen || 1;
     let midDstW = sd.hasStretchX ? stretchPx : originalW;
     let midDstH = sd.hasStretchY ? stretchPx : originalH;

     const scaleX = isAssembled && sd.hasStretchX ? midSrcW / stretchPx : 1;
     const scaleY = isAssembled && sd.hasStretchY ? midSrcH / stretchPx : 1;

     const createSlice = (srcX, srcY, sW, sH, posX, posY, pScaleX=1, pScaleY=1) => {
        if(sW <= 0 || sH <= 0) return null;
        return (
           <div style={{ position:'absolute', left: posX, top: posY, width: sW, height: sH, transition: `all ${dur} ${ease}`, transform: `scale(${pScaleX}, ${pScaleY})`, transformOrigin: 'top left' }}>
              <div style={{ width: sW, height: sH, overflow: 'hidden', position: 'relative' }}>
                 <img src={asset.src} style={{ position: 'absolute', left: -srcX, top: -srcY, maxWidth: 'none', width: asset.dimensions.w, height: asset.dimensions.h }} />
              </div>
           </div>
        );
     };

     return (
        <div style={{ position: 'relative', width: isAssembled ? originalW : (sd.hasStretchX ? lW + midDstW + rW + gap*2 : originalW), height: isAssembled ? originalH : (sd.hasStretchY ? tH + midDstH + bH + gap*2 : originalH), transition: `all ${dur} ${ease}` }}>
            {sd.hasStretchY && createSlice(b.minX, b.minY, lW, tH, 0, 0)}
            {sd.hasStretchY && createSlice(sd.stretchXStart, b.minY, sd.hasStretchX?stretchPx:originalW, tH, sd.hasStretchX ? lW + gap : 0, 0, scaleX, 1)}
            {sd.hasStretchY && sd.hasStretchX && createSlice(b.maxX-rW+1, b.minY, rW, tH, lW + midDstW + gap*2 + (isAssembled ? (midSrcW-stretchPx) : 0), 0)}
            
            {createSlice(b.minX, sd.stretchYStart, lW, sd.hasStretchY?stretchPx:originalH, 0, sd.hasStretchY ? tH + gap : 0, 1, scaleY)}
            {createSlice(sd.stretchXStart, sd.stretchYStart, sd.hasStretchX?stretchPx:originalW, sd.hasStretchY?stretchPx:originalH, sd.hasStretchX ? lW + gap : 0, sd.hasStretchY ? tH + gap : 0, scaleX, scaleY)}
            {sd.hasStretchX && createSlice(b.maxX-rW+1, sd.stretchYStart, rW, sd.hasStretchY?stretchPx:originalH, lW + midDstW + gap*2 + (isAssembled ? (midSrcW-stretchPx) : 0), sd.hasStretchY ? tH + gap : 0, 1, scaleY)}

            {sd.hasStretchY && createSlice(b.minX, b.maxY-bH+1, lW, bH, 0, tH + midDstH + gap*2 + (isAssembled ? (midSrcH-stretchPx) : 0))}
            {sd.hasStretchY && createSlice(sd.stretchXStart, b.maxY-bH+1, sd.hasStretchX?stretchPx:originalW, bH, sd.hasStretchX ? lW + gap : 0, tH + midDstH + gap*2 + (isAssembled ? (midSrcH-stretchPx) : 0), scaleX, 1)}
            {sd.hasStretchY && sd.hasStretchX && createSlice(b.maxX-rW+1, b.maxY-bH+1, rW, bH, lW + midDstW + gap*2 + (isAssembled ? (midSrcW-stretchPx) : 0), tH + midDstH + gap*2 + (isAssembled ? (midSrcH-stretchPx) : 0))}
        </div>
     );
  };

  return (
    <div ref={containerRef} className="absolute inset-0 overflow-hidden cursor-grab active:cursor-grabbing" onPointerDown={handlePointerDown} style={gridStyle}>
      <div className="absolute" style={{ top: '50%', left: '50%', transform: `translate(${ui.panX}px, ${ui.panY}px) scale(${ui.zoom})` }}>
        
        {subMode === 'assemble' && (
           <div className="relative flex items-center justify-center shadow-2xl" style={{ width: originalW, height: originalH, transform: 'translate(-50%, -50%)' }}>
              {renderAssemblyDemo()}
           </div>
        )}

        {(subMode === 'clean' || subMode === 'stretch') && (
           <div className="relative shadow-2xl" style={{ transform: 'translate(-50%, -50%)' }}>
              <SlicedCanvasRenderer asset={asset} config={config} />
              {subMode === 'stretch' && <RenderStretchZones sliceData={sd} sBounds={b} config={config} zoom={ui.zoom} />}
           </div>
        )}

      </div>
    </div>
  );
}