// Run a real terminal session headlessly and dump a full-session preview:
//   node term_shot.js project.sb3 out.json '["1+1","integrate(x^x)"]'
// Each math line is re-rendered on its own so its drawing records can be
// merged with the absolute y position it has in the scrolled terminal.
const fs=require('fs'); const VM=require('scratch-vm');
console.log=()=>{}; console.warn=()=>{};
const vm=new VM();
(async()=>{
  await vm.loadProject(fs.readFileSync(process.argv[2]));
  const rt=vm.runtime; vm.start(); clearInterval(rt._steppingInterval); rt._steppingInterval=null;
  rt._primitives.pen_stamp=()=>{}; rt._primitives.pen_clear=()=>{};
  const stage=rt.getTargetForStage(); const printer=rt.targets.find(t=>t.getName()==='printer');
  const main=rt.targets.find(t=>t.getName()==='main')||stage;
  const fv=(t,n)=>Object.values(t.variables).find(x=>x.name===n);
  const sv=n=>fv(stage,n);
  const step=n=>{for(let i=0;i<n;i++) rt._step();};
  vm.greenFlag(); step(200);
  for (const inp of JSON.parse(process.argv[4])) {
    if (inp.startsWith('TEX:')) {
      // raw TeX (for checking the renderer directly); TEX:@file reads it from
      // a file, which keeps long generated formulas out of the shell argv.
      let tex = inp.slice(4);
      if (tex.startsWith('@')) tex = fs.readFileSync(tex.slice(1),'utf8').replace(/\s+/g,' ').trim();
      fv(stage,'term_pending_latex').value = tex;
      fv(stage,'term_pending_style').value = 2;
      rt.startHats('event_whenbroadcastreceived',{BROADCAST_OPTION:'term_add_math'});
      step(10);
    } else {
      (fv(main,'ui_input')||fv(stage,'ui_input')).value=inp;
      const doneVar = fv(stage,'ui_done') || fv(main,'ui_done');
      if (doneVar) doneVar.value = 0;
      rt.startHats('event_whenbroadcastreceived',{BROADCAST_OPTION:'compute'});
      step(2);
      for (let k=0; k<300000; k++) {
        if (doneVar && Number(doneVar.value)===1) break;
        rt._step();
      }
      step(10);
    }
  }
  const lines=sv('term_lines').value.slice(), styles=sv('term_styles').value.slice(),
        kinds=sv('term_kind').value.slice(), heights=sv('term_heights').value.slice(),
        math=sv('term_math').value.slice(), scroll=sv('term_scroll').value,
        widths=sv('term_width').value.slice(), auxes=sv('term_scrollx').value.slice();
  // absolute top y of every line at the final scroll offset
  const tops=[]; let y=165+scroll;
  for (let i=0;i<heights.length;i++){ tops.push(y); y-=heights[i]; }
  const cmds=['RESTEX'];
  const dg=fv(printer,'restex_debug');
  for (let i=0;i<heights.length;i++) {
    if (kinds[i]!==1) continue;
    const keep={lines:lines,styles:styles,kinds:kinds,heights:heights,math:math,scroll:scroll,
                lines2:sv('term_lines'),styles2:sv('term_styles'),kinds2:sv('term_kind'),
                heights2:sv('term_heights'),math2:sv('term_math'),width:sv('term_width'),
                aux:sv('term_scrollx'),sc:sv('term_scroll')};
    keep.lines2.value=[keep.lines[i]]; keep.styles2.value=[keep.styles[i]];
    keep.kinds2.value=[1]; keep.heights2.value=[keep.heights[i]]; keep.math2.value=[keep.math[i]];
    keep.sc.value=0;
    if (keep.width) keep.width.value=[(sv('term_width').value[i]||0)];
    if (keep.aux) keep.aux.value=[(sv('term_scrollx').value[i]||0)];
    dg.value=[]; step(1);
    rt.startHats('event_whenbroadcastreceived',{BROADCAST_OPTION:'term_render'}); step(6);
    const rec=dg.value.slice(); const dy=tops[i]-165;
    let j=0;
    while (j<rec.length) {
      const k=rec[j];
      if (k==='T') { if (rec[j+1]!=='RESTEX') cmds.push('T',rec[j+1],rec[j+2],rec[j+3]+dy,rec[j+4],rec[j+5]); j+=6; }
      else if (k==='L') { cmds.push('L',rec[j+1],rec[j+2]+dy,rec[j+3],rec[j+4]+dy,rec[j+5]); j+=6; }
      else if (k==='G') { cmds.push('G',rec[j+1],rec[j+2],rec[j+3]+dy,rec[j+4],rec[j+5],rec[j+6],rec[j+7]); j+=8; }
      else if (k==='F') { cmds.push('F',rec[j+1],rec[j+2]+dy,rec[j+3],rec[j+4],rec[j+5],rec[j+6],rec[j+7]); j+=8; }
      else if (k==='RESTEX') { j+=1; }
      else j+=1;
    }
    // restore the session lists for the next line
    keep.lines2.value=lines; keep.styles2.value=styles; keep.kinds2.value=kinds;
    keep.heights2.value=heights; keep.math2.value=math; keep.sc.value=scroll;
    if (keep.width) keep.width.value=widths; if (keep.aux) keep.aux.value=auxes;
  }
  fs.writeFileSync(process.argv[3], JSON.stringify({lines,styles,kinds,heights,math,scroll,cmds,
    width: widths, scrollx: auxes}));
  process.exit(0);
})().catch(e=>{process.stderr.write(String(e&&e.stack||e)+'\n');process.exit(1);});
