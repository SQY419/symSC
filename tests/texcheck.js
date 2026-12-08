const fs=require('fs');const VM=require('scratch-vm');
console.log=()=>{};console.warn=()=>{};console.error=()=>{};
const out=s=>process.stdout.write(s+'\n');
const vm=new VM();
(async()=>{
  await vm.loadProject(fs.readFileSync(process.argv[2]));
  const rt=vm.runtime;vm.start();clearInterval(rt._steppingInterval);rt._steppingInterval=null;
  rt._primitives.pen_stamp=()=>{};rt._primitives.pen_clear=()=>{};
  const get=n=>{for(const t of rt.targets){const v=Object.values(t.variables).find(x=>x.name===n);if(v)return v;}return null;};
  const set=(n,v)=>{let x=get(n);if(!x){x=rt.getTargetForStage().lookupOrCreateVariable(n,'');}x.value=v;};
  const start=n=>rt.startHats('event_whenbroadcastreceived',{BROADCAST_OPTION:n});
  vm.greenFlag(); for(let i=0;i<300;i++)rt._step();
  for (const e of process.argv.slice(3)) {
    set('ui_input',e);set('ui_done',0);start('compute');rt._step();rt._step();
    for(let i=0;i<300000;i++){const d=get('ui_done');if(d&&Number(d.value)===1)break;rt._step();}
    out(e+'\n  result: '+get('ui_result').value+'\n  tex   : '+get('ui_result_tex').value);
  }
  process.exit(0);
})().catch(e=>{out('ERR '+e);process.exit(1);});
