/* Offline validation of the viewer, using Node.js >= 20 only.
   --full recomputes 6836 small and supplementary histograms and both sides of all 770 chunk boundaries.
   Full coordinate checking is separate, via python tools/atlas.py. */
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const html=fs.readFileSync(path.join(__dirname,'..','图册.html'),'utf8');
const dom=()=>({setAttribute(k,v){this[k]=v},querySelectorAll(){
 if(this.snapshot!==this.innerHTML){
  this.snapshot=this.innerHTML;
  this.buttons=Array.from(this.innerHTML.matchAll(/data-k="(\d+)"/g),m=>({...dom(),dataset:{k:m[1]}}))
 }
 return this.buttons
}});
const elements=Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),m=>[m[1],dom()]));
const js=html.split('<script>')[1].split('</script>')[0];
const ctx={console,document:{getElementById:s=>elements[s]},Blob,Response,DecompressionStream,atob,full:process.argv.includes('--full')};
const test=`
(async()=>{
const check=(ok,msg)=>{if(!ok)throw Error(msg)};
function valid(meta,item) {
 const m=model(item);
 check(m.src.size===meta.k&&m.snk.size===meta.k&&m.S.length===meta.h,'SCC or size');
 const o=spectra(m),r=layers(m);
 check(o.keys().next().value===meta.k,'minimum');
 if(item[4].length)check(o.size===item[4].filter(Boolean).length,'histogram size');
 check(r.enclosed.filter(Boolean).length===(meta.layers||0),'inner cells');
 let sum=0n;
 for(const [d,u] of o){
  if(item[4].length)check(BigInt(item[4][d-meta.k])===u.count,'count');
  sum+=u.count;
  const p=witness(m,u.one),t=propagate(m,p,d);
  check(p.length===d&&t.chosen.length===m.n,'pin certificate');
  const set=new Set(t.chosen);
  check(!m.edges.some(([v,w])=>set.has(v)&&set.has(w)),'not independent');
  check(t.chosen.every(v=>m.vertices[v][2]===!!(u.one&(1n<<BigInt(m.owner[v])))),'different assignment');
 }
 return Number(sum)
}
function state(){check(el('status').textContent==='',el('status').textContent)}
state();check(id===156&&g===6,'initial');
const basic=el('graph').innerHTML;
for(let j=1;j<=6;j++){
 el('angle').onchange({target:{value:j%6}});
 check((el('graph').innerHTML===basic)===(j===6),'rotation')
}
el('mirror').onclick();check(el('graph').innerHTML!==basic,'reflection');
el('mirror').onclick();check(el('graph').innerHTML===basic,'restore');
el('s2').onclick();el('step').oninput({target:{valueAsNumber:2}});
check(step===2&&!el('steps').hidden,'slider');
await el('prev').onclick();await el('next').onclick();check(id===156,'navigation');
let small=0,large=0;
for(let i=0;i<groups.length;i++){
 const meta=groups[i];
 await el('group').onchange({target:{value:i}});state();
 check(g===i&&id===meta.anchor,'select');
 for(let z=0;z<4;z++){
  el('s'+z).onclick();
  check(mode===z&&el('graph').innerHTML.includes('polygon'),'view mode')
 }
 const last=el('hist').querySelectorAll('button').at(-1);
 last.onclick();check(selected===+last.dataset.k&&mode===2&&pins.length===step,'histogram');
 el('allOn').onclick();check(step===meta.k&&selected<0,'restart');
 if(i===8){el('s0').onclick();check(el('legend').innerHTML.includes('可删格'),'deletion mark')}
 if(!meta.files){
  const list=full?meta.items:[meta.items[0],meta.items.at(-1)];
  for(const item of list){valid(meta,item);small++}
  continue
 }
 valid(meta,meta.representative);
 for(const f of meta.files){
  const test=new Set([f.base,f.min,f.max,f.base+f.size-1]);
  if(full)for(let row=meta.chunk;row<f.size;row+=meta.chunk){
   test.add(f.base+row);test.add(f.base+row-1)
  }
  for(const j of [...test].sort((a,b)=>a-b)){
   const item=await recover(meta,j),sum=valid(meta,item);
   if(j===f.min)check(sum===f.limits[0],f.name+' minimum '+sum);
   if(j===f.max)check(sum===f.limits[1],f.name+' maximum '+sum);
   large++
  }
 }
 if(meta.star!=null){
  await el('jump').onchange({target:{value:String(meta.star)}});state();
  check(L.triples>0&&mode===3,'triple')
 }
 if(meta.negative!=null){
  await el('jump').onchange({target:{value:String(meta.negative)}});state();
  check(L.neg>0&&mode===3,'negative')
 }
 await el('num').onchange({target:{valueAsNumber:meta.count}});state();
 check(id===meta.count-1&&el('next').disabled,'last');
 await el('main').onclick();state();check(id===meta.anchor,'paper chain');
 console.log('k',meta.k,'verified');
}
console.log('Viewer PASS. Small and supplementary checks',small,'large checks',large,'chunks',bank.length);
})()
`;
vm.runInNewContext(js+'\n'+test,ctx).catch(e=>{console.error(e.stack.slice(-1200));process.exitCode=1});
