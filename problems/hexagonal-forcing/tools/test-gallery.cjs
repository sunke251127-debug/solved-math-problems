/* Optional real-browser smoke test. Defaults to Playwright's own Chromium.
   PLAYWRIGHT_MODULE and CHROMIUM_BIN can point to an existing installation.
   Runs only against the bundled local file in an isolated offline context. */
const {chromium}=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const {pathToFileURL}=require('node:url'),path=require('node:path'),fs=require('node:fs'),assert=require('node:assert/strict');
const root=path.join(__dirname,'..'),temp=path.join(root,'tmp','browser');
fs.mkdirSync(temp,{recursive:true});
(async()=>{
 const b=await chromium.launch({executablePath:process.env.CHROMIUM_BIN||undefined,headless:true});
 try{
 console.log('Browser',b.version());
 const p=await b.newPage({viewport:{width:1200,height:920},locale:'zh-CN',colorScheme:'light',offline:true});
 const errors=[];
 p.on('pageerror',e=>errors.push(e.message.slice(0,300)));
 p.on('console',msg=>{if(msg.type()==='error')errors.push(msg.text().slice(0,300))});
 p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url().slice(0,100))});
 await p.goto(pathToFileURL(path.join(root,'图册.html')).href);
 p.setDefaultTimeout(7000);
 const read=id=>p.locator('#'+id).innerText();
 async function shot(name){
  await p.evaluate(()=>window.scrollTo(0,0));
  assert.equal(await read('status'),'');
  const [w,a]=await p.evaluate(()=>[innerWidth,document.documentElement.scrollWidth]);
  assert(a<=w,'horizontal overflow '+w+' '+a);
  console.log(name,await read('title'),await read('total'),'width',w);
  await p.screenshot({path:path.join(temp,name+'.png'),fullPage:true});
 }
 await shot('paper');
 assert.match(await read('total'),/26,880/);
 assert.equal(await p.locator('#graph polygon').count(),57);
 await p.selectOption('#group','10');
 const opts=await p.locator('#jump option').allTextContents();
 for(const [name,what] of [['star','三方'],['negative','负权重']]){
  const t=opts.find(x=>x.startsWith(what));
  assert(t,'Missing entry '+what);
  const j=Number(t.replaceAll(',','').match(/\d+/)[0]);
  await p.selectOption('#jump',{label:t});
  await p.waitForFunction(n=>+document.getElementById('num').value===n,j);
  assert.equal(await p.getAttribute('#s3','aria-pressed'),'true');
  await shot(name);
 }
 await p.selectOption('#group','12');
 await p.fill('#num','792236');await p.press('#num','Enter');
 await p.waitForFunction(()=>document.getElementById('next').disabled);
 await p.locator('#hist button').last().click();
 const check=async()=>assert.equal(...(await read('forced')).match(/\d+/g));
 await check();await shot('last');
 await p.press('#step','Home');assert.match(await read('forced'),/^已确定入选 0 /);
 await p.press('#step','End');await check();
 await p.emulateMedia({colorScheme:'dark'});
 await p.setViewportSize({width:375,height:812});
 await shot('phone');
 await p.selectOption('#zoom','4');
 const before=await p.getAttribute('#graph','viewBox');
 const rect=await p.locator('#graph').boundingBox();
 const x=rect.x+rect.width*.5,y=rect.y+rect.height*.5;
 await p.mouse.move(x,y);await p.mouse.down();await p.mouse.move(x+62,y+40,{steps:4});await p.mouse.up();
 assert.notEqual(await p.getAttribute('#graph','viewBox'),before);
 await shot('zoom');
 await p.click('#allOn');await p.click('#main');await p.click('#s1');
 await p.setViewportSize({width:320,height:705});
 assert.equal(await p.inputValue('#zoom'),'1');await shot('compact');
 await p.selectOption('#group','16');await p.click('#s3');
 await p.setViewportSize({width:736,height:770});
 await shot('outer');
 await p.selectOption('#group','8');await p.click('#s0');
 assert.match(await read('legend'),/可删格/);
 await p.click('#next');await p.click('#next');assert.doesNotMatch(await read('legend'),/可删格/);
 await p.locator('summary').click();await shot('delete');
 assert.deepEqual(errors,[]);
 console.log('Browser PASS. Offline. No page or console errors.');
 }finally{await b.close()}
})().catch(e=>{console.error(e.stack.slice(-1500));process.exitCode=1});
