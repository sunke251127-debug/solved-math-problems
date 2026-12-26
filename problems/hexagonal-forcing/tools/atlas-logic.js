// Independent generating-function algorithm on the SCC graph.
// Each coefficient stores an exact count and one complete assignment.
function spectra(m) {
 const n=m.blocks.length;
 const adj=Array.from({length:n},()=>new Set()), arcs=Array.from({length:n},()=>new Set());
 for(const [v,w] of m.edges){
  const a=m.owner[v],b=m.owner[w]; if(a===b)continue;
  arcs[a].add(b);adj[a].add(b);adj[b].add(a)
 }
 // Tarjan's edge stack produces a tree of blocks and articulation vertices.
 const disc=Array(n).fill(-1),lo=Array(n),stack=[],bags=[],at=adj.map(()=>[]);
 let timer=0;
 function split(v,par){
  disc[v]=lo[v]=timer++;
  for(const w of adj[v]){
   if(w===par)continue;
   if(disc[w]<0){
    stack.push([v,w]);split(w,v);lo[v]=Math.min(lo[v],lo[w]);
    if(lo[w]>=disc[v]){
     const ids=new Set(),pairs=[];
     for(;;){
      const [x,y]=stack.pop();ids.add(x);ids.add(y);
      pairs.push(arcs[x].has(y)?[x,y]:[y,x]);
      if(v===x&&w===y)break
     }
     for(const i of ids)at[i].push(bags.length);
     bags.push({ids:[...ids],pairs})
    }
   }else if(disc[w]<disc[v]){stack.push([v,w]);lo[v]=Math.min(lo[v],disc[w])}
  }
 }
 split(0,-1);
 if(timer!==n||stack.length)throw Error('偏序底图不连通');
 const bit=adj.map((_,i)=>1n<<BigInt(i));
 function put(poly,d,times,bits){
  if(poly.has(d))poly.get(d).count+=times;
  else poly.set(d,{count:times,one:bits})
 }
 function accum(out,a,exp=0){
  for(const [d,t] of a)put(out,d+exp,t.count,t.one)
 }
 function product(out,a,b){
  for(const [x,u] of a)for(const [y,v] of b)put(out,x+y,u.count*v.count,u.one|v.one)
 }
 function msg(){return [new Map(),new Map(),new Map(),new Map()]}
 // State 2*b+f means the value is b and the vertex is still free to flip if f=1.
 function vertex(v,parent){
  let t=msg();
  put(t[1],0,1n,0n);put(t[3],0,1n,bit[v]);
  for(const b of at[v]){
   if(b===parent)continue;
   const r=block(b,v),s=msg();
   for(const a of [0,2])for(const i of [0,1])for(const j of [0,1])
    product(s[a+(i&j)],t[a+i],r[a+j]);
   t=s
  }
  return t
 }
 function block(b,root){
  const {ids,pairs}=bags[b],cut=ids.filter(v=>v!==root&&at[v].length>1);
  const inside=ids.filter(v=>v!==root&&at[v].length===1);
  const from=adj.map(()=>[]),to=adj.map(()=>[]);
  for(const [x,y] of pairs){from[y].push(x);to[x].push(y)}
  const children=cut.map(v=>{
   const u=vertex(v,b),p=msg();
   for(const a of [0,2])for(const i of [0,1])for(const j of [0,1])
    accum(p[a+i],u[a+j],i&j);
   return p
  });
  const deg=from.map(x=>x.length),ord=ids.filter(v=>deg[v]===0);
  for(const x of ord)for(const y of to[x])if(!--deg[y])ord.push(y);
  if(ord.length!==ids.length)throw Error('收缩图有圈');
  const val=Array(n), rows=new Map();
  function free(x){
   if(val[x]){for(const a of from[x])if(val[a])return 0}
   else{for(const y of to[x])if(!val[y])return 0}
   return 1
  }
  function state(x){return val[x]*2+free(x)}
  function row(d,ones){
   if(d<ord.length){
    const x=ord[d];
    if(!from[x].some(v=>val[v])){val[x]=0;row(d+1,ones)}
    val[x]=1;row(d+1,ones|bit[x]);return
   }
   let total=0;for(const x of inside)total+=free(x);
   const boundary=[state(root),...cut.map(state)].join('');
   if(!rows.has(boundary))rows.set(boundary,new Map());
   put(rows.get(boundary),total,1n,ones)
  }
  row(0,0n);
  const out=msg();
  for(const [tag,local] of rows){
   let acc=local;
   children.forEach((child,j)=>{const t=new Map();product(t,acc,child[+tag[j+1]]);acc=t});
   accum(out[+tag[0]],acc)
  }
  return out
 }
 const ans=new Map(),r=vertex(0,-1);
 for(let i=0;i<4;i++)accum(ans,r[i],i&1);
 return new Map([...ans].sort(([a],[b])=>a-b))
}
function witness(m,one){
 const val=m.blocks.map((_,i)=>!!(one&(1n<<BigInt(i)))),pinned=val.map(()=>true);
 for(const [v,w] of m.edges){
  const a=m.owner[v],b=m.owner[w]; if(a===b)continue;
  if(val[a]&&!val[b])throw Error('解违反偏序');
  if(val[a]===val[b])pinned[val[a]?b:a]=false
 }
 return pinned.flatMap((p,i)=>p?[[i,val[i]]]:[]).sort(([a],[b])=>
       m.vertices[m.reps[a]][0]-m.vertices[m.reps[b]][0])
}
function propagate(m,pins,step){
 let yes=0n,no=0n;
 const points=[];
 for(const [b,v] of pins.slice(0,step)){
  const rep=m.reps[b],pos=1n<<BigInt(m.idx[rep]);
  points.push(v?rep:m.mate[rep]);
  if(v)yes|=m.blocks[b];
  else for(const x of m.black)if(m.blocks[m.owner[x]]&pos)no|=1n<<BigInt(m.idx[x])
 }
 if(yes&no)throw Error('指定点矛盾');
 const chosen=[];
 for(const v of m.black){
  const bit=1n<<BigInt(m.idx[v]);
  if(yes&bit)chosen.push(v);
  if(no&bit)chosen.push(m.mate[v])
 }
 return {points,chosen}
}
function layers(m){
 const where=new Map(m.S.map((p,i)=>[p.join(','),i]));
 const next=m.S.map(([x,y])=>[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]].map(([a,b])=>where.get([x+a,y+b].join(','))).filter(i=>i!==undefined));
 const enclosed=next.map(t=>t.length===6);
 const end=m.polygons.map((vs,i)=>m.colors[i]==='mid'?-1:m.owner[vs[0]]);
 const remaining=new Set(m.S.map((_,i)=>i).filter(i=>end[i]<0)),zones=[],labels=end.map(()=>[]);
 const branches=Array.from(m.blocks,()=>[]);
 if(m.blocks.length>1)while(remaining.size){
  const z=zones.length,Q=[remaining.values().next().value],ports=new Set();
  remaining.delete(Q[0]);
  for(const x of Q)for(const y of next[x]){
   if(end[y]<0){if(remaining.delete(y))Q.push(y)}
   else ports.add(end[y])
  }
  for(const t of ports)branches[t].push(z);
  zones.push({Q,ports})
 }
 const shared=branches.map(a=>a.length);
 function sum(t,from){
  let w=m.src.has(t)?1:-1;
  for(const z of branches[t])if(z!==from)for(const v of zones[z].ports)if(v!==t)w+=sum(v,z);
  return w
 }
 let neg=0;
 zones.forEach(({Q,ports},z)=>{
  for(const t of ports){
   if(shared[t]<2)continue;
   const w=sum(t,z)*(m.src.has(t)?1:-1); if(w<0)neg++;
   for(const i of Q)if(next[i].some(p=>end[p]===t))labels[i].push(w)
  }
 });
 const degree=end.map(t=>t<0?0:shared[t]);
 return {enclosed,labels,degree,neg,triples:shared.filter(x=>x===3).length,joins:shared.filter(x=>x>=2).length}
}
