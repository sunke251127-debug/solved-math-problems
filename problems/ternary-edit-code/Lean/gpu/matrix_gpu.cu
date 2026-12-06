// nvcc -O3 -std=c++17 -arch=sm_80 matrix_gpu.cu -o matrix_gpu
// matrix_gpu --info
// matrix_gpu jobs.txt JNNN --plan [--slot S] [--lo L] [--hi H]
// matrix_gpu jobs.txt JNNN output.bin [--slot S] [--lo L] [--hi H]
//   [--frontier 2048] [--threads 128] [--warps N] [--batch-mb 128]
//   [--max-bytes N] [--max-nodes N] [--catalogue catalogue.txt]
// The .idx sidecar is (hi-lo+1) little-endian uint64 offsets into output.bin.
// Every valid root option gets a subtree; invalid IDs have consecutive equal
// offsets. Tags 0..8 branch and 9..17 name an empty cell. An incomplete run
// publishes no UNSAT result. Final stdout is one JSON record.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = unsigned long long;
static_assert(sizeof(u64) == 8, "64-bit counters required");
constexpr int cells = 9, words = 729, maxK = 7;
constexpr unsigned short noId = 65535;
namespace fs = std::filesystem;
static void require(bool b, const std::string& s) { if (!b) throw std::runtime_error(s); }
static void cu(cudaError_t e, const char* op) {
  if (e != cudaSuccess) throw std::runtime_error(std::string(op) + ": " + cudaGetErrorString(e));
}
static std::string quoted(const std::string& s) {
  std::ostringstream out;
  out << '"';
  for (unsigned char c : s) {
    if (c == '"' || c == '\\') out << '\\' << c;
    else if (c < 32) out << ' ';
    else out << c;
  }
  out << '"';
  return out.str();
}
static u64 number(const std::string& s) {
  require(!s.empty() && s.find_first_not_of("0123456789") == std::string::npos, "invalid unsigned number: " + s);
  size_t n = 0; auto x = std::stoull(s, &n); require(n == s.size(), "invalid number"); return x;
}
static int jobNumber(std::string s) {
  if (!s.empty() && (s[0]=='J' || s[0]=='j')) s.erase(0,1);
  auto n=number(s); require(n<100000, "invalid job id"); return int(n);
}
static int integer(const std::string& s) {
  auto n=number(s); require(n <= unsigned(std::numeric_limits<int>::max()), "integer too large"); return int(n);
}
struct Config {
  std::string input, output, catalogue;
  int job=-1, slot=-1, lo=0, hi=-1, frontier=2048, threads=128, warps=0, batchMB=128;
  u64 maxBytes=8ull<<30, maxNodes=std::numeric_limits<u64>::max()-1;
  bool plan=false;
};
static Config arguments(int argc,char** argv) {
  require(argc>=4, "usage: matrix_gpu jobs.txt JNNN output.bin|--plan [options]");
  Config c; c.input=argv[1]; c.job=jobNumber(argv[2]); c.plan=std::string(argv[3])=="--plan";
  if (!c.plan) c.output=argv[3];
  for (int i=4;i<argc;++i) {
    std::string key=argv[i]; require(i+1<argc,"missing value for "+key); std::string v=argv[++i];
    if(key=="--slot") c.slot=integer(v); else if(key=="--lo") c.lo=integer(v);
    else if(key=="--hi") c.hi=integer(v); else if(key=="--frontier") c.frontier=integer(v);
    else if(key=="--threads") c.threads=integer(v); else if(key=="--warps") c.warps=integer(v);
    else if(key=="--batch-mb") c.batchMB=integer(v); else if(key=="--max-bytes") c.maxBytes=number(v);
    else if(key=="--max-nodes") c.maxNodes=number(v); else if(key=="--catalogue") c.catalogue=v;
    else throw std::runtime_error("unknown option "+key);
  }
  require(c.slot<9 && c.frontier>0 && c.frontier<=1000000 && c.batchMB>0 &&
    c.threads>=32 && c.threads<=1024 && c.threads%32==0 && c.maxNodes>0, "invalid launch or range option");
  return c;
}
struct Job { int anchor=-1; std::array<int,cells> k{}; };
struct Input {
  std::array<std::array<u64,12>,words> adj{};
  Job job;
  bool edge(int a,int b) const { return (adj[a][b/64] >> (b%64))&1; }
};
static Input readJobs(const Config& c) {
  std::ifstream f(c.input); require(bool(f),"cannot open "+c.input);
  std::string t; int n; f>>t>>n; require(t=="TERNARY_EDIT_JOBS" && n==1,"bad jobs header");
  f>>t>>n; require(t=="WORDS" && n==words,"bad word count"); Input in;
  for(int v=0;v<words;++v) {
    int id; f>>t>>id; require(t=="A" && id==v,"bad adjacency row");
    for(auto &m:in.adj[v]) {
      std::string hex; f>>hex;
      require(hex.size()==16 && hex.find_first_not_of("0123456789abcdefABCDEF")==std::string::npos,"bad adjacency word");
      m=std::stoull(hex,nullptr,16);
    }
  }
  f>>t>>n; require(t=="JOBS" && n>0,"bad job list");
  bool found=false;
  for(int j=0;j<n;++j) {
    std::string id,kind; f>>t>>id>>kind; require(t=="J" && (kind=="P" || kind=="A"),"bad job record");
    Job p; if(kind=="A") f>>p.anchor;
    int total=0; for(int &k:p.k){f>>k; require(k>=0 && k<=maxK,"bad cell size");total+=k;}
    require(bool(f) && total==36,"invalid job payload");
    if(kind=="A") require(p.anchor>=0 && p.anchor<162 && p.anchor%3==0 &&
       std::all_of(p.k.begin(),p.k.end(),[](int k){return k==4;}),"bad uniform anchor");
    if(jobNumber(id)==c.job){require(!found,"duplicate job id");in.job=p;found=true;}
  }
  require(found,"job not found");return in;
}
struct Mask { u64 lo=0,hi=0; };
struct Item { Mask set; std::array<unsigned char,maxK> mid{}; };
using Catalogue=std::array<std::vector<Item>,maxK+1>;
static int wordId(int slot,int v) { return (slot/3)*243+3*v+slot%3; }
static void enumerate(const std::array<Mask,81>& edge, Catalogue& cat, Item item,int k,Mask rem) {
  cat[k].push_back(item);
  if(k==maxK)return;
  while(rem.lo || rem.hi){
    int i;
    if(rem.lo){i=__builtin_ctzll(rem.lo);rem.lo&=rem.lo-1;}
    else{i=64+__builtin_ctzll(rem.hi);rem.hi&=rem.hi-1;}
    Item next=item;next.mid[k]=static_cast<unsigned char>(i);
    if(i<64)next.set.lo|=1ull<<i;else next.set.hi|=1ull<<(i-64);
    enumerate(edge,cat,next,k+1,{rem.lo&edge[i].lo,rem.hi&edge[i].hi});
  }
}
static Catalogue catalogues(const Input& in,const Config& cfg) {
  std::array<Mask,81> e{};
  for(int x=0;x<81;++x)for(int y=0;y<81;++y)if(in.edge(wordId(0,x),wordId(0,y))){
    if(y<64)e[x].lo|=1ull<<y;else e[x].hi|=1ull<<(y-64);
  }
  Catalogue cat;enumerate(e,cat,{},0,{~0ull,(1ull<<17)-1});
  const int counts[]={1,81,1725,11077,19356,8100,918,48};
  for(int k=0;k<=maxK;++k)require(cat[k].size()==size_t(counts[k]),"unexpected four-word catalogue size");
  fs::path path=cfg.catalogue.empty()?fs::path(cfg.input).parent_path()/"catalogue.txt":fs::path(cfg.catalogue);
  if(!cfg.catalogue.empty() || fs::exists(path)){
    std::ifstream f(path);std::string t;int n;f>>t>>n;require(t=="TERNARY_EDIT_CATALOGUE" && n==1,"bad catalogue header");
    f>>t>>n;require(t=="SIZES" && n==8,"bad catalogue sizes");
    for(int k=0;k<=maxK;++k){
      int x,m;f>>t>>x>>m;require(t=="K" && x==k && m==counts[k],"catalogue shape mismatch");
      for(int i=0;i<m;++i){int row;f>>t>>x>>row;require(t=="C" && x==k && row==i,"catalogue id mismatch");
        for(int j=0;j<k;++j){int a;f>>a;require(a==cat[k][i].mid[j],"catalogue ordering mismatch");}}
    }
    require(bool(f),"truncated catalogue");
  }
  return cat;
}
struct Layout { int k[cells]{},n[cells]{},off[cells+1]{},opt[cells+1]{};int stride=0; };
struct OptionWords { unsigned short v[maxK]; };
struct Prefix { unsigned short id[cells]; };
static Prefix freshPrefix(){Prefix p;std::fill(p.id,p.id+cells,noId);return p;}
struct Tables {
  Layout d;
  std::vector<u32> initial, compat;
  std::vector<OptionWords> options;
  bool live(int s,int i) const{return (initial[d.off[s]+i/32]>>(i%32))&1;}
};
static Tables domains(const Input& in,const Catalogue& cat) {
  Tables t;auto& d=t.d;
  for(int s=0;s<cells;++s){d.k[s]=in.job.k[s];d.n[s]=int(cat[d.k[s]].size());
    d.off[s+1]=d.off[s]+(d.n[s]+31)/32;d.opt[s+1]=d.opt[s]+d.n[s];}
  d.stride=d.off[cells];t.initial.assign(d.stride,0);t.options.resize(d.opt[cells]);
  for(int s=0;s<cells;++s)for(int i=0;i<d.n[s];++i){
    const Item& it=cat[d.k[s]][i];auto &o=t.options[d.opt[s]+i];
    for(int j=0;j<d.k[s];++j)o.v[j]=wordId(s,it.mid[j]);
    if(s!=0 || in.job.anchor<0 || it.mid[0]==in.job.anchor/3)
      t.initial[d.off[s]+i/32]|=1u<<(i%32);
  }
  return t;
}
static void transitions(Tables& t,const Input& in,const Catalogue& cat) {
  auto& d=t.d;t.compat.assign(size_t(words)*d.stride,0);
  for(int v=0;v<words;++v)for(int s=0;s<cells;++s){
    Mask allowed;
    for(int m=0;m<81;++m)if(in.edge(v,wordId(s,m))){
      if(m<64)allowed.lo|=1ull<<m;else allowed.hi|=1ull<<(m-64);
    }
    u32* row=t.compat.data()+size_t(v)*d.stride+d.off[s];
    for(int i=0;i<d.n[s];++i){const Mask a=cat[d.k[s]][i].set;
      if(!(a.lo&~allowed.lo) && !(a.hi&~allowed.hi))row[i/32]|=1u<<(i%32);}
  }
}
static int countRoot(const Tables& t,int s){int n=0;for(int j=t.d.off[s];j<t.d.off[s+1];++j)n+=__builtin_popcount(t.initial[j]);return n;}
static void rootRange(Config& c,const Tables& t) {
  if(c.slot<0){c.slot=0;for(int s=1;s<9;++s)if(countRoot(t,s)<countRoot(t,c.slot))c.slot=s;}
  if(c.hi<0)c.hi=t.d.n[c.slot];
  require(c.lo<=c.hi && c.hi<=t.d.n[c.slot],"range is outside the selected catalogue");
}

// The CPU expands only a bounded scheduling front. Empty-domain leaves are
// left for a GPU warp, including root ranges that happen to be very easy.
struct HostNode { Prefix p; int slot=-1; std::vector<int> children; };
struct Frontier { std::vector<Prefix> tasks; std::vector<int> events; std::vector<size_t> rootEvents; };
static std::vector<u32> domainAt(const Tables& t,const Prefix& p) {
  std::vector<u32> dom=t.initial;const Layout& d=t.d;
  for(int s=0;s<9;++s)if(p.id[s]!=noId){
    auto& opt=t.options[d.opt[s]+p.id[s]];
    for(int a=0;a<d.k[s];++a){
      auto* row=t.compat.data()+size_t(opt.v[a])*d.stride;
      for(int j=0;j<d.stride;++j)dom[j]&=row[j];
    }
  }
  return dom;
}
static void flatten(const std::vector<HostNode>& nodes,int i,Frontier& f) {
  auto& x=nodes[i];
  if(x.slot<0){f.events.push_back(int(f.tasks.size()));f.tasks.push_back(x.p);return;}
  f.events.push_back(~x.slot);
  for(int child:x.children)flatten(nodes,child,f);
}
static Frontier prepare(const Tables& t,const Config& c) {
  std::vector<HostNode> nodes; std::vector<int> roots(c.hi-c.lo,-1);
  std::queue<int> pending;
  for(int id=c.lo;id<c.hi;++id)if(t.live(c.slot,id)){
    Prefix p=freshPrefix();p.id[c.slot]=id;
    int i=int(nodes.size());nodes.push_back({p,-1,{}});roots[id-c.lo]=i;pending.push(i);
  }
  int leaves=int(nodes.size());
  while(!pending.empty() && leaves<c.frontier){
    int ix=pending.front();pending.pop(); Prefix p=nodes[ix].p;
    auto dom=domainAt(t,p); int slot=-1,best=std::numeric_limits<int>::max(); bool empty=false;
    for(int s=0;s<9;++s)if(p.id[s]==noId){
      int n=0;for(int j=t.d.off[s];j<t.d.off[s+1];++j)n+=__builtin_popcount(dom[j]);
      if(!n){empty=true;break;}
      if(n>=2 && n<best && n-1<=c.frontier-leaves){best=n;slot=s;}
    }
    if(empty||slot<0)continue;
    nodes[ix].slot=slot;std::vector<int> children;
    for(int j=t.d.off[slot];j<t.d.off[slot+1];++j){
      u32 bits=dom[j];while(bits){int id=(j-t.d.off[slot])*32+__builtin_ctz(bits);bits&=bits-1;
        Prefix child=p;child.id[slot]=id;int ni=int(nodes.size());
        nodes.push_back({child,-1,{}});children.push_back(ni);pending.push(ni);}
    }
    nodes[ix].children=std::move(children);leaves+=best-1;
  }
  Frontier out;out.rootEvents.reserve(roots.size()+1);out.rootEvents.push_back(0);
  for(int i:roots){if(i>=0)flatten(nodes,i,out);out.rootEvents.push_back(out.events.size());}
  return out;
}

enum DeviceStatus { OK=0, FOUND=1, LIMIT=2, MISMATCH=3 };
__device__ __forceinline__ int warpSum(int n){
  constexpr u32 all=0xffffffffu;
  for(int d=16;d;d/=2)n+=__shfl_down_sync(all,n,d);
  return __shfl_sync(all,n,0);
}
__device__ __forceinline__ int nextOption(const u32* dom,const Layout& d,int s,int start,int lane) {
  constexpr u32 all=0xffffffffu;
  for(int j=start/32;j<d.off[s+1]-d.off[s];j+=32){
    int w=j+lane;u32 b=w<d.off[s+1]-d.off[s]?dom[d.off[s]+w]:0;
    if(w==start/32)b&=0xffffffffu<<(start%32);
    u32 live=__ballot_sync(all,b!=0);
    if(live){int l=__ffs(live)-1;u32 selected=__shfl_sync(all,b,l);return 32*(j+l)+__ffs(selected)-1;}
  }
  return -1;
}
__device__ __forceinline__ void emitTag(unsigned char* out,u64 base,u64& written,u64 bound,
                                         int code,int lane,int* status,bool& stop) {
  if(written>=bound){if(lane==0)atomicCAS(status,OK,LIMIT);stop=true;return;}
  if(out && lane==0)out[base+written]=static_cast<unsigned char>(code);
  ++written;
}
// One full warp cooperates on each search. Domain rows are 32-bit candidate
// vectors, scanned and intersected in coalesced lane groups. The path's nine
// domain snapshots are private to the persistent warp in device global memory.
__global__ void searchKernel(Layout d,const u32* initial,const u32* compat,const OptionWords* opts,
    const Prefix* tasks,int taskCount,u32* scratch,int warpCount,int* ticket,int* status,
    Prefix* witness,u64* counts,const u64* offsets,unsigned char* output,u64 maxNodes) {
  constexpr u32 all=0xffffffffu;
  int lane=int(threadIdx.x)&31;
  int warp=(int(blockIdx.x)*int(blockDim.x)+int(threadIdx.x))/32;
  if(warp>=warpCount)return;
  u32* stack=scratch+size_t(warp)*10*d.stride;
  for(;;){
    int task=0, state=0;
    if(lane==0){state=atomicAdd(status,0);if(state==OK)task=atomicAdd(ticket,1);}
    state=__shfl_sync(all,state,0);task=__shfl_sync(all,task,0);
    if(state!=OK || task>=taskCount)return;
    Prefix path=tasks[task];int used=0;
    for(int s=0;s<9;++s)if(path.id[s]!=noId)used|=1<<s;
    for(int j=lane;j<d.stride;j+=32){
      u32 bits=initial[j];
      for(int s=0;s<9;++s)if(path.id[s]!=noId){
        const auto& o=opts[d.opt[s]+path.id[s]];
        for(int i=0;i<d.k[s];++i)bits&=compat[size_t(o.v[i])*d.stride+j];
      }
      stack[j]=bits;
    }
    __syncwarp();
    int depth=0, flags[10], slots[10], next[10];flags[0]=used;slots[0]=-1;
    u64 written=0,base=output?offsets[task]:0,bound=output?counts[task]:maxNodes;
    bool stop=false;
    while(depth>=0 && !stop){
      u32* dom=stack+size_t(depth)*d.stride;
      if(slots[depth]<0){
        if(flags[depth]==511){
          if(lane==0 && atomicCAS(status,OK,FOUND)==OK)*witness=path;
          return;
        }
        int best=2147483647,sbest=-1,empty=-1;
        for(int s=0;s<9;++s)if(!(flags[depth]&(1<<s))){
          int n=0;
          for(int j=d.off[s]+lane;j<d.off[s+1];j+=32)n+=__popc(dom[j]);
          n=warpSum(n);
          if(n==0){empty=s;break;}
          if(n<best){best=n;sbest=s;}
        }
        if(empty>=0){emitTag(output,base,written,bound,9+empty,lane,status,stop);--depth;continue;}
        emitTag(output,base,written,bound,sbest,lane,status,stop);
        if(stop)break;
        slots[depth]=sbest;next[depth]=0;
      }
      int s=slots[depth],id=nextOption(dom,d,s,next[depth],lane);
      if(id<0){--depth;continue;}
      next[depth]=id+1;path.id[s]=static_cast<unsigned short>(id);
      int childMask=flags[depth]|(1<<s);u32* dest=dom+d.stride;
      const auto& o=opts[d.opt[s]+id];
      for(int t=0;t<9;++t)if(!(childMask&(1<<t))){
        for(int j=d.off[t]+lane;j<d.off[t+1];j+=32){
          u32 bits=dom[j];
          for(int a=0;a<d.k[s];++a)bits&=compat[size_t(o.v[a])*d.stride+j];
          dest[j]=bits;
        }
      }
      __syncwarp();++depth;flags[depth]=childMask;slots[depth]=-1;
    }
    if(stop)return;
    if(!output){if(lane==0)counts[task]=written;}
    else if(written!=counts[task]){if(lane==0)atomicCAS(status,OK,MISMATCH);return;}
  }
}

template<class T> class Device {
  T* p=nullptr;
 public:
  explicit Device(size_t n=0){if(n){require(n<=SIZE_MAX/sizeof(T),"allocation overflow");cu(cudaMalloc(reinterpret_cast<void**>(&p),n*sizeof(T)),"cudaMalloc");}}
  ~Device(){if(p)cudaFree(p);}
  Device(const Device&)=delete;
  Device& operator=(const Device&)=delete;
  T* ptr() const{return p;}
  void put(const T* a,size_t n){if(n)cu(cudaMemcpy(p,a,n*sizeof(T),cudaMemcpyHostToDevice),"upload");}
  void get(T* a,size_t n) const{if(n)cu(cudaMemcpy(a,p,n*sizeof(T),cudaMemcpyDeviceToHost),"download");}
};
static cudaDeviceProp gpuInfo(){
  int d=0;cu(cudaGetDevice(&d),"get CUDA device");
  cudaDeviceProp p{};cu(cudaGetDeviceProperties(&p,d),"CUDA device properties");
  require(p.warpSize==32,"this kernel requires 32-lane warps");return p;
}
static std::vector<int> confirmWitness(const Prefix& p,const Tables& t,const Input& in,const Config& c){
  std::vector<int> result;
  for(int s=0;s<9;++s){
    int id=p.id[s];require(id<t.d.n[s] && t.live(s,id),"invalid device witness domain");
    if(s==c.slot)require(id>=c.lo && id<c.hi,"witness outside root range");
    const auto& o=t.options[t.d.opt[s]+id];
    for(int j=0;j<t.d.k[s];++j){
      for(int a:result)require(in.edge(a,o.v[j]) && in.edge(o.v[j],a),"non-clique device witness");
      result.push_back(o.v[j]);
    }
  }
  require(result.size()==36,"wrong device witness length");return result;
}
static void little64(std::ostream& out,u64 n){
  char b[8];for(int k=0;k<8;++k)b[k]=static_cast<char>(n>>(8*k));out.write(b,8);
}
struct TempFiles{
  fs::path bin,idx;
  ~TempFiles(){std::error_code ec;fs::remove(bin,ec);fs::remove(idx,ec);}
};
static int solve(const Config& c,const Input& in,Tables& t,const Catalogue& cat) {
  auto begin=std::chrono::steady_clock::now();
  auto gp=gpuInfo();
  transitions(t,in,cat);Frontier front=prepare(t,c);
  const int nt=int(front.tasks.size()),tpb=c.threads;
  std::vector<u64> counts(nt);
  const size_t stride=t.d.stride;
  size_t freeBytes,totalBytes;cu(cudaMemGetInfo(&freeBytes,&totalBytes),"free GPU memory");
  int maxWarps=std::min(nt,c.warps?c.warps:gp.multiProcessorCount*12);
  size_t staticBytes=t.compat.size()*sizeof(u32)+t.options.size()*sizeof(OptionWords)+
    size_t(nt)*(sizeof(Prefix)+2*sizeof(u64))+stride*sizeof(u32)+(16ull<<20);
  require(freeBytes>staticBytes,"insufficient device memory for domain tables");
  size_t scratchPer=10*stride*sizeof(u32);
  auto fit=(freeBytes-staticBytes)/2/std::max<size_t>(1,scratchPer);
  int nw=std::min<int>(maxWarps,int(std::min<size_t>(fit,2147483647)));
  require(nt==0 || nw>0,"insufficient memory for even one search warp");
  require(tpb<=gp.maxThreadsPerBlock,"unsupported threads per block");
  Device<u32> initial(stride),compat(t.compat.size()),scratch(size_t(nw)*10*stride);
  Device<OptionWords> options(t.options.size());Device<Prefix> tasks(nt),witness(1);
  Device<u64> deviceCounts(nt),offsets(nt);Device<int> status(1),ticket(1);
  initial.put(t.initial.data(),stride);compat.put(t.compat.data(),t.compat.size());
  options.put(t.options.data(),t.options.size());tasks.put(front.tasks.data(),nt);
  int zero=0;status.put(&zero,1);
  auto run=[&](int first,int length,unsigned char* output)->int{
    if(!length)return OK;
    int active=std::min(nw,length),blocks=(active+tpb/32-1)/(tpb/32);
    ticket.put(&zero,1);
    searchKernel<<<blocks,tpb>>>(t.d,initial.ptr(),compat.ptr(),options.ptr(),tasks.ptr()+first,
      length,scratch.ptr(),active,ticket.ptr(),status.ptr(),witness.ptr(),deviceCounts.ptr()+first,
      offsets.ptr()+first,output,c.maxNodes);
    cu(cudaGetLastError(),"launch search kernel");cu(cudaDeviceSynchronize(),"execute search kernel");
    int code;status.get(&code,1);return code;
  };
  int state=run(0,nt,nullptr);
  if(state==FOUND){
    Prefix p;witness.get(&p,1);auto vs=confirmWitness(p,t,in,c);
    std::cout<<"{\"status\":\"SAT\",\"job\":"<<c.job<<",\"slot\":"<<c.slot
      <<",\"lo\":"<<c.lo<<",\"hi\":"<<c.hi<<",\"gpu_tasks\":"<<nt<<",\"words\":[";
    for(size_t i=0;i<vs.size();++i)std::cout<<(i?",":"")<<vs[i];
    std::cout<<"]}\n";return 10;
  }
  require(state==OK,state==LIMIT?"GPU per-subtree node limit exceeded":"GPU count pass failed");
  deviceCounts.get(counts.data(),nt);
  std::vector<u64> evPos(front.events.size()+1,0);
  for(size_t i=0;i<front.events.size();++i){
    int event=front.events[i];u64 add=event<0?1:counts[event];
    require(add<=c.maxBytes && evPos[i]<=c.maxBytes-add,"trace exceeds --max-bytes; split the range");
    evPos[i+1]=evPos[i]+add;
  }
  auto tag=std::to_string(std::chrono::steady_clock::now().time_since_epoch().count());
  TempFiles temp{c.output+".part."+tag,c.output+".idx.part."+tag};
  std::ofstream out(temp.bin,std::ios::binary|std::ios::trunc);
  std::ofstream idx(temp.idx,std::ios::binary|std::ios::trunc);
  require(bool(out)&&bool(idx),"cannot open temporary trace files");
  for(auto e:front.rootEvents)little64(idx,evPos[e]);idx.close();require(bool(idx),"index write failed");
  cu(cudaMemGetInfo(&freeBytes,&totalBytes),"free output memory");
  u64 batchTarget=std::min<u64>(u64(c.batchMB)<<20,freeBytes/2);
  size_t event=0;
  for(int first=0;first<nt;){
    int last=first;u64 size=0;std::vector<u64> off;
    while(last<nt && (last==first || (counts[last]<=batchTarget && size<=batchTarget-counts[last]))){
      off.push_back(size);size+=counts[last++];
    }
    require(size>0 && size<=freeBytes-std::min<size_t>(freeBytes,8ull<<20),"one trace subtree exceeds free GPU memory; raise --frontier or narrow the range");
    require(size<=SIZE_MAX,"output batch too large");Device<unsigned char> bytes{static_cast<size_t>(size)};
    cu(cudaMemcpy(offsets.ptr()+first,off.data(),off.size()*sizeof(u64),cudaMemcpyHostToDevice),"write pass offsets");
    require(run(first,last-first,bytes.ptr())==OK,"trace replay count mismatch, limit, or device state change");
    std::vector<unsigned char> data(static_cast<size_t>(size));bytes.get(data.data(),data.size());
    while(event<front.events.size()){
      int token=front.events[event];
      if(token>=last)break;
      if(token<0)out.put(static_cast<char>(~token));
      else{
        require(token>=first,"internal event order error");
        out.write(reinterpret_cast<const char*>(data.data()+off[token-first]),static_cast<std::streamsize>(counts[token]));
      }
      ++event;
    }
    require(bool(out),"trace write failed");first=last;
  }
  while(event<front.events.size()){int id=front.events[event++];require(id<0,"missing GPU subtree");out.put(static_cast<char>(~id));}
  out.close();require(bool(out) && fs::file_size(temp.bin)==evPos.back(),"incorrect trace length");
  require(fs::file_size(temp.idx)==8*front.rootEvents.size(),"incorrect index length");
  fs::rename(temp.idx,c.output+".idx");fs::rename(temp.bin,c.output);
  auto ms=std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-begin).count();
  std::cout<<"{\"status\":\"UNSAT\",\"job\":"<<c.job<<",\"slot\":"<<c.slot<<",\"lo\":"<<c.lo
    <<",\"hi\":"<<c.hi<<",\"nodes\":"<<evPos.back()<<",\"bytes\":"<<evPos.back()
    <<",\"gpu_tasks\":"<<nt<<",\"warps\":"<<nw<<",\"ms\":"<<ms<<"}\n";
  return 0;
}
int main(int argc,char** argv){
  try{
    if(argc==2 && std::string(argv[1])=="--info"){
      auto p=gpuInfo();size_t f,t;cu(cudaMemGetInfo(&f,&t),"GPU memory");
      std::cout<<"{\"status\":\"INFO\",\"gpu\":"<<quoted(p.name)<<",\"sm\":"<<p.major*10+p.minor
        <<",\"multiprocessors\":"<<p.multiProcessorCount<<",\"free_bytes\":"<<f<<",\"total_bytes\":"<<t<<"}\n";
      return 0;
    }
    Config c=arguments(argc,argv);Input in=readJobs(c);auto cat=catalogues(in,c);
    auto t=domains(in,cat);rootRange(c,t);
    if(c.plan){
      int live=0;for(int i=c.lo;i<c.hi;++i)live+=t.live(c.slot,i);
      std::cout<<"{\"status\":\"PLAN\",\"job\":"<<c.job<<",\"slot\":"<<c.slot<<",\"domain_size\":"<<t.d.n[c.slot]
        <<",\"lo\":"<<c.lo<<",\"hi\":"<<c.hi<<",\"remaining_root_ids\":"<<live<<"}\n";return 0;
    }
    return solve(c,in,t,cat);
  }catch(const std::exception& e){
    std::cerr<<e.what()<<"\n";std::cout<<"{\"status\":\"ERROR\",\"error\":"<<quoted(e.what())<<"}\n";return 2;
  }
}
