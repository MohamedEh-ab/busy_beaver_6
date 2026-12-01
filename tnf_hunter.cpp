// tnf_hunter.cpp - Tree-Normal-Form enumerator for 6-state/2-symbol machines on top of the Stage 1+2 RLE/prefix-hash core.
// Build: g++ -O3 -std=c++20 -o tnf_hunter tnf_hunter.cpp      Run: ./tnf_hunter [--nodes N] [--secs S] [--macro M] [--seed X] [--nofold]
#define RLE_AS_LIB
#include "rle_engine.cpp"                       // reuses St (RLE stack + O(1) prefix hashes), Blk, Tr, Ev, pw()
struct Tab{ array<array<Tr,2>,6> t; array<array<bool,2>,6> d{}; int nd=0; };
struct Cfg{ St S[2]; int q=0; u64 raw=0,mac=0,cnt[2]={0,0}; array<array<size_t,12>,2> mn{}; array<array<u64,12>,2> mnc{}; array<array<vector<Ev>,12>,2> H; };
enum{UNDEF,NONHALT,FOLDNH,HOLD,OVF};
static u64 g_ev=0,g_fold=0;
// Resumable Stage 1 (lifted self-loop sweeps) + Stage 2 (window / exact recurrence / affine fold) until an UNDEFINED transition is read.
static int advance(Cfg&c,const Tab&T,bool fold,u64 budget,const char*&why){
  auto&L=c.S[0];auto&R=c.S[1];
  for(;;){
    if(c.mac>=budget){why="macro budget";return HOLD;}
    int dir=0; int rc=macro_step(L,R,c.q,c.raw,dir,[&](int qq,int ss)->const Tr*{return T.d[qq][ss]?&T.t[qq][ss]:nullptr;});
    if(rc==2)return UNDEF; if(rc==1||rc==3){why="blank sweep";return NONHALT;} c.mac++;
    for(int e=0;e<2;e++) for(int m=0;m<12;m++){ c.mn[e][m]=min(c.mn[e][m],vsz(c.S[1-e],e)); c.mnc[e][m]=min(c.mnc[e][m],vcells(c.S[1-e],e)); }
    int e=(dir==1&&R.cells<=1)?1:(dir==0&&L.empty())?0:-1; if(e<0)continue;
    int hs=R.near(), kq=c.q*2+hs; St&opp=c.S[1-e]; HeadHold hh(R,e==0&&!R.empty()); c.cnt[e]++; g_ev++;
    Ev ev{c.raw,c.cnt[e],opp.hs(),opp.hc(),opp.hy(),opp.size(),0,{}}; auto&A=c.H[e][kq];
    if(!A.empty()&&A.back().sz==ev.sz&&A.back().hy==ev.hy) ev.snap=opp.v;
    if(push_event(A,opp,std::move(ev),c.mn[e][kq],c.mnc[e][kq])){why="translated cycler";return NONHALT;}
    if(A.size()>=3&&fold){ Ev&a=A[A.size()-3],&b=A[A.size()-2],&cc=A[A.size()-1]; size_t N=cc.sz;
      if(a.sz==N&&b.sz==N&&a.hy==b.hy&&b.hy==cc.hy&&b.cnt-a.cnt==cc.cnt-b.cnt&&cc.hc-b.hc==b.hc-a.hc){
        if(a.hf==b.hf&&b.hf==cc.hf){why="exact config recurrence";return NONHALT;}
        if(b.snap.size()==N&&cc.snap.size()==N){ vector<long long> d(N); u64 m=cc.cnt-b.cnt,J=UINT64_MAX;
          for(size_t i=0;i<N;i++){ d[i]=(long long)cc.snap[i].n-(long long)b.snap[i].n; if(d[i]<0)J=min(J,cc.snap[i].n<2?0:(cc.snap[i].n-2)/(u64)(-d[i])); }
          if(J==UINT64_MAX){why="affine growth, unproven";return FOLDNH;}
          if(J>=1){ const i128 LIM=(i128)1<<62; vector<i128> nn(N); bool ovf=false;
            for(size_t i=0;i<N;i++){nn[i]=(i128)opp.v[i].n+(i128)J*d[i]; if(nn[i]>LIM)ovf=true;}
            long long dt1=b.raw-a.raw,dt2=cc.raw-b.raw,D2=dt2-dt1; i128 nr=(i128)c.raw+(i128)J*dt2+(i128)D2*((i128)J*(J+1)/2); if(nr>LIM)ovf=true;   // nr<0 = affine step-time model invalid -> fold REJECTED
            if(ovf){why="u64 overflow in fold";return OVF;}
            if(nr>=0){ for(size_t i=0;i<N;i++)opp.v[i].n=(u64)nn[i]; opp.rebuild(); c.raw=(u64)nr; c.cnt[e]+=J*m; c.mac++; g_fold++; A.clear(); } } } } }
  }
}
static string tabstr(const Tab&T,const char*halt=nullptr,int hq=-1,int hs=-1){
  string o; for(int q=0;q<6;q++){ for(int s=0;s<2;s++){
    if(q==hq&&s==hs&&halt) o+=halt; else if(!T.d[q][s]) o+="---"; else {const Tr&t=T.t[q][s]; o+=char('0'+t.w); o+=t.d?'R':'L'; o+=char('A'+t.nx);} }
    if(q<5)o+='_'; } return o; }
static string blocks(const St&s){ if(s.empty())return "-"; string o; size_t m=min<size_t>(s.size(),8);
  for(size_t i=0;i<m;i++)o+=(s.v[i].s<2?string(""):string("(")+to_string(s.v[i].s-2)+to_string(1-(s.v[i].s-2))+")")+to_string(s.v[i].s<2?s.v[i].s:-1).substr(0,s.v[i].s<2?1:0)+"^"+to_string(s.v[i].n)+(i+1<m?" ":""); if(s.size()>m)o+=" ..+"+to_string(s.size()-m); return o; }
struct Champ{u64 raw,marks,mac;string tab;};
struct Hold{double score;string tab,sig;u64 raw,mac;size_t blocks;string why;bool ovf;};
static u64 MAXN=250000,MACRO=25000; static double MAXS=5.0; static bool FOLD=true,SHUF=false; static mt19937_64 rng;
static u64 AUDIT=0,nAud=0,nAudBad=0,nAudF=0,nAudFBad=0; static u64 nodes=0,nHalt=0,nNon=0,nFold=0,nHold=0,nHoldTriv=0,nOvf=0; static vector<Champ> champs; static vector<Hold> holds; static bool stopped=false;
static chrono::steady_clock::time_point T0=chrono::steady_clock::now();
static double el(){return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}
// Soundness audit: plain-tape TM simulation (no RLE, no Stage 2) of a classified-non-halting node; it must NEVER read an undefined transition.
static bool audit_reads_undef(const Tab&T,u64 cap=200000){ vector<signed char> tp(2*cap+8,0); long h=cap+4; int q=0;
  for(u64 i=0;i<cap;i++){ int s=tp[h]; if(!T.d[q][s])return true; const Tr&t=T.t[q][s]; tp[h]=t.w; h+=t.d?1:-1; q=t.nx; } return false; }
static void dfs(Cfg c,Tab T,int maxst){
  if(stopped)return; if(nodes>=MAXN||((nodes&255)==0&&el()>=MAXS)){stopped=true;return;}
  const char*why=""; int r=advance(c,T,FOLD,MACRO,why);
  if(r==NONHALT){nNon++; if(AUDIT&&nNon%AUDIT==0){nAud++; if(audit_reads_undef(T)){nAudBad++; fprintf(stderr,"AUDIT VIOLATION (proven non-halting node reads an undefined transition): %s [%s]\n",tabstr(T).c_str(),why);}} return;}
  if(r==FOLDNH){nFold++; if(AUDIT&&nFold%AUDIT==0){nAudF++; if(audit_reads_undef(T))nAudFBad++;} return;}
  if(r==HOLD||r==OVF){ size_t nb=c.S[0].size()+c.S[1].size(); if(r==OVF)nOvf++;
    if(nb<3){nHoldTriv++;return;} nHold++;   // (u64-overflow holdouts always rank first in the export)
    double sc=nb*log2((double)c.raw+2.0); string sig="L["+blocks(c.S[0])+"] R["+blocks(c.S[1])+"]";
    holds.push_back({sc,tabstr(T),sig,c.raw,c.mac,nb,why,r==OVF}); sort(holds.begin(),holds.end(),[](auto&a,auto&b){return a.ovf!=b.ovf?a.ovf:a.score>b.score;}); if(holds.size()>1000)holds.pop_back(); return; }
  int q=c.q,s=c.S[1].near();                               // UNDEF: head read an undefined (q,s)
  if(T.nd==11){ u64 marks=1*(s==0)+ones(c.S[0])+ones(c.S[1]);   // 12th transition := HALT (writes 1, counts as a step)
    nHalt++; champs.push_back({c.raw+1,marks,c.mac+1,tabstr(T,"1RZ",q,s)}); sort(champs.begin(),champs.end(),[](auto&a,auto&b){return a.raw!=b.raw?a.raw>b.raw:a.marks>b.marks;}); if(champs.size()>5)champs.pop_back(); return; }
  vector<array<int,3>> opt; for(int w=0;w<2;w++)for(int d=0;d<2;d++)for(int nx=0;nx<=min(5,maxst+1);nx++)opt.push_back({w,d,nx});
  if(SHUF)shuffle(opt.begin(),opt.end(),rng);
  for(auto&o:opt){ if(stopped)return; Tab T2=T; T2.t[q][s]={o[0],o[1],o[2]}; T2.d[q][s]=true; T2.nd++; nodes++; dfs(c,T2,max(maxst,o[2])); }   // Cfg copied per child
}
int main(int argc,char**argv){
  for(int i=1;i<argc;i++){ string a=argv[i]; auto nx=[&]{return string(argv[++i]);};
    if(a=="--nodes")MAXN=stoull(nx()); else if(a=="--secs")MAXS=stod(nx()); else if(a=="--macro")MACRO=stoull(nx()); else if(a=="--seed"){SHUF=true;rng.seed(stoull(nx()));} else if(a=="--nofold")FOLD=false; else if(a=="--audit")AUDIT=stoull(nx()); }
  Tab T; T.t[0][0]={1,1,1}; T.d[0][0]=true; T.nd=1; nodes=1; dfs(Cfg(),T,1); double secs=el();   // (A,0)->1RB fixed by reflection + relabeling symmetry
  printf("TNF sweep: nodes=%llu in %.2fs = %.0f machines/s  (limit: %s)  order=%s fold=%s macro/machine=%llu\n",nodes,secs,nodes/secs,nodes>=MAXN?"MAX_TREE_NODES":stopped?"wall-clock":"tree exhausted",SHUF?"shuffled":"lexicographic",FOLD?"on":"off",MACRO);
  printf("  HALT=%llu  NONHALT_PROVEN=%llu  NONHALT_AFFINE_UNPROVEN=%llu  HOLDOUT(>=3 blocks)=%llu (of which u64-overflow=%llu)  trivial-holdouts(<3 blocks)=%llu  boundary_events=%llu folds=%llu\n",nHalt,nNon,nFold,nHold,nOvf,nHoldTriv,g_ev,g_fold);
  if(AUDIT)printf("Soundness audit (every %llu-th classified node re-simulated on a plain tape for 200,000 steps): NONHALT_PROVEN audited=%llu violations=%llu | AFFINE_UNPROVEN audited=%llu reached-undefined=%llu\n",AUDIT,nAud,nAudBad,nAudF,nAudFBad);
  printf("Top halting sub-champions (12th transition = 1RZ; each re-verified with Stage 1 ONLY, no folding):\n");
  for(auto&h:champs){ Res v=run("verify",h.tab,false,0); printf("  raw=%-12llu marks=%-6llu  %s  verify:%s raw=%llu marks=%llu %s\n",h.raw,h.marks,h.tab.c_str(),v.v.c_str(),v.raw,v.marks,(v.v=="HALT"&&v.raw==h.raw&&v.marks==h.marks)?"EXACT":"(not confirmed)"); }
  printf("Top HOLDOUTs (u64-overflow first, then score = blocks*log2(raw)):\n"); filesystem::create_directories("outputs"); ofstream f("outputs/bb6_holdouts.txt");
  for(size_t i=0;i<holds.size();i++){ auto&h=holds[i]; f<<h.tab<<"\n";
    if(i<5)printf("  #%zu %s%s  blocks=%zu raw=%llu macro=%llu compression=%.1fx  stop=%s\n      sig: %s\n",i+1,h.ovf?"[OVERFLOW] ":"",h.tab.c_str(),h.blocks,h.raw,h.mac,(double)h.raw/h.mac,h.why.c_str(),h.sig.c_str()); }
  printf("exported %zu holdout tables to outputs/bb6_holdouts.txt\n",holds.size()); }
