// v2. Build: g++ -O3 -std=c++20 -o rle_engine rle_engine.cpp   Run: ./rle_engine
#include <bits/stdc++.h>
using namespace std; using u64=unsigned long long; using i128=__int128;
struct Blk{int s;u64 n;};  struct Tr{int w,d,nx;};          // d:0=L 1=R, nx:-1=HALT
constexpr u64 BASE=0x9E3779B97F4A7C15ULL; constexpr u64 MAX_MACRO=500000; constexpr double MAX_SEC=2.0;
static vector<u64> PW{1};
static u64 pw(size_t i){ while(PW.size()<=i)PW.push_back(PW.back()*BASE); return PW[i]; }
static u64 fmix(u64 s,u64 n){ u64 z=s*0xD6E8FEB86659FD93ULL+n+BASE; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
// RLE stack with O(1)-maintained prefix hashes (P=polynomial over (code,count), C=linear in counts, Y=block-kind signature).
// Block codes: 0/1 = RUN of n>=2 equal cells; 2/3 = ALT block: m>=1 alternating cells whose NEAREST cell is (code-2), i.e. a period-2 macro-block (01)^k / (10)^k.
// Canonical form: maximal runs of unit (count-1) cells are one ALT block, so alternating tails are ONE token instead of thousands of blocks.
struct St{ vector<Blk> v; vector<u64> P,C,Y; u64 cells=0;      // cells = total tape cells held (sum of counts)
  bool empty()const{return v.empty();} size_t size()const{return v.size();} Blk&back(){return v.back();}
  void fix(size_t i){ P[i]=(i?P[i-1]:0)*BASE+fmix(v[i].s,v[i].n); C[i]=(i?C[i-1]:0)+v[i].n*pw(i); Y[i]=(i?Y[i-1]:0)*BASE+v[i].s+1; }
  void rebuild(){ P.resize(v.size());C.resize(v.size());Y.resize(v.size()); cells=0; for(size_t i=0;i<v.size();i++){fix(i);cells+=v[i].n;} }
  void pb(Blk b){cells+=b.n; v.push_back(b);P.push_back(0);C.push_back(0);Y.push_back(0);fix(v.size()-1);}
  void setback(Blk b){cells+=b.n; cells-=v.back().n; v.back()=b;fix(v.size()-1);}
  void popb(){cells-=v.back().n; v.pop_back();P.pop_back();C.pop_back();Y.pop_back();}
  static int sym(const Blk&b){return b.s<2?b.s:b.s-2;}                 // nearest-cell symbol of a block
  int near()const{return v.empty()?0:sym(v.back());}
  u64 runlen()const{return v.back().s<2?v.back().n:1;}               // cells of the nearest symbol that are consecutive
  void popRun(){ if(v.back().s<2)popb(); else pop1(); }
  int pop1(){ if(v.empty())return 0; Blk b=v.back(); int c=sym(b);
    if(b.s<2){ if(b.n>=3)setback({b.s,b.n-1}); else {popb(); push1(b.s,false);} }   // RUN of 2 leaves one unit cell (merges into a neighbouring ALT)
    else if(b.n==1)popb(); else setback({5-b.s,b.n-1}); return c; }
  void push1(int c,bool disc=true){                                    // disc: blank tail onto an empty stack is implicit (old semantics)
    if(v.empty()){ if(c==0&&disc)return; pb({2+c,1}); return; }
    Blk t=v.back();
    if(t.s<2){ if(c==t.s)setback({t.s,t.n+1}); else pb({2+c,1}); }
    else { int a=t.s-2; if(c!=a)setback({2+c,t.n+1}); else { popb(); if(t.n>1)pb({2+(1-a),t.n-1}); pb({a,2}); } } }
  void pushRun(int c,u64 n){ if(n==1){push1(c);return;}
    if(v.empty()){ if(c==0)return; pb({c,n}); return; }
    Blk t=v.back();
    if(t.s<2){ if(t.s==c)setback({c,t.n+n}); else pb({c,n}); }
    else { int a=t.s-2; if(c==a){ popb(); if(t.n>1)pb({2+(1-a),t.n-1}); pb({c,n+1}); } else pb({c,n}); } }
  void pushAlt(int w1,int w2,u64 n){                                   // push n cells in order w1,w2,w1,w2,...; last written is nearest
    if(w1==w2){pushRun(w1,n);return;} if(n==1){push1(w1);return;}
    int last=(n&1)?w1:w2, e=w1;                                        // e = far-end (first written) cell
    if(v.empty()){ if(e==0){ n--; if(n==1){pb({2+last,1});return;} } pb({2+last,n}); return; }
    Blk t=v.back();
    if(t.s<2){ if(e==t.s){ setback({t.s,t.n+1}); pb({2+last,n-1}); } else pb({2+last,n}); }
    else { int b=t.s-2; if(e!=b) setback({2+last,n+t.n}); else { popb(); if(t.n>1)pb({2+(1-b),t.n-1}); pb({e,2}); pb({2+last,n-1}); } } }
  u64 pre(size_t k)const{return k?P[k-1]:0;}  u64 hs()const{return pre(v.size());}
  u64 hc()const{return v.empty()?0:C.back();} u64 hy()const{return v.empty()?0:Y.back();}
  u64 suf(size_t W)const{return hs()-pre(v.size()-W)*pw(W);} };  // hash of top W blocks in O(1)
// Orientation symmetry: the head cell lives in R. At a LEFT-frontier section the opposite stack is R, whose top cell is the (blank) head cell,
// whereas at a RIGHT-frontier section the head cell is not part of L. So for e==0 the section is recorded on R WITHOUT its head cell (restored afterwards);
// the head symbol is part of the section key. Frontier events are exact mirrors: right = nothing right of the head cell, left = nothing left of it.
static u64 vcells(const St&s,int e){ return e==1?s.cells:(s.empty()?0:s.cells-1); }
static size_t vsz(const St&s,int e){ if(e==1||s.empty())return s.size(); const Blk&t=s.v.back();            // block count of R after removing its head cell
  if(t.s>=2)return t.n==1?s.size()-1:s.size(); if(t.n>=3)return s.size(); return (s.size()>=2&&s.v[s.size()-2].s>=2)?s.size()-1:s.size(); }
struct HeadHold{ St&R; bool on; int hc=0; HeadHold(St&r,bool o):R(r),on(o){ if(on)hc=R.pop1(); } ~HeadHold(){ if(on)R.push1(hc,false); } };
static u64 ones(const St&s){ u64 m=0; for(auto&b:s.v) m+= b.s==1?b.n : b.s==2?b.n/2 : b.s==3?(b.n+1)/2 : 0; return m; }
// One lifted macro-step on tape (L,R; head cell = R's nearest cell). get(q,sym) -> const Tr* (nullptr = undefined transition).
// Lifts (a) self-loop sweeps over a RUN and (b) 2-cycle sweeps (q,a)->(q2,..)(q2,1-a)->(q,..) over a whole ALT block in O(1).
// Returns 0 ok, 1 blank sweep to the right (non-halting), 3 blank sweep to the left (non-halting), 2 undefined transition. dir = direction moved.
template<class G> static int macro_step(St&L,St&R,int&q,u64&raw,int&dir,G get){
  int s=R.near(); const Tr*tp=get(q,s); if(!tp)return 2; Tr t=*tp; if(t.w<0)t.w=s; dir=t.d;
  auto two=[&](int a)->const Tr*{ if(t.nx<0)return nullptr; const Tr*t2=get(t.nx,1-a); return (t2&&t2->w>=0&&t2->d==t.d&&t2->nx==q)?t2:nullptr; };
  if(t.d==1){
    if(!R.empty()&&R.back().s>=2){ if(const Tr*t2=two(s)){ u64 m=R.back().n; R.popb(); L.pushAlt(t.w,t2->w,m); raw+=m; if(m&1)q=t.nx; return 0; } }
    if(t.nx==q){ if(R.empty())return 1; u64 n=R.back().s<2?R.back().n:1; R.popRun(); L.pushRun(t.w,n); raw+=n; return 0; }
    raw++; R.pop1(); L.push1(t.w); q=t.nx; return 0; }
  if(!L.empty()&&L.back().s>=2&&L.near()==1-s){ if(const Tr*t2=two(s)){ u64 n=L.back().n+1; R.pop1(); L.popb(); R.pushAlt(t.w,t2->w,n); raw+=n; if(n&1)q=t.nx; R.push1(L.pop1()); return 0; } }
  if(t.nx==q){ if(L.empty()&&s==0)return 3; u64 n=1; R.pop1(); if(!L.empty()&&L.near()==s){ n+=L.runlen(); L.popRun(); } R.pushRun(t.w,n); R.push1(L.pop1()); raw+=n; return 0; }
  raw++; R.pop1(); R.push1(t.w); R.push1(L.pop1()); q=t.nx; return 0; }
constexpr int KTOP=16;
struct Ev{u64 raw,cnt,hf,hc,hy;size_t sz;unsigned pwm;vector<Blk> snap;size_t mi=0;u64 cells=0,mic=0;int nt=0;Blk top[KTOP];};   // top: nearest KTOP blocks (top-first)   // pwm bit g: window-periodic vs the event g same-key events back  // snap copied ONLY on structural match (fold needs exact d)
constexpr size_t GMAX=6;   // translated cyclers whose block pattern repeats every g<=GMAX same-key sections are caught
// Exact comparison of the first W cells (nearest first) of two stacks given as top-first block lists (RUN / ALT aware).
static bool eq_prefix(const Blk*a,int na,const Blk*b,int nb,u64 W){
  int i=0,j=0; u64 oa=0,ob=0;
  while(W>0){ if(i>=na||j>=nb)return false; const Blk&x=a[i],&y=b[j]; u64 ra=x.n-oa,rb=y.n-ob,c=min(ra,min(rb,W));
    bool ax=x.s>=2,ay=y.s>=2; int sx=ax?((x.s-2)^(oa&1)):x.s, sy=ay?((y.s-2)^(ob&1)):y.s;   // symbol of the next cell
    if(sx!=sy)return false; if(ax!=ay&&c>1)return false;
    if(ax==ay||c==1){ oa+=c; ob+=c; W-=c; if(oa==x.n){i++;oa=0;} if(ob==y.n){j++;ob=0;} } else return false; }
  return true; }
static void gettop(const St&s,Blk*t,int&n){ n=(int)min<size_t>(KTOP,s.size()); for(int i=0;i<n;i++)t[i]=s.v[s.size()-1-i]; }
static bool cellwin(const Ev&p,const Ev&c,const St&opp,u64 mc){          // window = cells the head could have read since the older section
  if(mc>p.cells)return false; u64 W=p.cells-mc+1; if(W>p.cells||W>c.cells)return false;
  u64 cp=0,cc=0; for(int i=0;i<p.nt;i++)cp+=p.top[i].n; for(int i=0;i<c.nt;i++)cc+=c.top[i].n;
  if(cp<W||cc<W)return false; return eq_prefix(p.top,p.nt,c.top,c.nt,W); }
// Records a Poincare-section event; window test against the last GMAX same-key events (gap g = block-pattern period in sections).
// mnk/mnc = min opposite-stack depth (blocks / cells) since the previous same-key event. True if a translated cycler is proven (two consecutive equal windows).
static bool push_event(vector<Ev>&A,const St&opp,Ev ev,size_t&mnk,u64&mnc){
  ev.mi=mnk; ev.mic=mnc; ev.cells=opp.cells; gettop(opp,ev.top,ev.nt); size_t n=A.size();
  for(size_t g=1;g<=GMAX&&g<=n;g++){ const Ev&p=A[n-g]; size_t m=ev.mi; u64 mc=ev.mic; for(size_t k=n-g+1;k<n;k++){m=min(m,A[k].mi);mc=min(mc,A[k].mic);}
    bool ok=false;
    if(m>=2&&p.sz>=m){ size_t W=p.sz-m+2; if(W<=p.sz&&W<=ev.sz&&p.hf-opp.pre(p.sz-W)*pw(W)==opp.suf(W))ok=true; }   // block-level (long windows)
    if(!ok&&cellwin(p,ev,opp,mc))ok=true;
    if(ok)ev.pwm|=1u<<g; }
  mnk=opp.size(); mnc=opp.cells; A.push_back(std::move(ev)); if(A.size()>2*GMAX+1)A.erase(A.begin());
  n=A.size(); for(size_t g=1;g<=GMAX;g++) if(n>=g+1&&(A[n-1].pwm>>g&1)&&(A[n-1-g].pwm>>g&1)) return true;
  return false; }
struct Res{string v;u64 raw=0,mac=0,marks=0,hash=0,ev=0,sm=0,ah=0,wh=0,fo=0;double ms=0;};
static vector<array<Tr,2>> parse(const string&t){ vector<array<Tr,2>> T; stringstream ss(t); string st;
  while(getline(ss,st,'_')){ array<Tr,2> a; for(int i=0;i<2;i++){ string c=st.substr(i*3,3);
    a[i]=(c=="---")?Tr{-1,1,-1}:Tr{c[0]-'0',c[1]=='R',c[2]=='Z'?-1:c[2]-'A'}; } T.push_back(a);} return T; }
// Trace format: legacy "sym:count" runs. ALT blocks with <=ALT_EXPAND cells are expanded back to unit runs (so ordinary machines trace exactly as before);
// longer ALT blocks stay one token with code 2/3 (= alternating run whose NEAREST cell is 0/1), i.e. a fixed-dimension (01)^k / (10)^k macro-block.
constexpr u64 ALT_EXPAND=4;
static string bl(const St&s){ if(s.empty())return "-"; string o; size_t m=min<size_t>(s.size(),64);
  for(size_t i=0;i<m;i++){ const Blk&b=s.v[i];
    if(b.s>=2&&b.n<=ALT_EXPAND){ for(u64 k=0;k<b.n;k++){ u64 idx=b.n-1-k; o+=to_string((idx&1)?1-(b.s-2):(b.s-2))+":1"+(k+1<b.n?",":""); } }
    else o+=to_string(b.s)+":"+to_string(b.n);
    if(i+1<m)o+=","; }
  if(s.size()>m)o+=",...+"+to_string(s.size()-m); return o; }
Res run(const string&name,const string&tab,bool fold,u64 K,u64 tcap=60){
  auto T=parse(tab); St S[2]; auto&L=S[0];auto&R=S[1];            // head cell = R.back(); bottom->top = far->near
  int q=0; Res r; u64 &raw=r.raw,&mac=r.mac; u64 cnt[2]={0,0}; vector<size_t> mn[2]={vector<size_t>(2*T.size(),0),vector<size_t>(2*T.size(),0)}; vector<u64> mnc[2]={vector<u64>(2*T.size(),0),vector<u64>(2*T.size(),0)};
  vector<vector<Ev>> H[2]; H[0].resize(2*T.size()); H[1].resize(2*T.size()); vector<string> tr;
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  for(;;){
    if(mac>=MAX_MACRO){r.v="TIMEOUT_UNKNOWN(macro budget)";break;}
    if((mac&1023)==0&&el()>MAX_SEC){r.v="TIMEOUT_UNKNOWN(2s wall)";break;}
    mac++; int dir=0; int rc=macro_step(L,R,q,raw,dir,[&](int qq,int ss)->const Tr*{return &T[qq][ss];});
    if(rc==1||rc==3){r.v=rc==1?"NONHALT_PROVEN(blank sweep R)":"NONHALT_PROVEN(blank sweep L)";break;}
    if(q<0){r.v="HALT";break;}
    for(int e=0;e<2;e++){ for(auto&m:mn[e]) m=min(m,vsz(S[1-e],e)); for(auto&m:mnc[e]) m=min(m,vcells(S[1-e],e)); }   // per-(side,state) min stack depth (blocks, cells)
    int e=(dir==1&&R.cells<=1)?1:(dir==0&&L.empty())?0:-1; if(e<0)continue;   // mirror-symmetric frontier events (head cell may be blank or a mark)
    // ---- Stage 2: Poincare section = head on blank frontier of side e; everything below is O(1) hash work
    int hs=R.near(), kq=q*2+hs; St&opp=S[1-e]; HeadHold hh(R,e==0&&!R.empty()); cnt[e]++; r.ev++;
    if(e==1&&cnt[1]<=tcap) tr.push_back(to_string(cnt[1])+"|R|"+string(1,'A'+q)+"|0|"+bl(L)+"|"+bl(R));
    Ev c{raw,cnt[e],opp.hs(),opp.hc(),opp.hy(),opp.size(),0,{}}; auto&A=H[e][kq];
    if(!A.empty()&&A.back().sz==c.sz&&A.back().hy==c.hy){ c.snap=opp.v; r.sm++; }          // structural match -> keep exact counts for fold
    if(push_event(A,opp,std::move(c),mn[e][kq],mnc[e][kq])){r.v="NONHALT_PROVEN(translated cycler, hash-compared)";break;}
    if(A.back().pwm)r.wh++;
    if(A.size()>=3&&fold&&(!K||e==1)){ Ev&a=A[A.size()-3],&b=A[A.size()-2],&cc=A[A.size()-1]; size_t N=cc.sz;
      if(a.sz==N&&b.sz==N&&a.hy==b.hy&&b.hy==cc.hy&&b.cnt-a.cnt==cc.cnt-b.cnt&&cc.hc-b.hc==b.hc-a.hc){ r.ah++;
        if(a.hf==b.hf&&b.hf==cc.hf){r.v="NONHALT_PROVEN(exact config recurrence, hash-compared)";break;}
        if(b.snap.size()==N&&cc.snap.size()==N){ vector<long long> d(N); u64 m=cc.cnt-b.cnt,J=UINT64_MAX;
          for(size_t i=0;i<N;i++){ d[i]=(long long)cc.snap[i].n-(long long)b.snap[i].n;
            if(d[i]<0) J=min(J,cc.snap[i].n<2?0:(cc.snap[i].n-2)/(u64)(-d[i])); }
          if(K&&e==1)J=min(J,(K-cnt[1])/m);
          if(J==UINT64_MAX){r.v="FOLD_NONHALT_CONJECTURED(affine, unproven)";break;}
          if(J>=1){ const i128 LIM=(i128)1<<62; bool ovf=false; vector<i128> nn(N);
            for(size_t i=0;i<N;i++){ nn[i]=(i128)opp.v[i].n+(i128)J*d[i]; if(nn[i]>LIM)ovf=true; }
            long long dt1=b.raw-a.raw,dt2=cc.raw-b.raw,D2=dt2-dt1;        // affine step-time recurrence
            i128 nr=(i128)raw+(i128)J*dt2+(i128)D2*((i128)J*(J+1)/2); if(nr>LIM)ovf=true;   // nr<0 = affine step-time model invalid -> fold REJECTED (not an overflow)
            if(ovf){r.v="OVERFLOW_UNKNOWN(u64 counts; fold result not representable)";break;}   // never wrap silently
            if(nr>=0){ for(size_t i=0;i<N;i++) opp.v[i].n=(u64)nn[i]; opp.rebuild();
              raw=(u64)nr; cnt[e]+=J*m; mac++; r.fo++; A.clear(); } } } } }
    if(K&&e==1&&cnt[1]>=K){ r.v=fold?"EVENT_LIMIT(folded)":"EVENT_LIMIT(unfolded)"; break; }
  }
  r.ms=el()*1000; u64 h=1469598103934665603ULL; auto mix=[&](u64 x){h=(h^x)*1099511628211ULL;}; mix(q);
  for(int i=0;i<2;i++){mix(99+i); r.marks+=ones(S[i]); u64 rs=9,rn=0; auto emit=[&](int c){ if(rn&&(int)rs==c)rn++; else { if(rn){mix(rs);mix(rn);} rs=c;rn=1;} };   // hash over maximal cell runs (representation-independent)
    for(auto&b:S[i].v){ if(b.s<2){ for(u64 k=0;k<b.n;k++)emit(b.s); } else { for(u64 k=0;k<b.n;k++){ u64 idx=b.n-1-k; emit(((idx&1)?1-(b.s-2):(b.s-2))); } } } if(rn){mix(rs);mix(rn);} } r.hash=h;
  if(r.v.rfind("TIMEOUT",0)==0||r.v.rfind("OVERFLOW",0)==0){ filesystem::create_directories("outputs/traces"); ofstream f("outputs/traces/trace_"+name+".txt");   // structured RLE state at consecutive right-side sections
    f<<"# event_idx|side|state|head_sym|left_blocks(sym:len,..)|right_blocks(sym:len,..)  machine="<<tab<<"\n"; for(auto&l:tr)f<<l<<"\n"; }
  return r; }
static void row(const string&n,const Res&r){ printf("%-30s| %-40s| raw=%-20llu| macro=%-8llu| ratio=%-12.1f| %8.2f ms| marks=%-5llu| cfg=%016llx\n",
  n.c_str(),r.v.c_str(),r.raw,r.mac,r.mac?(double)r.raw/r.mac:0.0,r.ms,r.marks,r.hash);
  printf("   stage2 stats: boundary_events=%llu struct_matches=%llu affine_hash_hits=%llu window_hits=%llu folds_applied=%llu\n",r.ev,r.sm,r.ah,r.wh,r.fo); }
#ifndef RLE_AS_LIB
int main(int argc,char**argv){
  if(argc>=5&&string(argv[1])=="--truth"){      // ./rle_engine --truth NAME TABLE K : folded vs unfolded at the K-th right-frontier section
    u64 K=stoull(argv[4]); Res u=run(string(argv[2])+"_u",argv[3],false,K), f=run(string(argv[2])+"_f",argv[3],true,K); row("unfolded",u); row("folded",f);
    printf("fold-vs-truth @K=%llu: raw %s, marks %s, config-hash %s\n",K,u.raw==f.raw?"EXACT":"MISMATCH",u.marks==f.marks?"EXACT":"MISMATCH",u.hash==f.hash?"EXACT":"MISMATCH"); return 0; }
  if(argc>=4&&string(argv[1])=="--one"){      // ./rle_engine --one NAME TABLE [tcap] [nofold]  -> row + trace_NAME.txt
    Res r=run(argv[2],argv[3],!(argc>=6&&string(argv[5])=="nofold"),0,argc>=5?stoull(argv[4]):30000); row(argv[2],r); return 0; }
  const string BB5="1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA", CYC="1RB1RZ_0LC1RZ_1RZ0RD_1RA1RZ", BOU="1LB1RA_1RC1LB_1LD1RC_1RA1LD";
  row("BB5 champion [S1 only]",run("bb5_s1",BB5,false,0));
  row("BB5 champion [S1+S2 fold on]",run("bb5_s12",BB5,true,0));
  row("Translated cycler (4st)",run("cycler",CYC,true,0));
  const u64 K=50000; Res u=run("bouncer_u",BOU,false,K); row("Bouncer 4st unfolded K=50000",u);
  Res f=run("bouncer_f",BOU,true,K); row("Bouncer 4st FOLDED K=50000",f);
  printf("fold-vs-truth @K=%llu: raw %s, marks %s, config-hash %s\n",K,u.raw==f.raw?"EXACT":"MISMATCH",u.marks==f.marks?"EXACT":"MISMATCH",u.hash==f.hash?"EXACT":"MISMATCH");
  row("Bouncer 4st FOLDED K=1e9",run("bouncer_big",BOU,true,1000000000ULL));
  row("Bouncer 4st S1 only (no K)",run("bouncer_s1",BOU,false,0));
  const string ANTI="1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA", ANTIU="1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_0RD0RA";
  row("Antihydra std [S1 only]",run("antihydra",ANTI,false,0,30000));
  row("Antihydra std [S1+S2 fold]",run("antihydra_f",ANTI,true,0));
  row("Antihydra user-table F0=0RD",run("antihydra_user",ANTIU,false,0,30000));
  const u64 KA=40000; Res au=run("anti_u",ANTI,false,KA); row("Antihydra unfolded K=40000",au);
  Res af=run("anti_fk",ANTI,true,KA); row("Antihydra FOLDED   K=40000",af);
  printf("antihydra fold-vs-truth @K=%llu: raw %s, marks %s, config-hash %s\n",KA,au.raw==af.raw?"EXACT":"MISMATCH",au.marks==af.marks?"EXACT":"MISMATCH",au.hash==af.hash?"EXACT":"MISMATCH"); }
#endif
