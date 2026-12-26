// Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
// SPDX-License-Identifier: Apache-2.0
// Widerlegung mit Zitaten: S={0..8} ohne C, x=9,y=10, xy=C. Aufruf siehe dritt_erzeugen.sh
#include <bits/stdc++.h>
#include <sys/resource.h>
using namespace std; typedef unsigned long long U; typedef bitset<330> Q;
static inline int pc(U x){return __builtin_popcountll(x);}
static const int M=11; static int pid[11][11],pa[55],pb_[55]; static vector<int> P4,P6,P9,P5; static vector<U> i4,i5,i6,i9; static vector<Q> q6,q9; static vector<vector<int>> qe(55),s9; static int qid[2048];
static U SP=0; // Paare in S
static U in(int T){U r=0;for(int k=0;k<55;k++)if((T>>pa[k]&1)&&(T>>pb_[k]&1))r|=1ull<<k;return r;}
static void init(){ int k=0; for(int j=1;j<M;j++)for(int i=0;i<j;i++){pid[i][j]=pid[j][i]=k;pa[k]=i;pb_[k]=j;if(j<9)SP|=1ull<<k;k++;}
 for(int s=0;s<2048;s++){int c=__builtin_popcount(s); if(c==4)qid[s]=P4.size(),P4.push_back(s),i4.push_back(in(s)); if(c==5)P5.push_back(s),i5.push_back(in(s)); if(c==6)P6.push_back(s),i6.push_back(in(s)); if(c==9)P9.push_back(s),i9.push_back(in(s));}
 q6.resize(462);q9.resize(55);s9.resize(55); for(int j=0;j<462;j++)for(int q=0;q<330;q++)if((P4[q]&P6[j])==P4[q])q6[j][q]=1;
 for(int e=0;e<55;e++)for(int q=0;q<330;q++)if(i4[q]>>e&1)qe[e].push_back(q);
 for(int n=0;n<55;n++){for(int j=0;j<462;j++)if((P6[j]&P9[n])==P6[j])s9[n].push_back(j); for(int q=0;q<330;q++)if((P4[q]&P9[n])==P4[q])q9[n][q]=1;} }
struct Sup{U a=0,b=0,c=0,n=0; Q qb,qc; void operator|=(const Sup&o){a|=o.a;b|=o.b;c|=o.c;n|=o.n;qb|=o.qb;qc|=o.qc;} int gr()const{return pc(a)+pc(b)+pc(c)+pc(n&~a&~b&~SP)+qb.count()+qc.count();} };
struct Z:Sup{ Q rein; void setA(int e){a|=1ull<<e;n|=1ull<<e; for(int q:qe[e])if((i4[q]&a)==i4[q])rein[q]=1;} void setB(int e){b|=1ull<<e;n|=1ull<<e;} void setC(int e){c|=1ull<<e;} };
struct Kn{ int art; int id=0; vector<int> d; array<unsigned char,11> pi; vector<int> kind; long bl=1; }; // art 0 W,1 fuenf,2 sechs,3 leer,4 exc,5 zitat, 10 ABC, 11 C/N, 12 A/B, 13 Vierer
static vector<Kn> K; static vector<Sup> KS;
static int neu(Kn k,const Sup&s){K.push_back(k);KS.push_back(s);return K.size()-1;}
static double c1=3,c2=0.2,wa=0.5,wb=0.7,pb=2,pc_=2;
static int mt[500]; static bool vis[500];
static int matching(const int*L,int n,const int*S,int m){ for(int j=0;j<m;j++)mt[j]=-1; int r=0;
 auto go=[&](auto&&g,int i)->bool{ for(int j=0;j<m;j++)if((L[i]&S[j])==L[i]&&!vis[j]){vis[j]=1; if(mt[j]<0||g(g,mt[j])){mt[j]=i;return true;}} return false;};
 for(int i=0;i<n;i++){memset(vis,0,m); if(go(go,i))r++;} return r; }
static int leaves_of(int x){for(;;)break;return 0;}
// Bewertung, 0 = Blatt vorhanden. fl: auch vertauschte Rollen
static bool tausch=true;
static bool exc(const Z&z,Sup*s=nullptr,vector<int>*d=nullptr){ for(int u=9;u<11;u++){ int w=19-u; U t=0; for(int i=0;i<9;i++)t|=1ull<<pid[i][u]; if((z.n&t)==t){ if(s){*s=Sup();s->n=t;*d={u};} return true;} 
   if(pc(z.c&t)==1&&pc(z.n&t)==8){ int e=__builtin_ctzll(z.c&t),si=pa[e]; bool g=z.n>>pid[si][w]&1; int zeuge=-1; if(!g)for(int i=0;i<9;i++)if(i!=si&&(z.c>>pid[i][w]&1)){g=true;zeuge=i;break;} if(!g)continue; int zw=-1; 
      for(int l=0;l<9;l++)if(l!=si&&(z.b>>pid[l][si]&1)){ bool ok=true; for(int i=0;i<9;i++)if(i!=l&&i!=si&&!(z.a>>pid[l][i]&1))ok=false; if(!ok)continue; for(int i=0;i<9;i++)if(i!=l&&i!=si&&(z.b>>pid[i][si]&1)){zw=i;break;} if(zw<0)continue;
        if(s){*s=Sup(); s->n=t&~(1ull<<e); s->c=1ull<<e; if(zeuge<0)s->n|=1ull<<pid[si][w]; else s->c|=1ull<<pid[zeuge][w]; s->b=1ull<<pid[l][si]|1ull<<pid[zw][si]; for(int i=0;i<9;i++)if(i!=l&&i!=si)s->a|=1ull<<pid[l][i]; *d={u,si,zeuge<0?si:zeuge,l,zw}; } return true; } } } return false; }
static bool nurS=false; static int NS=-1;
static double wert(const Z&z){ if(NS<0)for(int n=0;n<55;n++)if(P9[n]==511)NS=n;
 for(U x:i5)if(pc(z.b&x)>5||pc(z.c&x)>5)return 0;
 if(exc(z))return 0;
 static double X[500],Y[500]; static char F[500],G[500]; 
 for(int j=0;j<462;j++){ if(nurS&&P6[j]>511)continue; int a=pc(z.a&i6[j]),b=pc(z.b&i6[j]),c=pc(z.c&i6[j]); if((b>=6&&c>3)||(c>=6&&b>3))return 0; int u=15-a-b-c; int cq=(z.qc&q6[j]).count(); int bh=b+(z.qb&q6[j]).count(); F[j]=(a>=6&&bh>=6); G[j]=a>=6&&c+cq>=6; int na=max(0,6-a),nb=max(0,6-bh); X[j]=Y[j]=0; if(na>u)continue; int fq=(q6[j]&z.rein&~z.qb&~z.qc).count(); int frei=u-na+fq+(u>0?3:0); if(nb<=frei)X[j]=pow(wa,na)*pow(wb,nb)*((c||cq)?0.45:1); int nc=max(0,6-c-cq); bool stief=(j>=0)&&(z.n&i6[j])==i6[j]; if(nc<=(stief?fq:frei))Y[j]=pow(wa,na)*pow(wb,nc)*((b||(bh>b))?0.45:1); }
 double S=0; for(int n=0;n<55;n++){ if(nurS&&n!=NS)continue; int b=pc(z.b&i9[n]),c=pc(z.c&i9[n]); int bq=(z.qb&q9[n]).count(),cq=(z.qc&q9[n]).count(); int h=c+cq,g=b+bq;
  for(int f=0;f<2;f++){ if((f?h:g)<6)continue; const Sup&zz=z; U cc=f?zz.b:zz.c; const Q&qq=f?zz.qb:zz.qc; int L[60],k=0; if((f?g:h)>5)return 0; for(U x=cc&i9[n];x;x&=x-1){int e=__builtin_ctzll(x);L[k++]=1<<pa[e]|1<<pb_[e];} Q t=qq&q9[n]; for(int q=t._Find_first();q<330;q=t._Find_next(q))L[k++]=P4[q]; int T[84],m=0; for(int j:s9[n])if(f?G[j]:F[j])T[m++]=P6[j]; if(k+m>5&&k+m-matching(L,k,T,m)>5)return 0; }
  double P=0; for(int j:s9[n])P+=X[j]; double f=pow(c1,6-h)*exp(-c2*P)*(g<6?pow(pb,6-g):1); S+=1/(f*f); if(g<=5){ double P2=0; for(int j:s9[n])P2+=Y[j]; double f2=pow(c1,6-g)*exp(-c2*P2)*(h<6?pow(pc_,6-h):1); S+=1/(f2*f2);} }
 return 1/sqrt(S); }
static void pruefe(const Kn&k,const Sup&s){ if(k.art)return; int f=k.d[0],u=k.d[1]; U B=f?s.c:s.b,C=f?s.b:s.c; const Q&QB=f?s.qc:s.qb,&QC=f?s.qb:s.qc; auto qz=[&](const Q&q,int T){int n=0;for(int i=0;i<330;i++)if(q[i]&&(P4[i]&T)==P4[i])n++;return n;}; bool ok=pc(B&in(u))+qz(QB,u)>=6; int fr=0; for(size_t i=2;i<k.d.size();i++){int T=k.d[i]; if((T&u)!=T||pc(s.a&in(T))<6||pc(B&in(T))+qz(QB,T)<6)ok=false; for(size_t j=2;j<i;j++)if(k.d[j]==T)ok=false;} auto frei=[&](int m){ if((m&u)!=m)return false; for(size_t i=2;i<k.d.size();i++)if((m&k.d[i])==m)return false; return true;}; for(int e=0;e<55;e++)if((C>>e&1)&&frei(1<<pa[e]|1<<pb_[e]))fr++; for(int q=0;q<330;q++)if(QC[q]&&frei(P4[q]))fr++; if(fr+(int)k.d.size()-2<6)ok=false; if(!ok){for(size_t i=2;i<k.d.size();i++)fprintf(stderr,"T%x a%d b%d q%d;",k.d[i],pc(s.a&in(k.d[i])),pc(B&in(k.d[i])),qz(QB,k.d[i])); fprintf(stderr,"U b%d q%d FALSCHES BLATT f%d fr%d n%zu\n",pc(B&in(u)),qz(QB,u),f,fr,k.d.size()-2);exit(2);} }
// Blatt mit kleiner Stuetze
static int blatt(const Z&z){ Sup bs; Kn bk; int bg=1e9; auto nimm=[&](const Sup&s,Kn k){int g=s.gr(); if(g<bg){bg=g;bs=s;bk=k;}};
 for(int k=0;k<462;k++)for(int f=0;f<2;f++)if(pc((f?z.c:z.b)&i5[k])>5){Sup s; U x=(f?z.c:z.b)&i5[k],y=0; for(int i=0;i<6;i++,x&=x-1)y|=x&-x; (f?s.c:s.b)=y; Kn q;q.art=1;q.d={f,P5[k]}; nimm(s,q);}
 for(int j=0;j<462;j++)for(int f=0;f<2;f++)if(pc((f?z.c:z.b)&i6[j])>5&&pc((f?z.b:z.c)&i6[j])>3){Sup s; auto erst=[](U x,int n){U y=0; for(int i=0;i<n;i++,x&=x-1)y|=x&-x; return y;}; U g=erst((f?z.c:z.b)&i6[j],6),h=erst((f?z.b:z.c)&i6[j],4); if(f)s.c=g,s.b=h; else s.b=g,s.c=h; Kn q;q.art=2;q.d={f,P6[j]}; nimm(s,q);}
 {Sup s;vector<int>d; if(exc(z,&s,&d)){Kn q;q.art=d.size()==1?3:4;q.d=d;nimm(s,q);}}
 for(int n=0;n<55;n++)for(int f=0;f<2;f++){ U B=(f?z.c:z.b),C=(f?z.b:z.c); const Q&QB=f?z.qc:z.qb,&QC=f?z.qb:z.qc; if(pc(B&i9[n])+(int)(QB&q9[n]).count()<6)continue;
   vector<int> Li; for(U x=C&i9[n];x;x&=x-1)Li.push_back(__builtin_ctzll(x)); Q t=QC&q9[n]; for(int q=t._Find_first();q<330;q=t._Find_next(q))Li.push_back(100+q); vector<int> Tj; for(int j:s9[n])if(pc(z.a&i6[j])>=6&&pc(B&i6[j])+(int)(QB&q6[j]).count()>=6)Tj.push_back(j);
   vector<int> L,T; for(int i:Li)L.push_back(i<100?(1<<pa[i]|1<<pb_[i]):P4[i-100]); for(int j:Tj)T.push_back(P6[j]); if((int)(L.size()+T.size())<6)continue; if((int)(L.size()+T.size())-matching(L.data(),L.size(),T.data(),T.size())<6)continue;
   // Antiketten: gierig mit wenigen neuen Stuetzelementen, mehrere Starts
   for(int start=-1;start<(int)T.size()&&start<14;start++){ Sup s; vector<int> wl,wt; // gewaehlt
     auto kosten=[&](int jj,Sup&s2){ int j=Tj[jj]; s2=s; int need=6-pc(s2.a&i6[j]); for(U x=z.a&i6[j]&~s2.a;need>0;x&=x-1,need--)s2.a|=x&-x; U&sb=f?s2.c:s2.b; Q&sq=f?s2.qc:s2.qb; need=6-pc(sb&i6[j])-(int)(sq&q6[j]).count(); for(U x=B&i6[j]&~sb;x&&need>0;x&=x-1,need--)sb|=x&-x; Q r=QB&q6[j]&~sq; for(int q=r._Find_first();q<330&&need>0;q=r._Find_next(q),need--)sq[q]=1; return s2.gr()-s.gr(); };
     auto rest=[&](int zusatzL,int zusatzT){ // maximale Antikette unter Vorgabe
        vector<int> l,t2; vector<int> gl=wl,gt=wt; if(zusatzL>=0)gl.push_back(zusatzL); if(zusatzT>=0)gt.push_back(zusatzT);
        for(size_t i=0;i<L.size();i++){ if(count(gl.begin(),gl.end(),(int)i))continue; bool ok=true; for(int j:gt)if((L[i]&T[j])==L[i])ok=false; if(ok)l.push_back(L[i]);}
        for(size_t j=0;j<T.size();j++){ if(count(gt.begin(),gt.end(),(int)j))continue; bool ok=true; for(int i:gl)if((L[i]&T[j])==L[i])ok=false; if(ok)t2.push_back(T[j]);}
        return (int)(gl.size()+gt.size()+l.size()+t2.size())-matching(l.data(),l.size(),t2.data(),t2.size()); };
     bool ok=true; if(start>=0){ if(rest(-1,start)<6)continue; Sup s2; kosten(start,s2); s=s2; wt.push_back(start);} 
     while(ok&&wl.size()+wt.size()<6){ int bw=1e9,bi=-1; Sup b2; for(size_t i=0;i<L.size();i++){ if(count(wl.begin(),wl.end(),(int)i))continue; bool g=true; for(int j:wt)if((L[i]&T[j])==L[i])g=false; if(!g)continue; Sup s2=s; if(Li[i]<100)(f?s2.b:s2.c)|=1ull<<Li[i]; else (f?s2.qb:s2.qc)[Li[i]-100]=1; int w=s2.gr()-s.gr(); if(w<bw&&rest(i,-1)>=6){bw=w;bi=i;b2=s2;} }
       for(size_t j=0;j<T.size();j++){ if(count(wt.begin(),wt.end(),(int)j))continue; bool g=true; for(int i:wl)if((L[i]&T[j])==L[i])g=false; if(!g)continue; Sup s2; int w=kosten(j,s2); if(w<bw&&rest(-1,j)>=6){bw=w;bi=1000+j;b2=s2;} }
       if(bi<0){ok=false;break;} s=b2; if(bi>=1000)wt.push_back(bi-1000); else wl.push_back(bi); }
     if(!ok)continue; { U&sb=f?s.c:s.b; Q&sq=f?s.qc:s.qb; int need=6-pc(sb&i9[n])-(int)(sq&q9[n]).count(); for(U x=B&i9[n]&~sb;x&&need>0;x&=x-1,need--)sb|=x&-x; Q r=QB&q9[n]&~sq; for(int q=r._Find_first();q<330&&need>0;q=r._Find_next(q),need--)sq[q]=1; }
     Kn q;q.art=0;q.d={f,P9[n]}; for(int j:wt)q.d.push_back(T[j]); nimm(s,q); } }
 if(bg>=(int)1e9)return -1; pruefe(bk,bs); return neu(bk,bs); }
// Zitate
struct Ng{ unsigned char dg[11][6]; Sup s; int id; vector<int> ord; vector<array<int,3>> paar; vector<vector<array<int,2>>> nach; vector<vector<array<unsigned char,5>>> qn; int nqb,nqc; long bl; bool xyf; int na,nb,nc; };
static vector<Ng> NG; static int zitmin=3;
static void grade(const Sup&s,unsigned char d[11][6],bool ziel){ memset(d,0,66); for(int e=0;e<55;e++){ bool a=s.a>>e&1,b=s.b>>e&1,c=s.c>>e&1,n=(s.n>>e&1)&&!(SP>>e&1); for(int v:{pa[e],pb_[e]}){ d[v][0]+=a;d[v][1]+=b;d[v][2]+=c; d[v][3]+=n||(ziel&&(a||b)&&!(SP>>e&1)); } } for(int q=0;q<330;q++){bool x=s.qb[q],y=s.qc[q]; if(x||y)for(int i=0;i<11;i++)if(P4[q]>>i&1){d[i][4]+=x;d[i][5]+=y;}} }
static void merke(int id){ const Sup&s=KS[id]; Ng g; grade(s,g.dg,false); g.s=s;g.id=id;g.bl=K[id].bl; g.na=pc(s.a);g.nb=pc(s.b);g.nc=pc(s.c); int gr[11]={}; vector<array<int,3>> P; for(int e=0;e<55;e++){int t=(s.a>>e&1)?1:(s.b>>e&1)?2:(s.c>>e&1)?3:((s.n>>e&1)&&!(SP>>e&1))?4:0; if(t){P.push_back({pa[e],pb_[e],t});gr[pa[e]]+=t==4?1:t==1?2:4;gr[pb_[e]]+=t==4?1:t==1?2:4;}}
 vector<array<int,2>> V; for(int f=0;f<2;f++){const Q&q=f?s.qc:s.qb; for(int k=q._Find_first();k<330;k=q._Find_next(k)){V.push_back({P4[k],f});for(int i=0;i<11;i++)if(P4[k]>>i&1)gr[i]+=2;}}
 // Reihenfolge: x,y zuerst falls benutzt, dann verbundene Punkte
 vector<int> rem; for(int i=0;i<11;i++)if(gr[i])rem.push_back(i); vector<char> dr(11,0); while(!rem.empty()){ int bi=0;double bw=-1; for(size_t k=0;k<rem.size();k++){ int v=rem[k]; double w=gr[v]*0.01; if(v>8)w+=1000; for(auto&p:P){ if(p[0]==v&&dr[p[1]]||p[1]==v&&dr[p[0]])w+=p[2]==1?2:p[2]==4?1:6; } if(w>bw){bw=w;bi=k;} } int v=rem[bi]; rem.erase(rem.begin()+bi); dr[v]=1; g.ord.push_back(v); }
 int pos[11]; for(size_t k=0;k<g.ord.size();k++)pos[g.ord[k]]=k; g.nach.resize(g.ord.size());g.qn.resize(g.ord.size()); for(auto&p:P){int a=p[0],b=p[1]; if(pos[a]>pos[b])swap(a,b); g.nach[pos[b]].push_back({a,p[2]});} for(auto&v:V){int m=0; for(int i=0;i<11;i++)if(v[0]>>i&1)m=max(m,pos[i]); array<unsigned char,5> w; int c=0; for(int i=0;i<11;i++)if(v[0]>>i&1)w[c++]=i; w[4]=v[1]; g.qn[m].push_back(w);} g.nqb=s.qb.count();g.nqc=s.qc.count(); NG.push_back(move(g)); }
static long emb,schm=600; static unsigned char QT[2048]; static int zqb,zqc; static unsigned char ZD[11][6];
static bool passt(const Ng&g,const Z&z,const unsigned char (*ty)[11],int na,int nb,int nc,array<unsigned char,11>&pi){ if(g.nb>nb||g.nc>nc||g.na>na||g.nqb>zqb||g.nqc>zqc)return false; unsigned dom[11]; for(int v:g.ord){ unsigned m=0; for(int w=v>8?9:0;w<(v>8?11:9);w++){ bool k=true; for(int i=0;i<6;i++)if(g.dg[v][i]>ZD[w][i]){k=false;break;} if(k)m|=1u<<w; } if(!m)return false; dom[v]=m; } int im[11]; unsigned used=0; int n=g.ord.size(); long sch=0; auto rec=[&](auto&&r,int k)->bool{ if(k==n)return true; if(++sch>schm)return false; int v=g.ord[k]; int lo=v>8?9:0,hi=v>8?11:9; for(int w=lo;w<hi;w++){ if((used>>w&1)||!(dom[v]>>w&1))continue; bool ok=true; for(auto&c:g.nach[k]){ int t=ty[im[c[0]]][w]; if(!(t==c[1]||(c[1]==4&&(t==1||t==2)))){ok=false;break;} } if(!ok)continue; im[v]=w; for(auto&q:g.qn[k]){int m=1<<im[q[0]]|1<<im[q[1]]|1<<im[q[2]]|1<<im[q[3]]; if(!(QT[m]>>q[4]&1)){ok=false;break;}} if(!ok)continue; used|=1u<<w; if(r(r,k+1))return true; used&=~(1u<<w);} return false; };
 emb++; if(!rec(rec,0))return false; bool da[11]={}; for(int i=0;i<11;i++)pi[i]=255; for(int v:g.ord)pi[v]=im[v],da[im[v]]=1; for(int i=0;i<11;i++)if(pi[i]==255){ for(int w=i>8?9:0;w<(i>8?11:9);w++)if(!da[w]){pi[i]=w;da[w]=1;break;} } return true; }
static int zitat(const Z&z){ unsigned char ty[11][11]={}; for(int e=0;e<55;e++){int t=(z.a>>e&1)?1:(z.b>>e&1)?2:(z.c>>e&1)?3:(z.n>>e&1)?4:0; ty[pa[e]][pb_[e]]=ty[pb_[e]][pa[e]]=t;} int na=pc(z.a),nb=pc(z.b),nc=pc(z.c); array<unsigned char,11> pi; grade(z,ZD,true); zqb=zqc=0; for(int q=0;q<330;q++){int t=z.qb[q]|z.qc[q]<<1;QT[P4[q]]=t;zqb+=t&1;zqc+=t>>1;}
 for(int i=NG.size()-1;i>=0;i--){ if(passt(NG[i],z,ty,na,nb,nc,pi)){ Kn k;k.art=5;k.id=NG[i].id;k.pi=pi; const Sup&s=NG[i].s; Sup t; auto mp=[&](U x){U r=0;for(;x;x&=x-1){int e=__builtin_ctzll(x);r|=1ull<<pid[pi[pa[e]]][pi[pb_[e]]];}return r;}; t.a=mp(s.a);t.b=mp(s.b);t.c=mp(s.c);t.n=mp(s.n&~SP); auto mq=[&](const Q&q){Q r;for(int k=q._Find_first();k<330;k=q._Find_next(k)){int m=0;for(int j=0;j<11;j++)if(P4[k]>>j&1)m|=1<<pi[j];r[qid[m]]=1;}return r;}; t.qb=mq(s.qb);t.qc=mq(s.qc); return neu(k,t);} } return -1; }
static long knoten=0,budget=1L<<60; static bool ueber=false;
static int spunkte(const Z&z){ // Anzahl vollstaendig gefaerbter Anfangspunkte von S
 int k=1; for(;k<9;k++){bool ok=true;for(int i=0;i<k;i++)if(!((z.a|z.b)>>pid[i][k]&1))ok=false; if(!ok)break;} return k; }
static int lauf(const Z&z,int tiefe,bool frei); 
static int zweig(const Z&z,int art,int o,int tiefe,bool frei){ // baut Verzweigung mit Rueckwaertssprung
 Kn k; Sup s; vector<int> ks; auto kind=[&](Z y){ return lauf(y,tiefe+1,frei); }; U bit=o<100?1ull<<o:0;
 if(art==13){ Z y=z; y.qb[o-100]=1; int a=kind(y); if(a<0)return -1; if(!KS[a].qb[o-100])return a; y=z;y.qc[o-100]=1; int b=kind(y); if(b<0)return -1; if(!KS[b].qc[o-100])return b; s=KS[a];s.qb[o-100]=0;Sup s2=KS[b];s2.qc[o-100]=0;s|=s2;s.a|=i4[o-100];k.art=13;k.d={P4[o-100]};k.kind={a,b};k.bl=K[a].bl+K[b].bl;return neu(k,s); }
 int c=-1; if(art==10){ Z y=z;y.setC(o); c=kind(y); if(c<0)return -1; if(!(KS[c].c&bit))return c; }
 Z y=z; y.setA(o); int a=kind(y); if(a<0)return -1; bool na=!(KS[a].a&bit); if(na&&(!(KS[a].n&bit)||art==12))return a; // A nicht gebraucht (N ist bei art 12 schon bekannt)
 int ab; Sup sab; 
 if(na){ sab=KS[a];sab.n&=~bit; Sup sc=KS[c]; sc.c&=~bit; sab|=sc; k.art=11;k.d={o};k.kind={c,a};k.bl=K[c].bl+K[a].bl; return neu(k,sab);} 
 y=z;y.setB(o); int b=kind(y); if(b<0)return -1; bool nb=!(KS[b].b&bit); if(nb&&(!(KS[b].n&bit)||art==12))return b;
 if(nb){ sab=KS[b];sab.n&=~bit; Sup sc=KS[c]; sc.c&=~bit; sab|=sc; k.art=11;k.d={o};k.kind={c,b};k.bl=K[c].bl+K[b].bl; return neu(k,sab);} 
 s=KS[a];s.a&=~bit;s.n&=~bit; Sup s2=KS[b];s2.b&=~bit;s2.n&=~bit;s|=s2; if(art==12){ s.n|=bit; k.art=12;k.d={o};k.kind={a,b};k.bl=K[a].bl+K[b].bl;} else {Sup sc=KS[c];sc.c&=~bit;s|=sc;k.art=10;k.d={o};k.kind={c,a,b};k.bl=K[a].bl+K[b].bl+K[c].bl;} return neu(k,s); }
static long versuch7=40,versuch8=60,versuch9=3000,statS=0;
static int lauf(const Z&z,int tiefe,bool frei){ knoten++; if(getenv("SPUR")&&!frei){ fprintf(stderr,"%ld t%d sp%d a%d b%d NG%zu\n",knoten,tiefe,spunkte(z),pc(z.a),pc(z.b),NG.size()); } if(knoten>budget){ueber=true;return -1;}
 if(wert(z)<=0){int b=blatt(z); if(b<0){fprintf(stderr,"Blatt?\n");exit(1);} return b;}
 int zi=zitat(z); if(zi>=0)return zi;
 int r=-1; int sp=spunkte(z);
 if(sp<9&&!frei){ if((sp==7||sp==8)&&__builtin_popcountll((z.a|z.b)&SP)==sp*(sp-1)/2){ long alt=budget; size_t kn=K.size(),ng=NG.size(); budget=min(alt,knoten+(sp==7?versuch7:versuch8)); nurS=true; r=lauf(z,tiefe,true); nurS=false; budget=alt; if(r<0){ if(ueber&&knoten>alt)return -1; ueber=false; K.resize(kn);KS.resize(kn);NG.resize(ng);} else return r; }
 
  int o=-1; for(int i=0;i<sp;i++)if(!((z.a|z.b)>>pid[i][sp]&1)){o=pid[i][sp];break;} r=zweig(z,12,o,tiefe,frei); }
 else if(sp==9&&!nurS&&!frei){ long alt=budget; size_t kn=K.size(),ng=NG.size(); nurS=true; budget=min(alt,knoten+versuch9); r=lauf(z,tiefe,true); nurS=false; budget=alt; if(r<0){ if(ueber&&knoten>alt)return -1; ueber=false; K.resize(kn);KS.resize(kn);NG.resize(ng); statS++; r=lauf(z,tiefe,true); if(getenv("SPUR"))fprintf(stderr,"voll %s -> %ld Knoten %ld NG %zu\n",r<0?"ABBRUCH":"ok",r<0?0:K[r].bl,knoten,NG.size()); } if(r>=0&&K[r].art==5)return r; return r; }
 else { double bs=1e300; int bi=-1; auto pruef=[&](int id,initializer_list<Z> ys){ double s=0; for(auto&y:ys){ double w=wert(y); s+=w; if(s>=bs)return; } bs=s;bi=id; };
  U off=((1ull<<55)-1)&~(z.a|z.b|z.c); for(U x=off;x;x&=x-1){ int e=__builtin_ctzll(x); if(nurS&&!(SP>>e&1))continue; if(sp<9&&(SP>>e&1)&&pb_[e]>=sp)continue; Z y1=z,y2=z,y3=z; y1.setA(e);y2.setB(e);y3.setC(e); if(z.n>>e&1)pruef(e,{y1,y2}); else pruef(e,{y3,y1,y2}); }
  Q fr=z.rein&~z.qb&~z.qc; for(int q=fr._Find_first();q<330;q=fr._Find_next(q)){ if(nurS&&P4[q]>511)continue; Z y1=z,y2=z; y1.qb[q]=1;y2.qc[q]=1; pruef(100+q,{y1,y2}); }
  if(bi<0){ if(sp<9||nurS)return -1; printf("OFFEN\n"); for(int e=0;e<55;e++)printf("%c",(z.a>>e&1)?'A':(z.b>>e&1)?'B':(z.c>>e&1)?'C':'?'); puts(""); ueber=true; budget=0; return -1;} r=zweig(z,bi>=100?13:(z.n>>bi&1)?12:10,bi,tiefe,frei); }
 if(r>=0&&K[r].art>=10&&K[r].bl>=zitmin&&(NG.empty()||NG.back().id!=r)) merke(r); return r; }
static void groesse(int r){ if(r<0)return; set<int> ges; vector<int> st={r}; map<int,int> h; while(!st.empty()){int x=st.back();st.pop_back(); if(!ges.insert(x).second)continue; h[K[x].art]++; if(K[x].art==5)st.push_back(K[x].id); for(int y:K[x].kind)st.push_back(y);} printf("   DAG: Knoten %zu",ges.size()); for(auto[a,b]:h)printf(" %d:%d",a,b); puts(""); fflush(stdout);}
static void zeige(int r){ const Sup&s=KS[r]; printf("art %d d",K[r].art); for(int x:K[r].d)printf(" %x",x); printf("\n"); auto e=[&](const char*n,U x){printf(" %s",n);for(;x;x&=x-1){int k=__builtin_ctzll(x);printf(" %x%x",pa[k],pb_[k]);}}; e("A",s.a);e("B",s.b);e("C",s.c);e("N",s.n&~SP); printf(" qb");for(int q=0;q<330;q++)if(s.qb[q])printf(" %x",P4[q]); printf(" qc");for(int q=0;q<330;q++)if(s.qc[q])printf(" %x",P4[q]); puts("");}

// Einordnung der C-freien Neuner: Typen je Punktzahl
struct Gr{int k; U b;};
static bool iso(const Gr&g,const Gr&h,int*pi){ int k=g.k; int dg[9]={},dh[9]={}; for(int j=0;j<k;j++)for(int i=0;i<j;i++){if(g.b>>pid[i][j]&1)dg[i]++,dg[j]++; if(h.b>>pid[i][j]&1)dh[i]++,dh[j]++;} int a[9],b[9];copy(dg,dg+k,a);copy(dh,dh+k,b);sort(a,a+k);sort(b,b+k);if(!equal(a,a+k,b))return false; int im[9]; unsigned us=0; auto rec=[&](auto&&r,int v)->bool{ if(v==k)return true; for(int w=0;w<k;w++)if(!(us>>w&1)&&dg[v]==dh[w]){bool ok=true;for(int u=0;u<v;u++)if((g.b>>pid[u][v]&1)!=(h.b>>pid[im[u]][w]&1)){ok=false;break;} if(!ok)continue; im[v]=w;us|=1u<<w; if(r(r,v+1))return true; us&=~(1u<<w);} return false;}; if(!rec(rec,0))return false; for(int i=0;i<k;i++)pi[i]=im[i]; return true;}

static Z start(int k,U b){ Z z; z.n=SP; z.setC(pid[9][10]); for(int j=1;j<k;j++)for(int i=0;i<j;i++)if(b>>pid[i][j]&1)z.setB(pid[i][j]); else z.setA(pid[i][j]); return z; }
static long spBl=0,spFehl=0;
static int spalte(const Z&z,int i,int k){ // Punkt k-1 an die Punkte i.. anschliessen
 if(wert(z)<=0){ spBl++; return blatt(z);} int zi=zitat(z); if(zi>=0){spBl++; return zi;}
 if(i==k-1){ nurS=true; budget=knoten+200000; ueber=false; int r=lauf(z,0,true); nurS=false; if(r<0){printf("FEHLT k=%d\n",k);exit(3);} spFehl++; if(NG.empty()||NG.back().id!=r)merke(r); return r; }
 int o=pid[i][k-1]; Kn kn; Z y=z; y.setA(o); int a=spalte(y,i+1,k); U bit=1ull<<o; if(!(KS[a].a&bit))return a; y=z; y.setB(o); int b=spalte(y,i+1,k); if(!(KS[b].b&bit))return b;
 Sup s=KS[a]; s.a&=~bit; Sup t=KS[b]; t.b&=~bit; s|=t; s.n|=bit; kn.art=12; kn.d={o}; kn.kind={a,b}; kn.bl=K[a].bl+K[b].bl; return neu(kn,s); }
int main(int n,char**v){ init(); schm=1000; zitmin=1; long G=20000; int zb=4; int kmin=7; string aus="baum.txt"; int frisch=1; for(int i=1;i<n;i++){string s=v[i];auto k=s.find('=');string a=s.substr(0,k),b=s.substr(k+1); if(a=="G")G=stol(b); if(a=="zit")zitmin=stoi(b); if(a=="zb")zb=stoi(b); if(a=="frisch")frisch=stoi(b); if(a=="aus")aus=b; if(a=="k")kmin=stoi(b); if(a=="c1")c1=stod(b); if(a=="c2")c2=stod(b);}
 vector<vector<Gr>> Tk(10); Tk[1]={{1,0}}; auto t0=clock(); auto zt=[&]{return (clock()-t0)/1e6;};
 for(int k=2;k<=9;k++){ nurS=true; vector<Gr> N,R; long bl=0; for(auto&g:Tk[k-1])for(int m=0;m<1<<(k-1);m++){ if(__builtin_popcount(m)>2)continue; Gr h{k,g.b}; for(int i=0;i<k-1;i++)if(m>>i&1)h.b|=1ull<<pid[i][k-1]; bool f=false; for(U x:i5)if(pc(h.b&x)>5)f=true; if(f)continue; int pi[9]; bool q=false; for(auto&t:N)if(iso(h,t,pi)){q=true;break;} if(!q)for(auto&t:R)if(iso(h,t,pi)){q=true;break;} if(q)continue;
   Z z=start(k,h.b); budget=knoten+(k<kmin?0:G); ueber=false; size_t kn=K.size(),ng=NG.size(); int r=k<kmin?-1:lauf(z,0,true); if(r<0){ if(ueber&&k>=kmin)printf("Budget k=%d\n",k); K.resize(kn);KS.resize(kn);NG.resize(ng); N.push_back(h);} else { R.push_back(h); bl+=K[r].bl; if(K[r].art!=5&&(NG.empty()||NG.back().id!=r))merke(r); } }
  printf("k=%d Typen %zu widerlegt %zu Bl %ld Merk %zu %.0fs\n",k,N.size(),R.size(),bl,NG.size(),zt()); fflush(stdout); Tk[k]=N; }
 nurS=false; zitmin=zb; vector<Ng> alt=NG; if(frisch)NG.clear(); for(auto&t:Tk[9]){ Z z=start(9,t.b); budget=1L<<60; ueber=false; long bv=0; int r=lauf(z,0,true); if(r<0){puts("ABBRUCH");exit(4);} bv=K[r].bl; if(NG.back().id!=r&&K[r].art!=5)merke(r); printf(" S b%d Bl %ld Merk %zu %.0fs\n",pc(t.b),bv,NG.size(),zt()); fflush(stdout); }
 if(frisch)NG.insert(NG.begin(),alt.begin(),alt.end()); int w=-1; for(int k=8;k>=1;k--){ spBl=spFehl=0; for(auto&t:Tk[k]){ Z z=start(k,t.b); w=zitat(z); if(w>=0&&k>1)continue; w=spalte(z,0,k+1); if(K[w].art!=5)merke(w); } printf("ab k=%d Spaltenblaetter %ld neu %ld Merk %zu %.0fs\n",k,spBl,spFehl,NG.size(),zt()); fflush(stdout); }
 groesse(w); zeige(w);
 // Ausgabe: erreichbare Merksaetze aufsteigend, Wurzel zuletzt
 set<int> Me={w}; vector<int> offen={w}; while(!offen.empty()){ int x=offen.back(); offen.pop_back(); vector<int> st={x}; while(!st.empty()){ int y=st.back(); st.pop_back(); if(K[y].art==5){ if(Me.insert(K[y].id).second)offen.push_back(K[y].id);} for(int c:K[y].kind)st.push_back(c);} }
 map<int,int> nr; for(int x:Me)nr.insert({x,(int)nr.size()}); map<int,int> hist; long nW=0,nT=0;
 FILE*o=fopen(aus.c_str(),"w"); int idx9[2048]={},idx6[2048]={},idx5[2048]={},idx4[2048]={}; for(size_t i=0;i<P9.size();i++)idx9[P9[i]]=i; for(size_t i=0;i<P6.size();i++)idx6[P6[i]]=i; for(size_t i=0;i<P5.size();i++)idx5[P5[i]]=i; for(size_t i=0;i<P4.size();i++)idx4[P4[i]]=i;
 for(int x:Me){ const Sup&s=KS[x]; U c=s.c&~(1ull<<pid[9][10]),nn=s.n&~SP; fprintf(o,"P %d %d %d %d %zu %zu",pc(s.a),pc(s.b),pc(c),pc(nn),s.qb.count(),s.qc.count()); for(U m:{s.a,s.b,c,nn})for(U y=m;y;y&=y-1){int e=__builtin_ctzll(y);fprintf(o," %d",pa[e]+11*pb_[e]);} for(int f=0;f<2;f++)for(int q=0;q<330;q++)if((f?s.qc:s.qb)[q]){int v=0,m=1;for(int i=0;i<11;i++)if(P4[q]>>i&1){v+=i*m;m*=11;} fprintf(o," %d",v);} fprintf(o,"\nT");
  auto rec=[&](auto&&r,int y)->void{ const Kn&k=K[y]; auto b=[&](int n,long v){fprintf(o," %d:%ld",n,v);}; if(y!=x&&Me.count(y)){ hist[5]++; b(3,7);b(15,nr[y]);for(int i=0;i<11;i++)b(4,i);return;} hist[k.art]++; switch(k.art){
   case 0: b(3,5);b(1,k.d[0]);b(6,idx9[k.d[1]]);b(3,k.d.size()-2);for(size_t i=2;i<k.d.size();i++)b(9,idx6[k.d[i]]);nW++;nT+=k.d.size()-2;break;
   case 1: b(3,6);b(2,0);b(1,k.d[0]);b(9,idx5[k.d[1]]);break; case 2: b(3,6);b(2,1);b(1,k.d[0]);b(9,idx6[k.d[1]]);break;
   case 3: b(3,6);b(2,2);b(1,k.d[0]-9);break; case 4: b(3,6);b(2,3);b(1,k.d[0]-9);b(4,k.d[1]);b(4,k.d[2]);b(4,k.d[3]);b(4,k.d[4]);break;
   case 5: b(3,7);b(15,nr[k.id]);for(int i=0;i<11;i++)b(4,k.pi[i]);break;
   case 10: b(3,2);b(6,k.d[0]);break; case 11: b(3,3);b(6,k.d[0]);break; case 12: b(3,1);b(6,k.d[0]);break; case 13: b(3,4);b(9,idx4[k.d[0]]);break; default: exit(9);} for(int c:k.kind)r(r,c); };
  rec(rec,x); fprintf(o,"\n"); } fclose(o);
 printf("Muster %zu Sechser je W %.2f:",Me.size(),(double)nT/nW); for(auto[a,b]:hist)printf(" %d:%d",a,b); puts(""); }
