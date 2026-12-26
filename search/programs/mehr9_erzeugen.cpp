// Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
// SPDX-License-Identifier: Apache-2.0
// Baeume der Stufe S fuer Mehr9*.lean.  Aufruf: mehr9_erzeugen LO HI K8 ORDNER   (LO=-1: Wurzelbaum)
// Punkte 0..8, Kante {i<j} hat Nummer j(j-1)/2+i.  Ausgabe je Muster: "maskeA maskeB hexbaum blaetter zitate"
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef array<u64,3> St;
int ix[9][9]; vector<pair<int,int>> P; vector<u64> SE; const u64 ALL=(1ull<<36)-1; u64 MX,MY,MW; int LO,HI,K;
#define pc __builtin_popcountll
struct Bits{ vector<bool> v; void put(u64 x,int n){for(int i=0;i<n;i++)v.push_back(x>>i&1);}
  string hex(){ auto w=v;w.push_back(1);while(w.size()%4)w.push_back(0);string s;for(size_t i=0;i<w.size();i+=4){int d=w[i]+2*w[i+1]+4*w[i+2]+8*w[i+3];s+="0123456789abcdef"[d];}reverse(s.begin(),s.end());size_t p=s.find_first_not_of('0');return "0x"+s.substr(p);} };
// kleinstes Blatt; 0 = lebt.  Bei out!=0 wird es geschrieben.
static int dead(u64 a,u64 b,u64 c,Bits*out=0){
  int z[6],n=0;bool viele=false; auto zc=[&](int code){if(out){out->put(2,3);out->put(code,3);}return 1;};
  if(pc(b&MX)>5)return zc(0); if(pc(a&MY)>5)return zc(1); if(pc(c&MW)>K)return zc(2); if(pc(c)>HI)return zc(3);
  if(LO&&pc(a|b)>36-LO){if(out)out->put(5,3);return 1;}
  u64 k=a|b; int bk=99,bs=0,bv=0;
  for(int i=0;i<84;i++)if(pc(a&SE[i])>5&&pc(b&SE[i])>5){z[n++]=i;if(n==6){viele=true;break;}}
  for(int s=0;s<(1<<n);s++){int q=__builtin_popcount(s);if(q>=bk||q>6)continue;u64 u=0;for(int i=0;i<n;i++)if(s>>i&1)u|=SE[z[i]];
    if(q+pc(c&~u)>5){bk=q;bs=s;bv=0;} else if(LO&&LO+q-pc(u&~k)>5){bk=q;bs=s;bv=1;}}
  if(bk>2){ if(LO){if(pc(b)>23-LO)return zc(6);if(pc(a)>23-LO)return zc(7);} if(pc(b|c)>23)return zc(4);if(pc(a|c)>23)return zc(5); }
  if(bk<99){ if(out){out->put(3,3);out->put(bk,3);out->put(bv,1);for(int i=0;i<n;i++)if(bs>>i&1)out->put(z[i],7);}return 2;}
  (void)viele;return 0;}
static double wert(u64 a,u64 b,u64 c){double w=0;for(u64 m:SE){int x=min(6,pc(a&m)),y=min(6,pc(b&m)),f=15-pc((a|b|c)&m);if(x+f<6||y+f<6)continue;w+=exp2(x+y-12.0);}
  int cc=max(pc(c),LO); return w+exp2(pc(b)+cc-23.)+exp2(pc(a)+cc-23.)+pc(c)+exp2(pc(b&MX)-5.)+exp2(pc(a&MY)-5.);}
// kanonische Form auf n Punkten samt Umbenennung: lab[i] = Punkt, der auf Platz i kommt
struct Kan{St s;array<int,9> lab;bool sw;};
static void kan1(int n,const St&s,Kan&best,bool&hat,bool sw){ int g[9][9];for(int e=0;e<n*(n-1)/2;e++){int v=s[0]>>e&1?0:s[1]>>e&1?1:2;g[P[e].first][P[e].second]=g[P[e].second][P[e].first]=v;}
  function<void(vector<int>)> geh=[&](vector<int> f){
    for(;;){ vector<vector<int>> k(n);for(int v=0;v<n;v++){for(int w=0;w<n;w++)if(w!=v)k[v].push_back(g[v][w]*100+f[w]);sort(k[v].begin(),k[v].end());k[v].insert(k[v].begin(),f[v]);}
      auto o=k;sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());set<int> sf(f.begin(),f.end());for(int v=0;v<n;v++)f[v]=lower_bound(o.begin(),o.end(),k[v])-o.begin(); if(o.size()==sf.size())break;}
    vector<int> cnt(n+1,0);for(int x:f)cnt[x]++;int t=-1;for(int x=0;x<n;x++)if(cnt[x]>1){t=x;break;}
    if(t<0){St r{0,0,0};for(int v=0;v<n;v++)for(int w=0;w<v;w++)r[g[v][w]]|=1ull<<ix[f[v]][f[w]];if(!hat||r<best.s){best.s=r;hat=true;best.sw=sw;for(int i=0;i<9;i++)best.lab[i]=i;for(int v=0;v<n;v++)best.lab[f[v]]=v;}return;}
    for(int v=0;v<n;v++)if(f[v]==t){auto h=f;for(int w=0;w<n;w++)h[w]=2*f[w]+((f[w]==t&&w!=v)?1:0);geh(h);} };
  geh(vector<int>(n,0));}
Kan kan(int n,const St&s){Kan k;bool hat=false;kan1(n,s,k,hat,false);kan1(n,{s[1],s[0],s[2]},k,hat,true);return k;}
long L=0,Z=0;
struct Knoten{int e;int art;St s;array<Knoten*,3> k;}; // art 0 innen 1 Blatt 2 Zitat
Knoten* geh(int n,St s,function<int(const St&)>&wahl,bool ende){
  Knoten*r=new Knoten;r->s=s;u64 a=s[0],b=s[1],c=s[2];
  if(dead(a,b,c)){r->art=1;L++;return r;}
  u64 al=(1ull<<(n*(n-1)/2))-1,f=al&~(a|b|c);if(!f){r->art=2;Z++;return r;}
  int be=-1; if(wahl)be=wahl(s); else {double bw=-1,g0=wert(a,b,c);
  for(int e=0;e<36;e++)if(f>>e&1){u64 z=1ull<<e;auto h=[&](u64 A,u64 B,u64 C){return dead(A,B,C)?0:exp(-(wert(A,B,C)-g0)*.5);};
    double w=1000-h(a|z,b,c)-h(a,b|z,c)-h(a,b,c|z);if(w>bw+1e-9){bw=w;be=e;}}}
  u64 z=1ull<<be;r->art=0;r->e=be;r->k={geh(n,{a|z,b,c},wahl,ende),geh(n,{a,b|z,c},wahl,ende),geh(n,{a,b,c|z},wahl,ende)};return r;}
void sammle(int n,Knoten*r,set<St>&S){if(r->art==0)for(auto k:r->k)sammle(n,k,S);else if(r->art==2)S.insert(kan(n,r->s).s);}
void schreib(int n,Knoten*r,map<St,int>&N,Bits&o,bool wurzel){
  if(r->art==0){o.put(1,3);o.put(r->e,6);for(auto k:r->k)schreib(n,k,N,o,wurzel);return;}
  if(r->art==1){dead(r->s[0],r->s[1],r->s[2],&o);return;}
  Kan k=kan(n,r->s);if(wurzel&&k.sw){k.lab[5]=6;k.lab[6]=5;} assert(N.count(k.s));o.put(4,3);o.put(k.sw,1);o.put(N[k.s],12);for(int i=0;i<9;i++)o.put(k.lab[i],4);}
int main(int argc,char**argv){ LO=atoi(argv[1]);HI=atoi(argv[2]);int K8=atoi(argv[3]);string D=argv[4];bool wurzel=LO<0;
  for(int j=1;j<9;j++)for(int i=0;i<j;i++){ix[i][j]=ix[j][i]=P.size();P.push_back({i,j});}
  auto in=[&](int m){u64 r=0;for(int e=0;e<36;e++)if(m>>P[e].first&1&&m>>P[e].second&1)r|=1ull<<e;return r;};
  for(int m=0;m<512;m++)if(__builtin_popcount(m)==6)SE.push_back(in(m));
  const u64 X=in(0x3f),Y=in(0x5f);const string name=wurzel?"w":to_string(LO);
  function<int(const St&)> keine; map<St,int> NF;vector<St> F;
  {MX=X;MY=Y;MW=in(0x7f);K=2;int l=LO,h=HI;LO=0;HI=5;function<int(const St&)> reihe=[&](const St&s){return __builtin_ctzll(~(s[0]|s[1]|s[2]));};
   auto w=geh(5,{0,0,0},reihe,false);set<St> S;sammle(5,w,S);for(auto&s:S){NF[s]=F.size();F.push_back(s);}
   if(wurzel){ofstream o(D+"/F_w.txt");for(auto&s:F)o<<s[0]<<" "<<s[1]<<" 0x0 0 0\n";
     // zwei Schritte: erst die ersten vier Kanten (Verweis auf Nummer in Tiefenfolge), dann der Rest
     ofstream p(D+"/W_w.txt"),q(D+"/V_w.txt");Bits v;int nr=0;function<void(Knoten*,int)> oben=[&](Knoten*r,int t){
       if(r->art==1){dead(r->s[0],r->s[1],r->s[2],&v);return;}
       if(t==4){v.put(4,3);v.put(0,1);v.put(nr++,12);for(int i=0;i<9;i++)v.put(i,4);Bits b;schreib(5,r,NF,b,true);function<array<long,2>(Knoten*)> z=[&](Knoten*r)->array<long,2>{if(r->art==1)return {1,0};if(r->art==2)return {0,1};array<long,2> x{0,0};for(auto k:r->k){auto y=z(k);x[0]+=y[0];x[1]+=y[1];}return x;};auto y=z(r);p<<r->s[0]<<" "<<r->s[1]<<" "<<b.hex()<<" "<<y[0]<<" "<<y[1]<<"\n";return;}
       v.put(1,3);v.put(r->e,6);for(auto k:r->k)oben(k,t+1);};oben(w,0);q<<"0 0 "<<v.hex()<<" 0 "<<nr<<"\n";
     fprintf(stderr,"Wurzel Blaetter %ld Zitate %ld Klassen %zu Anfaenge %d\n",L,Z,F.size(),nr);return 0;}
   LO=l;HI=h;L=Z=0;}
  auto stufe=[&](int n,vector<St>&V,const char*t,vector<St>&nach){vector<Knoten*> R;vector<pair<long,long>> lz;set<St> S;long L0=L,Z0=Z;for(auto&s:V){long l=L,z=Z;R.push_back(geh(n,s,keine,false));lz.push_back({L-l,Z-z});sammle(n,R.back(),S);}
    map<St,int> N;nach.clear();for(auto&s:S){N[s]=nach.size();nach.push_back(s);}
    ofstream o(D+"/"+t+"_"+name+".txt");for(size_t i=0;i<V.size();i++){Bits b;schreib(n,R[i],N,b,false);o<<V[i][0]<<" "<<V[i][1]<<" "<<b.hex()<<" "<<lz[i].first<<" "<<lz[i].second<<"\n";}
    fprintf(stderr,"%s %s: Muster %zu Blaetter %ld Zitate %ld Klassen %zu\n",name.c_str(),t,V.size(),L-L0,Z-Z0,nach.size());};
  vector<St> S7,S8,S9; stufe(7,F,"F",S7); MX=MY=0;MW=in(0xff);K=K8;stufe(8,S7,"S",S8); MW=0;K=0;stufe(9,S8,"A",S9);
  ofstream o(D+"/N_"+name+".txt");for(auto&s:S9)o<<s[0]<<" "<<s[1]<<" 0x0 0 0\n";
}
