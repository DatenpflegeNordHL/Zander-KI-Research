// Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
// SPDX-License-Identifier: Apache-2.0
// Baeume zu festem C-Graphen: "a_T<=5 ist unmoeglich", wenn die Sechser in p mindestens 6 A-Paare haben.
// Eingabe je Zeile: Nummer maskeG(hex) maskeP(3 hex: 0..31,32..63,64..83) T.   Aufruf: mehr9_graph ORDNER < schritte
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int ix[9][9]; vector<pair<int,int>> P; vector<u64> SE; vector<int> SM; const u64 ALL=(1ull<<36)-1;
#define pc __builtin_popcountll
struct Bits{ vector<bool> v; void put(u64 x,int n){for(int i=0;i<n;i++)v.push_back(x>>i&1);}
  string hex(){ auto w=v;w.push_back(1);while(w.size()%4)w.push_back(0);string s;for(size_t i=0;i<w.size();i+=4){int d=w[i]+2*w[i+1]+4*w[i+2]+8*w[i+3];s+="0123456789abcdef"[d];}reverse(s.begin(),s.end());size_t p=s.find_first_not_of('0');return "0x"+s.substr(p);} };
u64 C,MY; int cc; bool p[84]; int cT[84];
static int dead(u64 a,u64 b,Bits*o=0){ auto z2=[&](int i){if(o){o->put(2,3);o->put(i,2);}return 1;};
  if(pc(a&MY)>5)return z2(2);
  int z[6],n=0,kon=-1; for(int i=0;i<84;i++){int y=pc(b&SE[i]);if(p[i]&&y+cT[i]>9&&kon<0)kon=i;}
  if(kon>=0){if(o){o->put(4,3);o->put(kon,7);}return 1;}
  for(int i=0;i<84&&n<6;i++)if(pc(b&SE[i])>5&&(p[i]||pc(a&SE[i])>5))z[n++]=i;
  int bk=99,bs=0;for(int s=1;s<(1<<n);s++){int q=__builtin_popcount(s);if(q>=bk)continue;u64 u=0;for(int i=0;i<n;i++)if(s>>i&1)u|=SE[z[i]];if(q+pc(C&~u)>5){bk=q;bs=s;}}
  if(bk>2){if(pc(b)+cc>23)return z2(0);if(pc(a)+cc>23)return z2(1);}
  if(bk<99){if(o){o->put(3,3);o->put(bk,3);for(int i=0;i<n;i++)if(bs>>i&1)o->put(z[i],7);}return 1;}
  return 0;}
static double wert(u64 a,u64 b){double w=0;for(int i=0;i<84;i++){u64 m=SE[i];int x=pc(a&m),y=pc(b&m),f=15-cT[i]-x-y;x=min(x,6);y=min(6,y);if(p[i]){x=6;w+=exp2(y+cT[i]-10.0);} if(y+f<6||x+f<6)continue;w+=.3*exp2(x+y-12.0);} return w+.3*exp2(pc(a)+cc-23.)+.3*exp2(pc(b)+cc-23.)+exp2(pc(a&MY)-5.);}
struct Kn{int e;u64 a,b;long n;Kn*l,*r;};
Kn* geh(u64 a,u64 b){ Kn*k=new Kn{-1,a,b,1,0,0};if(dead(a,b))return k;u64 f=ALL&~(a|b|C);assert(f);
  int be=-1;double bw=-1,g0=wert(a,b);
  for(int e=0;e<36;e++)if(f>>e&1){u64 z=1ull<<e;double x=dead(a|z,b)?0:exp(g0-wert(a|z,b)),y=dead(a,b|z)?0:exp(g0-wert(a,b|z));double w=1000-x-y;if(w>bw+1e-9){bw=w;be=e;}}
  u64 z=1ull<<be;k->e=be;k->l=geh(a|z,b);k->r=geh(a,b|z);k->n=k->l->n+k->r->n;return k;}
void aus(Kn*k,Bits&o){if(k->e<0){dead(k->a,k->b,&o);return;}o.put(1,3);o.put(k->e,6);aus(k->l,o);aus(k->r,o);}
int main(int c,char**v){
  for(int j=1;j<9;j++)for(int i=0;i<j;i++){ix[i][j]=ix[j][i]=P.size();P.push_back({i,j});}
  auto in=[&](int m){u64 r=0;for(int e=0;e<36;e++)if(m>>P[e].first&1&&m>>P[e].second&1)r|=1ull<<e;return r;};
  for(int m=0;m<512;m++)if(__builtin_popcount(m)==6)SE.push_back(in(m)),SM.push_back(m);
  int nr,T;u64 q[3];while(cin>>nr>>hex>>C>>q[0]>>q[1]>>q[2]>>dec>>T){cc=pc(C);for(int i=0;i<84;i++){p[i]=q[i/32]>>(i%32)&1;cT[i]=pc(C&SE[i]);}MY=SE[T];
    Kn*w=geh(0,0);ofstream f(string(v[1])+"/Y_"+to_string(nr)+".txt"),g(string(v[1])+"/O_"+to_string(nr)+".txt");Bits o;int m=0;
    function<void(Kn*)> ob=[&](Kn*k){if(k->e<0){dead(k->a,k->b,&o);return;}if(k->n<=600){Bits b;aus(k,b);f<<k->a<<" "<<k->b<<" "<<b.hex()<<" "<<k->n<<" 0\n";o.put(7,3);o.put(m++,12);return;}o.put(1,3);o.put(k->e,6);ob(k->l);ob(k->r);};
    ob(w);g<<o.hex()<<"\n";fprintf(stderr,"Schritt %d T %d Blaetter %ld Teile %d\n",nr,T,w->n,m);}
}
