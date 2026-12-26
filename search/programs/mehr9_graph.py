#!/usr/bin/env python3
# Copyright 2026 Dustin Zander. Licensed under the Apache License 2.0, see the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Daten je C-Graph fuer Mehr9Ende.lean: Uebergaenge der Graphen, Kennungsbaeume, Bahnen, Gewichte.
Aufruf mit der Umgebung, die highspy hat; legt graph.json und schritte.txt in MEHR9_DAT an."""
import os,json,itertools
from itertools import combinations as K
import numpy as np,highspy
H=os.path.dirname(os.path.abspath(__file__));D=os.environ['MEHR9_DAT']+'/'
P=[(i,j) for j in range(1,9) for i in range(j)];IX={}
for e,(i,j) in enumerate(P): IX[i,j]=IX[j,i]=e
SM=[m for m in range(512) if bin(m).count('1')==6];ID={m:i for i,m in enumerate(SM)}
def innen(m): return sum(1<<e for e,(i,j) in enumerate(P) if m>>i&1 and m>>j&1)
SE=[innen(m) for m in SM];pc=lambda x:bin(x).count('1')
E7=[innen(511&~(1<<i)&~(1<<j)) for i,j in P];T7=[sum(1<<t for t,m in enumerate(SM) if not m>>i&1 and not m>>j&1) for i,j in P]
def bildG(q,G): return sum(1<<IX[q[P[e][0]],q[P[e][1]]] for e in range(36) if G>>e&1)
def isos(G,F,alle=False):
    "Umbenennungen q mit q(G)=F"
    r=[];adjG=[[G>>IX[i,j]&1 if i!=j else 0 for j in range(9)] for i in range(9)];adjF=[[F>>IX[i,j]&1 if i!=j else 0 for j in range(9)] for i in range(9)]
    dG=[sum(x) for x in adjG];dF=[sum(x) for x in adjF]
    def geh(q):
        i=len(q)
        if i==9: r.append(tuple(q));return not alle
        for v in range(9):
            if v not in q and dG[i]==dF[v] and all(adjG[i][k]==adjF[v][q[k]] for k in range(i)):
                if geh(q+[v]): return True
        return False
    if pc(G)==pc(F): geh([])
    return r
zahl=lambda q:sum(v<<(4*i) for i,v in enumerate(q))
def graphen():
    L=[[0]];U=[]
    for k in range(5):
        n=[];u=[]
        for G in L[k]:
            z=[]
            for e in range(36):
                if G>>e&1: z.append((0,0));continue
                F=G|1<<e
                for j,X in enumerate(n):
                    q=isos(X,F)
                    if q: z.append((j,zahl(q[0])));break
                else: n.append(F);z.append((len(n)-1,zahl(range(9))))
            u.append(z)
        L.append(n);U.append(u)
    return L,U
class Bits:
    def __init__(s): s.x=0;s.n=0
    def put(s,v,n): s.x|=v<<s.n;s.n+=n
    def hex(s): return hex(s.x|1<<s.n)
def grund(G): 
    r=0
    for w in range(36):
        if pc(G&E7[w])<=2: r|=T7[w]
    return r
def kennung(G):
    "Baum und Ziele: entweder alle Siebener mit hoechstens 2 C-Paaren gleich, oder alle bis auf einen"
    low=[w for w in range(36) if pc(G&E7[w])<=2];ziele=[];n=[0]
    def tot(pa,pb):
        Z=[t for t in range(84) if (pa&pb)>>t&1][:12]
        for k in range(1,7):
            for S in K(Z,k):
                u=0
                for t in S: u|=SE[t]
                if k+pc(G&~u)>5: return S
        return None
    def geh(pa,pb):
        S=tot(pa,pb)
        if S: n[0]+=1;o.put(3,3);o.put(len(S),3);[o.put(t,7) for t in S];return
        for j,z in enumerate(ziele):
            if z&~pa==0 or z&~pb==0: n[0]+=1;o.put(6,3);o.put(j,4);return
        best=None
        for w in low:
            q=T7[w]
            if q&~pa==0 or q&~pb==0: continue
            s=(tot(pa|q,pb) is not None)+(tot(pa,pb|q) is not None);x=(s,max(pc(q&pa),pc(q&pb)),-w)
            if best is None or x>best[0]: best=(x,w)
        if best is None: raise LookupError
        w=best[1];o.put(5,3);o.put(w,6);geh(pa|T7[w],pb);geh(pa,pb|T7[w])
    o=Bits();ziele=[grund(G)]
    try: geh(0,0)
    except LookupError:
        alt=[]
        for w in low:
            z=0
            for v in low:
                if v!=w: z|=T7[v]
            if z!=grund(G) and z not in alt: alt.append(z)
        o=Bits();n[0]=0;ziele=alt;assert len(alt)<=16;geh(0,0)
    return o.hex(),n[0],ziele
def gewicht(G,p):
    C=[e for e in range(36) if G>>e&1];TT=[t for t in range(84) if p>>t&1];ct=[pc(G&s) for s in SE];h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);inf=highspy.kHighsInf
    for e in range(36): h.addVar(0,0 if e in C else 1)
    for t in TT: h.addVar(0,1)
    h.changeColsCost(36,np.arange(36,dtype=np.int32),-np.ones(36));zi={t:36+i for i,t in enumerate(TT)}
    for t in TT:
        ix=[e for e in range(36) if SE[t]>>e&1]+[zi[t]];h.addRow(-inf,min(5,9-ct[t]),16,np.array(ix,dtype=np.int32),np.array([1.]*15+[-max(0,4-ct[t])]))
    Sn=[]
    for k in range(len(C)+1):
        for S in K(C,k):
            m=sum(1<<e for e in S);ix=[zi[t] for t in TT if not SE[t]&m]
            if ix: Sn.append((m,5-k));h.addRow(-inf,5-k,len(ix),np.array(ix,dtype=np.int32),np.ones(len(ix)))
    h.run();w=-h.getInfo().objective_function_value;d=[-x for x in h.getSolution().row_dual]
    if w>=13: return None
    for D in (20,60,120,240,500,1000,2000,5000,10000,50000):
        l=[(t,round(D*max(0,x))) for t,x in zip(TT,d)];l=[x for x in l if x[1]];v=[(m,round(D*max(0,x)),r) for (m,r),x in zip(Sn,d[len(TT):])];v=[x for x in v if x[1]]
        s=0
        for t,x in l: s+=x*min(5,9-ct[t])+max(0,x*max(0,4-ct[t])-sum(y for m,y,_ in v if not SE[t]&m))
        for e in range(36):
            if e not in C: s+=max(0,D-sum(x for t,x in l if SE[t]>>e&1))
        s+=sum(y*r for _,y,r in v)
        if s<13*D: return D,[(m,y) for m,y,_ in v],l,round(w,3)
    raise SystemExit('Rundung')
def maske(s): return sum(1<<IX[int(x[0]),int(x[1])] for x in s.split())
HART={'01 02 12 34 35':['012456'],'01 02 13 24 34':['012356'],'01 02 03 04 56':['012578'],'01 02 03 14 56':['012578','014578'],'02 03 04 15 16':['012578'],
 '01 02 13 45 67':['012468'],'02 03 14 15 67':['012368','012468'],'01 02 03 45 67':['012468','014568'],'01 02 34 56 78':['013457']}
if __name__=='__main__':
    L,U=graphen();print([len(x) for x in L]);A=[];nr=0;sch=[]
    for k in range(6):
        for i,G in enumerate(L[k]):
            x,n,zi=kennung(G);p=grund(G);st=[]
            rs=[gewicht(G,z) for z in zi];r=rs[0];assert r or len(zi)==1
            if r is None:
                for g,Ts in HART.items():
                    q=isos(maske(g),G)
                    if q: break
                else: raise SystemExit('kein Plan')
                q=q[0];au=isos(G,G,True)
                for T in Ts:
                    t=ID[sum(1<<q[int(v)] for v in T)];sch.append('%d %x %x %x %x %d'%(nr,G,p&0xffffffff,p>>32&0xffffffff,p>>64,t));b={}
                    for a in au:
                        s=ID[sum(1<<a[v] for v in range(9) if SM[t]>>v&1)]
                        if s not in b and not p>>s&1: b[s]=zahl(a)
                    p2=p
                    for s in b: p2|=1<<s
                    st.append(dict(nr=nr,t=t,p=p,bahn=sorted((a,s) for s,a in b.items()),p2=p2));nr+=1;p=p2
                rs=[gewicht(G,p)]
            assert all(rs);r=rs[0];A.append(dict(k=k,i=i,G=G,kenn=x,ziele=zi,schritte=st,p=p,gew=[x[:3] for x in rs]));print(k,i,hex(G),'Kennung',n,'LP',r[3],'Nenner',r[0],'Ziele',len(zi),'Zeilen',len(r[1]),len(r[2]),'Schritte',len(st),flush=True)
    json.dump(dict(L=L,U=U,A=A),open(D+'graph.json','w'));open(D+'schritte.txt','w').write('\n'.join(sch)+'\n')
