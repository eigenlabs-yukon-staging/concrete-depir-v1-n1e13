import sys,json,itertools,math
from functools import lru_cache

def shape(N,e):
    b=1<<e
    K=(N+b**3-1)//b**3
    h=3
    while math.comb(h,3)<K:h+=1
    T=[(i,j,k) for k in range(h) for j in range(k) for i in range(j)][:K]
    T[-1],T[0]=T[0],T[-1]
    assert {j for triple in T[:-1] for j in triple}==set(range(h))
    return h,b,K,T

def gate(t,a,b,M):
    return (((~a&~b) if t&1 else 0)|((~a&b) if t&2 else 0)|
            ((a&~b) if t&4 else 0)|((a&b) if t&8 else 0))&M

def columns(K):
    return [sum(((i>>j)&1)<<i for i in range(K)) for j in range((K-1).bit_length())]

def truth(inputs,G,M):
    V=list(inputs)
    for t,a,b in G:V.append(gate(t,V[a],V[b],M))
    return V

def rank_target(T,h):
    return [sum((j in tri)<<r for r,tri in enumerate(T)) for j in range(h)]

def verify_rank(T,h,G,O):
    K=len(T)
    V=truth(columns(K),G,(1<<K)-1)
    assert [V[o] for o in O]==rank_target(T,h)
    live=set(O)
    d=(K-1).bit_length()
    for i in reversed(range(len(G))):
        assert i+d in live
        live.update(G[i][1:])
    return len(G)

def mod(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

@lru_cache(None)
def field(e):
    for p in range((1<<e)+1,2<<e,2):
        if all(mod(p,d) for d in range(3,1<<(1+e//2),2)):return p
    raise AssertionError

def letter_masks(h,e):
    # F(0), nucleus, F(infinity), F(1), F(X), ...
    assert h<=e+3
    p=field(e)
    yield from ([1<<(j*e+i) for i in range(e)] for j in range(3))
    for s in range(h-3):
        rows=[1<<i for i in range(e)]
        for k in (1,2):
            for t in range(e):
                word=mod(1<<(s*k+t),p)
                for i in range(e):
                    if word>>i&1:rows[i]|=1<<(k*e+t)
        yield rows

def letters(h,e):
    seen={}
    G=[];out=[]
    for rows in letter_masks(h,e):
        W=[]
        for row in rows:
            a=row&-row
            u=a.bit_length()-1
            key=a
            while row!=key:
                v=row^key
                low=v&-v
                key|=low
                if key not in seen:
                    seen[key]=3*e+len(G)
                    G.append((6,u,low.bit_length()-1))
                u=seen[key]
            W.append(u)
        out.append(W)
    return G,out

def dec(e):
    if e==1:return 0
    return (1<<e)+dec(e//2)+dec(e-e//2)

def overhead(e):
    a=e//2
    return dec(a)+dec(e-a)+(1<<a)

def pairs(tri):
    a,b,c=tri
    def color(u):return (u//2)%2 if u<4 else u%2
    if color(a)==color(b):return a,b,c
    if color(a)==color(c):return a,c,b
    return b,c,a

def npairs(N,T,b):
    P={pairs(t)[:2] for t in T[:-1]}
    assert (0,1) in P
    return len(P)*b*b

def rank_scan(T,h,G,O):
    K=len(T);M=(1<<K)-1
    d=(K-1).bit_length()
    verify_rank(T,h,G,O)
    V=truth(columns(K),G,M)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(G,d):
        assert 0<=a<i and 0<=b<i
        fan[a].append(i);fan[b].append(i)
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=G[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        assert 0<(obs&V[i])<obs
        for j,x in enumerate(V):
            if j not in reach:
                assert 0<((x^V[i])&obs)<obs
    return len(G)

def point(k,e,R):
    N=10**k
    h,b,K,T=shape(N,e);m=h*b
    assert e>=2 and K>=4
    U=verify_rank(T,h,*R)
    A=len(letters(h,e)[0])
    P=npairs(N,T,b)
    GA=4*(N+P)-2
    GQ=U+A+h*overhead(e)+2*m-1
    GR=3*m-1
    blocks=(N+32767)//32768
    side=list(map(str,(N,blocks,blocks,N,GA,0,m-1,m)))
    name='conic-'+str(k)+'-'+str(e)
    p=dict(id=name,n0=str(N),s1=side,s2=side,gq=str(GQ),gr=str(GR),kc='p',kp='p')
    scores=dict(W=blocks*32768+GA,S=N,C=2*m-1,L=GQ+GR,P=N)
    return p,{key:str(val) for key,val in scores.items()}

class Net:
    def __init__(self,n):
        self.n=n
        self.g=[]
    def put(self,t,a,b):
        self.g.append((t,a,b));return self.n+len(self.g)-1
    def copy(self,ins,G,O):
        wires=list(ins)
        for t,a,b in G:wires.append(self.put(t,wires[a],wires[b]))
        return [wires[o] for o in O]
    def parity(self,W,neg=False):
        assert len(W)>=2 or not neg
        z=W[0]
        for j,u in enumerate(W[1:]):z=self.put(9 if j==0 and neg else 6,z,u)
        return z
    def run(self,X,O,M):
        assert len(X)==self.n
        V=truth(X,self.g,M)
        return [V[o] for o in O]

def both(C,a,b):
    u,s=a;v,t=b
    return C.put(1<<(s*2+t),u,v),1

def decode(C,W):
    if len(W)==1:return [(W[0],0),(W[0],1)]
    i=len(W)//2
    lo=decode(C,W[:i]);hi=decode(C,W[i:])
    return [both(C,u,v) for v in hi for u in lo]

def group(C,W,f):
    i=len(W)//2
    lo=[both(C,u,(f,1)) for u in decode(C,W[:i])]
    hi=decode(C,W[i:])
    return [both(C,u,v)[0] for v in hi for u in lo]

def query(N,e,R):
    h,b,K,T=shape(N,e);m=h*b
    w=(N-1).bit_length()
    C=Net(w+m-1)
    F=C.copy(range(3*e,w),*R)
    G,O=letters(h,e)
    A=C.copy(range(3*e),G,list(itertools.chain(*O)))
    E=[]
    for j in range(h):E.extend(group(C,A[j*e:(j+1)*e],F[j]))
    Q=[C.put(6,w+j-1,E[j]) for j in range(1,m)]
    assert len(C.g)==len(R[0])+len(G)+h*overhead(e)+2*m-1
    return C,E,Q

def support(i,e,T):
    b=1<<e;p=field(e)
    x,y,z=((i>>(e*k))%(1<<e) for k in range(3))
    def val(j):
        if j<3:return (x,y,z)[j]
        s=j-3
        return mod(x^(y<<s)^(z<<(2*s)),p)
    return tuple(j*b+val(j) for j in T[i//b**3])

def answer(N,e,side):
    h,b,K,T=shape(N,e);m=h*b
    # First N inputs are literal live data wires obtained from consecutive block reads.
    C=Net(N+m-1)
    Q=list(range(N,N+m-1))
    Y=[C.parity(Q,side==1)]+Q
    sums=[[] for _ in Y];D={}
    for i in range(N):
        u,v,w=support(i,e,T)
        a,c,d=pairs((u//b,v//b,w//b))
        loc={j//b:j for j in (u,v,w)}
        pair=(loc[a],loc[c]);l=loc[d]
        if pair not in D:D[pair]=(C.put(8,Y[pair[0]],Y[pair[1]]),[])
        prod,L=D[pair]
        sums[l].append(C.put(8,i,prod))
        L.append(C.put(8,i,Y[l]))
    assert len(D)==npairs(N,T,b)
    for (u,v),(_,L) in D.items():
        d=C.parity(L)
        sums[u].append(C.put(8,d,Y[v]))
        sums[v].append(C.put(8,d,Y[u]))
    O=[C.parity(L) for L in sums]
    assert len(C.g)==4*(N+len(D))-2
    return C,O

def recon(m):
    C=Net(3*m)
    out=C.parity([C.put(8,j,C.put(6,m+j,2*m+j)) for j in range(m)])
    assert len(C.g)==3*m-1
    return C,[out]

def allbits(w):
    M=(1<<(1<<w))-1
    return M,[M//((1<<(1<<j))+1)<<(1<<j) for j in range(w)]

def tiny():
    # Rank words 00,01,10,11 omit groups 0,2,1,3 respectively.
    return 201,2,([(14,0,1),(13,0,1),(11,0,1),(7,0,1)],[2,3,4,5])

def small_case_test():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    rank_scan(T,h,*R)
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    M,Z=allbits(m-1)
    # One column per mask, batch all valid indices.
    w=(N-1).bit_length()
    for i in range(N):
        x=[M if i>>j&1 else 0 for j in range(w)]
        y=C.run(x+Z,E+Q,M)
        S=support(i,e,T)
        expected=[M if j in S else 0 for j in range(m)]
        assert y[:m]==expected and y[m:]==[u^v for u,v in zip(Z,expected[1:])]
        D=[M if (j*j+j*19+3)%13<6 else 0 for j in range(N)]
        a=A.run(D+Z,U,M)
        b2=B.run(D+y[m:],V,M)
        assert H.run(y[:m]+a+b2,J,M)==[D[i]]
    # All basis records x all masks, each server separately.
    for C0,W,side in [(A,U,0),(B,V,1)]:
        P=M if side else 0
        for z in Z:P^=z
        q=[P]+Z
        for i in range(N):
            D=[0]*N;D[i]=M
            a=C0.run(D+Z,W,M)
            want=[0]*m
            u,v,w=support(i,e,T)
            want[u],want[v],want[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            assert a==want
    # Exhaust the reconstruction circuit on the attainable differences
    # by testing each possible target against each basis record.
    for i in range(N):
        E0=[M if j in support(i,e,T) else 0 for j in range(m)]
        r=[x^y for x,y in zip(q,E0)]
        for j in range(N):
            u,v,w=support(j,e,T)
            a=[0]*m;c=[0]*m
            a[u],a[v],a[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            c[u],c[v],c[w]=r[v]&r[w],r[u]&r[w],r[u]&r[v]
            assert H.run(E0+a+c,J,M)==[M if i==j else 0]
    # Recursive decoders and polynomial reduction for nontrivial field points.
    for width in (4,5,8):
        D=Net(width+1);O=group(D,list(range(width)),width)
        M0,X=allbits(width+1)
        assert D.run(X,O,M0)==[1<<((1<<width)+i) for i in range(1<<width)]
        assert len(D.g)==overhead(width)+(1<<width)
    h,e=6,3
    G,O=letters(h,e)
    X=columns(1<<(3*e))
    Y=truth(X,G,(1<<(1<<(3*e)))-1)
    for i in range(1<<(3*e)):
        for j in range(h):
            val=sum(((Y[u]>>i)&1)<<k for k,u in enumerate(O[j]))
            assert val==support(i,e,[(j,j,j)])[0]%(1<<e)
    count=0
    for k,(exp,R) in RANKS.items():
        real_h,_,_,triples=shape(10**k,exp)
        count+=rank_scan(triples,real_h,*R)
        point(k,exp,R)
    return dict(passed=True,indices=N,masks=1<<(m-1),basis_records=N,rank_gates=count)

def native_points():
    out=[]
    for k,(e,R) in RANKS.items():
        p,s=point(k,e,R)
        side=dict(zip('S R B U GA GP Cq Ca'.split(),map(int,p['s1'])))
        out.append(dict(n0=10**k,params=dict(k=k,e=e),servers=[side,side.copy()],
                        GQ=int(p['gq']),GR=int(p['gr']),kc='perfect',kp='perfect'))
    return out

def nominations():return []

def main():
    arg=json.load(sys.stdin)
    assert arg['k'] in RANKS
    if arg['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        assert arg['mode']=='size'
        pts=native_points()
        print(json.dumps([dict(point=p,scores=point(k,e,R)[1])
                          for p,(k,(e,R)) in zip(pts,RANKS.items())]))

RANKS={
13:[12,[[[4,0,1],[1,2,3],[8,8,9],[1,4,5],[1,6,7],[8,11,12],[8,10,13],[2,0,1],[8,15,9],[8,16,13],[14,14,17],[1,0,1],[4,2,3],[8,19,20],[8,21,13],[8,8,20],[8,23,13],[8,0,1],[8,25,20],[8,26,13],[14,24,27],[14,22,28],[14,18,29],[2,2,3],[8,15,31],[8,32,13],[8,25,31],[8,34,13],[14,33,35],[8,2,3],[8,8,37],[8,38,13],[8,19,9],[4,4,5],[8,41,12],[8,40,42],[8,21,42],[14,43,44],[14,39,45],[14,36,46],[14,30,47],[8,23,42],[8,26,42],[14,49,50],[8,32,42],[8,15,37],[8,53,42],[8,25,9],[2,4,5],[8,56,12],[8,55,57],[14,54,58],[14,52,59],[14,51,60],[8,21,57],[8,15,20],[8,63,57],[8,8,31],[8,65,57],[14,64,66],[14,62,67],[8,38,57],[8,4,5],[8,70,12],[8,16,71],[8,19,31],[8,73,71],[14,72,74],[14,69,75],[14,68,76],[14,61,77],[14,48,78],[8,65,71],[8,34,71],[14,80,81],[8,53,71],[8,11,6],[8,16,84],[8,26,84],[14,85,86],[14,83,87],[14,82,88],[8,38,84],[8,41,6],[8,21,91],[8,23,91],[14,92,93],[14,90,94],[8,26,91],[8,32,91],[8,53,91],[14,97,98],[14,96,99],[14,95,100],[14,89,101],[8,56,6],[8,55,103],[8,65,103],[14,104,105],[8,70,6],[8,40,107],[8,73,107],[8,65,107],[14,109,110],[14,108,111],[14,106,112],[8,34,107],[8,53,107],[8,11,7],[8,16,116],[14,115,117],[14,114,118],[8,26,116],[8,38,116],[8,41,7],[8,10,122],[14,121,123],[14,120,124],[14,119,125],[14,113,126],[14,102,127],[14,79,128],[8,55,13],[14,14,130],[8,63,13],[8,73,13],[14,132,133],[14,22,134],[14,131,135],[8,19,37],[8,137,13],[14,33,138],[8,53,13],[8,10,42],[14,141,44],[14,140,142],[14,139,143],[14,136,144],[8,63,42],[8,73,42],[14,146,147],[8,34,42],[8,25,37],[8,150,42],[14,151,58],[14,149,152],[14,148,153],[8,23,57],[8,26,57],[8,32,57],[14,156,157],[14,155,158],[8,53,57],[8,55,71],[14,161,74],[14,160,162],[14,159,163],[14,154,164],[14,145,165],[8,32,71],[8,137,71],[14,167,168],[8,150,71],[8,55,84],[8,73,84],[14,171,172],[14,170,173],[14,169,174],[8,53,84],[8,63,91],[14,92,177],[14,176,178],[8,73,91],[8,34,91],[8,150,91],[14,181,182],[14,180,183],[14,179,184],[14,175,185],[8,21,103],[8,32,103],[14,187,188],[8,10,107],[8,32,107],[14,109,191],[14,190,192],[14,189,193],[8,137,107],[8,150,107],[8,55,116],[14,196,197],[14,195,198],[8,73,116],[8,53,116],[14,201,123],[14,200,202],[14,199,203],[14,194,204],[14,186,205],[14,166,206],[14,17,130],[8,65,13],[14,132,209],[14,24,210],[14,208,211],[14,35,138],[8,150,13],[8,16,42],[14,215,49],[14,214,216],[14,213,217],[14,212,218],[8,65,42],[14,146,220],[8,137,42],[8,40,57],[14,223,62],[14,222,224],[14,221,225],[8,73,57],[8,34,57],[14,227,228],[14,155,229],[8,150,57],[8,21,71],[14,232,80],[14,231,233],[14,230,234],[14,226,235],[14,219,236],[8,38,71],[14,167,238],[8,40,84],[8,21,84],[8,65,84],[14,241,242],[14,240,243],[14,239,244],[8,150,84],[14,93,177],[14,246,247],[8,65,91],[8,137,91],[8,40,103],[14,250,251],[14,249,252],[14,248,253],[14,245,254],[8,23,103],[8,34,103],[14,256,257],[8,16,107],[14,110,191],[14,259,260],[14,258,261],[8,38,107],[8,40,116],[8,21,116],[14,264,265],[14,263,266],[8,65,116],[8,150,116],[14,269,123],[14,268,270],[14,267,271],[14,262,272],[14,255,273],[14,237,274],[14,27,133],[14,130,276],[14,18,277],[14,209,39],[8,55,42],[14,214,280],[14,140,281],[14,279,282],[14,278,283],[14,50,147],[8,38,42],[8,10,57],[14,286,287],[14,220,288],[14,285,289],[14,156,227],[14,64,291],[8,137,57],[8,40,71],[8,23,71],[14,294,295],[14,293,296],[14,292,297],[14,290,298],[14,284,299],[14,81,168],[8,10,84],[8,23,84],[14,302,303],[14,238,304],[14,301,305],[8,32,84],[8,40,91],[14,308,96],[14,307,309],[8,38,91],[14,249,311],[14,180,312],[14,310,313],[14,306,314],[8,10,103],[8,63,103],[14,316,317],[8,137,103],[8,55,107],[14,320,114],[14,319,321],[14,318,322],[8,10,116],[14,263,324],[14,195,325],[8,23,116],[8,32,116],[8,40,122],[14,328,329],[14,327,330],[14,326,331],[14,323,332],[14,315,333],[14,300,334],[8,40,13],[14,336,22],[14,132,27],[14,24,338],[14,337,339],[14,133,209],[14,215,280],[14,141,342],[14,43,343],[14,341,344],[14,340,345],[14,222,286],[14,149,347],[14,52,348],[8,16,57],[14,157,228],[14,66,351],[14,350,352],[8,10,71],[14,293,354],[14,353,355],[14,349,356],[14,346,357],[8,63,71],[14,359,83],[14,240,302],[14,170,361],[14,360,362],[8,63,84],[8,34,84],[8,10,91],[14,365,366],[14,364,367],[14,181,250],[14,97,369],[14,368,370],[14,363,371],[8,16,103],[14,311,373],[8,26,103],[8,38,103],[8,21,107],[14,376,377],[14,375,378],[14,374,379],[14,196,264],[14,115,381],[8,63,116],[8,34,116],[14,383,384],[14,324,385],[14,382,386],[14,380,387],[14,372,388],[14,358,389],[14,39,140],[14,138,391],[14,36,392],[14,214,43],[14,394,343],[14,393,395],[14,54,151],[14,287,350],[14,223,398],[14,397,399],[14,231,294],[14,160,401],[14,69,402],[8,26,71],[14,354,404],[14,403,405],[14,400,406],[14,396,407],[14,85,171],[14,303,364],[14,241,410],[14,409,411],[8,137,84],[8,16,91],[14,413,414],[14,182,251],[14,98,416],[14,415,417],[14,412,418],[14,316,373],[8,73,103],[8,53,103],[8,23,107],[14,422,423],[14,421,424],[14,420,425],[14,197,265],[14,117,427],[8,137,116],[14,383,429],[14,327,430],[14,428,431],[14,426,432],[14,419,433],[14,408,434],[14,44,49],[14,146,285],[14,436,437],[14,220,52],[14,439,348],[14,438,440],[14,232,295],[14,161,442],[14,72,443],[14,359,404],[14,444,445],[14,400,446],[14,441,447],[14,172,242],[14,86,449],[14,307,365],[14,450,451],[8,55,91],[14,413,453],[14,187,256],[14,104,455],[14,454,456],[14,452,457],[14,317,375],[8,150,103],[8,63,107],[14,460,461],[14,421,462],[14,459,463],[14,200,268],[14,120,465],[14,384,429],[14,328,467],[14,466,468],[14,464,469],[14,458,470],[14,448,471],[14,336,58],[14,155,64],[14,62,474],[14,473,475],[14,291,352],[14,476,477],[14,293,69],[14,479,402],[14,354,72],[14,481,443],[14,480,482],[14,478,483],[14,176,246],[14,90,485],[14,445,486],[14,366,414],[14,308,488],[14,453,105],[14,489,490],[14,487,491],[14,188,257],[14,376,422],[14,319,494],[14,493,495],[8,26,107],[14,460,497],[14,121,201],[14,269,329],[14,499,500],[14,498,501],[14,496,502],[14,492,503],[14,484,504],[14,74,80],[14,506,167],[14,83,362],[14,306,508],[14,507,509],[14,510,84],[14,453,108],[14,190,259],[14,512,513],[14,320,377],[14,461,497],[14,423,516],[14,515,517],[14,514,518],[14,489,519],[14,511,520],[14,177,96],[14,94,522],[14,313,370],[14,523,524],[14,417,103],[14,525,526],[14,108,513],[14,528,518],[14,527,529],[14,336,111],[14,114,195],[14,191,532],[14,531,533],[14,263,382],[14,535,116],[14,534,536],[14,537,329]],[129,207,275,335,390,435,472,505,521,530,538]]]}

if __name__=="__main__":main()
