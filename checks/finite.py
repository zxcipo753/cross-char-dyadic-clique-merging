"""Exact checks by binomial arithmetic, finite differences, and sumset convolution."""
from collections import Counter
from itertools import product
from math import comb, prod
from functools import lru_cache

def rank(a, p):
    a=[list(row) for row in a]
    r=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(r,len(a)) if a[i][j]%p),None)
        if pivot is None: continue
        a[r],a[pivot]=a[pivot],a[r]
        inv=pow(a[r][j],-1,p)
        a[r]=[x*inv%p for x in a[r]]
        for i in range(r+1,len(a)):
            t=a[i][j]
            a[i]=[(x-t*y)%p for x,y in zip(a[i],a[r])]
        r+=1
    return r

def indicator(p,w,r,x):
    return comb(x+(-r%w)+w-1,w-1)%p

def report(name,n): print(name,n)
def lucas():
    n=0
    for p in (2,3,5,7):
        for e in range(1,6):
            w=p**e
            if w>27: continue
            for r in range(2*w):
                for x in range(3*w+3):
                    f=indicator(p,w,r,x)
                    assert f==int(x%w==r%w)
                    assert (f and (1+(r-x)%2)%2)==int(x%(2*w)==r%(2*w)) if p!=2 else True
                    n+=1
    report('lucas',n)

def sets():
    nchecks=0
    for n in range(6):
        xs=range(2**n); bits=[t.bit_count() for t in xs]
        for p,w in [(2,4),(3,3),(3,9),(5,5)]:
            h=w-1
            mat=[]
            for a in xs:
                row=[]
                for b in xs:
                    r=(3*b+2)% (2*w)
                    f=indicator(p,w,r,bits[a&b])
                    c=(-r%w)+h
                    z=sum(comb(c,h-bits[t]) for t in xs if bits[t]<=h and t & ~(a&b)==0)%p
                    assert z==f
                    row.append(f); nchecks+=1
                mat.append(row)
            assert rank(mat,p)<=sum(comb(n,i) for i in range(h+1))<=(n+1)**h
    report('cross_intersections',nchecks)

def exact_flags():
    count=0
    for n in range(6):
        X=range(2**n)
        for p,w in ((2,4),(3,3),(3,9),(5,5)):
            for r in range(w):
                matrix=[[indicator(p,w,r,(a&b).bit_count()) for b in X] for a in X]
                live=sum(comb(n,j) for j in range(min(n,w-1)+1) if comb(w-1+(-r%w),w-1-j)%p)
                assert rank(matrix,p)==live
                if r==0: assert live==sum(comb(n,j) for j in range(w))
                count+=1
    report('exact_boolean_ranks',count)

def boxes():
    count=0
    for p,w in [(2,4),(3,3),(3,9),(5,5)]:
        h=w-1
        terms=[(i,j) for i in range(w) for j in range(w-i)]
        vectors=list(product(range(w),repeat=2))
        col=[tuple(comb(x,i)*comb(y,j)%p for i,j in terms) for x,y in vectors]
        for u,v in vectors:
            for r in (0,1,w-1):
                f=lambda x,y:indicator(p,w,r,u*x+v*y)
                coeff=[sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*f(a,b)
                           for a in range(i+1) for b in range(j+1))%p for i,j in terms]
                for (x,y),c in zip(vectors,col):
                    assert sum(a*b for a,b in zip(coeff,c))%p==f(x,y)
                    count+=1
    report('integer_box_features',count)

def losses():
    n=0
    for a in range(257):
        for h in range(1,129):
            L=h.bit_length()
            orders=[1,2,4,8,16,32]
            def loss(t):
                return t**(2*t)*h**comb(2*t,2)
            # bit_length yields the exact floor-logarithm of the whole RHS.
            g=min(((2**a*loss(t)).bit_length()-1)//t for t in orders)
            assert g*g<=10*max(a,L)*L
            pair_g=min(((2**a*prod(range(1,2*t,2))*h**comb(2*t,2)).bit_length()-1)//t for t in orders)
            assert pair_g*pair_g<=10*max(a,L)*L
            old=min(((2**a*4*t*t*t**(2*t)*(h*h)**comb(2*t,2)).bit_length()-1)//t for t in orders[:5])
            assert old*old<=196*max(a,L)*L
            n+=1
    report('integer_log_grid',n)

@lru_cache(None)
def energies(rows):
    dist={0:1}; out=[]
    for _ in range(4):
        nxt=Counter()
        for a,ca in dist.items():
            for b in rows:nxt[a^b]+=ca
        out.append(sum(x*x for x in nxt.values()));dist=nxt
    return out

def matrices():
    n=0
    for assignment in product(range(4), repeat=6):
        u=[[int(i==j) for j in range(3)] for i in range(3)]
        z=[a[:] for a in u]; it=iter(assignment)
        for i in range(3):
            for j in range(3):
                if i!=j:
                    val=next(it); u[i][j]=[0,0,1,2][val];z[i][j]=int(val==1)
        h=rank(u,3); b=rank(z,2)
        assert 9 <= h*sum(x!=0 for row in u for x in row)
        e=energies(tuple(sum(x<<j for j,x in enumerate(row)) for row in z))
        for k,v in enumerate(e,1):
            t=2**(k-1).bit_length()
            loss=t**(2*t)*h**comb(2*t,2)
            assert 3**(2*k)<=2**b*v and v<=loss*3**k
            assert v*3**(t-k)<=h**comb(2*t,2)*energies((1,2,4))[t-1]
            if k==1: assert v<=3*h
            n+=1
    report('directed_energy_orders',n)

def special_constants():
    count=0
    for d in range(129):
        h=1+comb(d+1,2); L=h.bit_length()
        assert 10*max(d,L)*L<=20*(d+1)*(d+1).bit_length()
        for degree in range(17):
            width=sum(comb(d,i) for i in range(degree+1))
            l=width.bit_length()
            assert 10*max(d,l)*l<=10*(d+1)*(degree*(d+1).bit_length()+1)
            count+=1
    report('specialized_constants',count)

def prime_flags():
    count=0
    for p in (2,3,5,7):
        for d in (1,2,3):
            if p**d>140: continue
            xs=list(product(range(p),repeat=d))
            u=[[int(sum(a*b for a,b in zip(x,y))%p==0) for y in xs] for x in xs]
            assert rank(u,p)==1+comb(d+p-2,p-1)
            count+=len(xs)**2
    report('exact_prime_entries',count)

def residue_checks():
    count=0
    for p in (2,3,5,7,11):
        for q in (2,3,5,7,11):
            if p==q: continue
            for c in range(1,q):
                source=[v for v in range(1,p*q) if v%p or v%q==c]
                assert len(source)==(p-1)*q+1
                assert all(v%p or (c-v)%q==0 for v in source)
                count+=len(source)
    report('crt_residues',count)

def basis_moments():
    from math import factorial
    def compositions(t,n):
        if n==1:
            yield (t,)
        else:
            for i in range(t+1):
                for a in compositions(t-i,n-1): yield (i,)+a
    count=0
    for n in range(1,7):
        for t in range(1,8):
            moments={}
            for q in (0,2,3,5,7):
                bins=Counter()
                for a in compositions(t,n):
                    b=tuple(x%q for x in a) if q else a
                    bins[b]+=factorial(t)//prod(factorial(x) for x in a)
                moments[q]=sum(x*x for x in bins.values());count+=1
            pairing=prod(range(1,2*t,2))
            assert max(moments.values())==moments[2]<=pairing*n**t
            assert all(moments[q]==moments[0] for q in (2,3,5,7) if q>t)
            assert moments[0]<=factorial(t)*n**t
    report('basis_moments',count)

def witnesses():
    raw=((1,1,1),(1,2,2),(1,1,2),(1,2,1)); n=0
    for m in (12,15,30):
        # A common nonzero scalar on the 3-side preserves the Gram pattern.
        v=[[x*(m//3)%m for x in row] for row in raw]
        for i in range(4):
            for j in range(4):
                b=sum(x*y for x,y in zip(v[i],v[j]))%m
                assert b%(m//3)==0
                assert b%3==(0 if i==j else 2 if i//2==j//2 else 1)
                if i!=j: assert b%3==((1,1,-1,-1)[i]*(-1,-1,1,1)[j])%3
                assert all((v[0][l]+v[1][l]-v[2][l]-v[3][l])%m==0 for l in range(3))
                n+=1
    report('obstruction_entries',n)
    n=0
    for m,b in ((12,4),(15,5),(30,5)):
        c=m//b
        a=[[c*(0 if i==j else 2 if i//2==j//2 else 1) for j in range(4)] for i in range(4)]
        assert all((x+y-z-w)%m==0 for x,y,z,w in zip(*a))
        for i in range(4):
            for j in range(4):
                assert a[i][j]%c==0 and (a[i][j]%m==0)==(i==j)
                n+=1
    report('reverse_obstruction_entries',n)
    u=[[1,1,0],[0,1,1],[1,0,1]]
    assert rank(u,2)==2 and rank([[x*u[j][i] for j,x in enumerate(row)] for i,row in enumerate(u)],2)==3
    p=1009
    assert all(p%t for t in range(2,32))
    v=[(1,i) for i in range(p)]+[(0,1)]
    n=0
    for i,(a,b) in enumerate(v):
        for j,(c,d) in enumerate(v):
            assert ((a*d-b*c)%p==0)==(i==j)
            n+=1
    report('projective_entries',n)
    n=0
    for D in (2,3):
        labels=[(i,a) for i in range(2) for a in product(range(D),repeat=2)]
        left=[{(i,j,a[j]) for j in range(2)} for i,a in labels]
        right=[{(i,j,a[i]) for i in range(2)} for j,a in labels]
        cross=[[len(x&y) for y in right] for x in left]
        size=len(labels)
        U=[[1]*size+row for row in cross]+[list(col)+[1]*size for col in zip(*cross)]
        assert rank(U,2)<=8*D+2 and rank(U,3)<=8*D+2
        index={label:i for i,label in enumerate(labels)}
        choices=list(product(range(D),repeat=4))
        for a in choices:
            ix=[index[(i,a[2*i:2*i+2])] for i in range(2)]
            for b in choices:
                iy=[size+index[(j,(b[j],b[j+2]))] for j in range(2)]
                val=prod(U[i][j] for i in ix for j in iy)
                assert val==int(a==b);n+=1
    report('merge_rank_entries',n)
if __name__=='__main__':
    lucas();sets();exact_flags();boxes();losses();special_constants();prime_flags();residue_checks();matrices();basis_moments();witnesses()
