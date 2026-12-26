"""Exact (rational-arithmetic) tests of the revised Section 5. No floating point, no Lean."""
from fractions import Fraction as Q
from math import factorial, prod
import random
random.seed(20261226)
QS=[Q(2),Q(3),Q(3,2),Q(5,4),Q(11,10)]
N=9
rnd=lambda: Q(random.randint(-9,9),random.randint(1,7))
mu=lambda q,n:(q-1)*q**n
D=lambda q,f:[(f[n+1]-f[n])/mu(q,n) for n in range(len(f)-1)]
def coefs(q,f):
    out=[]
    while f: out.append(f[0]); f=D(q,f)
    return out
def shift(q,f,junk=Q(0)):            # recursion (5.1); junk = value outside t>=s
    L=len(f); u=[[junk]*(L+1) for _ in range(L)]
    for m in range(L): u[m][0]=f[m]
    for m in range(L-1):
        for n in range(m+1):
            r=q**(m-n); u[m+1][n+1]=(1-r)*u[m][n+1]+r*u[m][n]
    return u
def conv(q,f,g,u=None):
    u=u or shift(q,f)
    return [sum((mu(q,j)*u[n][j+1]*g[j] for j in range(n)),Q(0)) for n in range(len(f))]
br=lambda q,a:(q**a-1)/(q-1)
fac=lambda q,n:prod((br(q,i) for i in range(1,n+1)),start=Q(1))
binom=lambda q,k,v:fac(q,k)/fac(q,v)/fac(q,k-v)
def h(q,k,n,s=0):                    # h_k(q^n,q^s) by iterated integration
    if k==0: return Q(1)
    return sum((mu(q,j)*h(q,k-1,j,s) for j in range(s,n)),Q(0))
cnt={}
def ok(name,c):
    cnt[name]=cnt.get(name,0)+1
    assert c,name
def funcs():
    for _ in range(12): yield [rnd() for _ in range(N)]
    yield [Q(1)]*N
    yield [Q(factorial(n))**3*(-1)**n for n in range(N)]
for q in QS:
    F=list(funcs())
    for f in F:
        u=shift(q,f)
        for m in range(N-1):
            for n in range(m+1):     # the defining equation itself
                ok('shifting problem, t>=s',(u[m+1][n+1]-u[m][n+1])/mu(q,m)==-(u[m][n+1]-u[m][n])/mu(q,n))
        w=shift(q,f,junk=Q(12345,7))
        ok('values with t<s are irrelevant',all(u[m][n]==w[m][n] for m in range(N) for n in range(m+1)))
        for i in range(N):           # Bohner-Guseinov Theorem 6.5: f^(q^k t,t)
            for k in range(N-i):
                t=q**i
                rhs=sum(binom(q,k,v)*t**v*prod((1-q**j*t for j in range(k-v)),start=Q(1))*f[v] for v in range(k+1))
                ok('agrees with BG07 Theorem 6.5',u[i+k][i]==rhs)
        ok('f^(t,t)=f(1)',all(u[n][n]==f[0] for n in range(N)))
        d=shift(q,D(q,f))
        ok('shift commutes with Delta',all(d[m][n]==(u[m+1][n]-u[m][n])/mu(q,m) for m in range(N-1) for n in range(m+1)))
        a=coefs(q,f)
        ok('Taylor expansion',all(f[n]==sum(a[k]*h(q,k,n) for k in range(n+1)) for n in range(6)))
    for f in F:
        for g in random.sample(F,5)+[F[-1]]:
            c=conv(q,f,g); a,b,cc=coefs(q,f),coefs(q,g),coefs(q,c)
            ok('derivative rule',D(q,c)==[x+f[0]*y for x,y in zip(conv(q,D(q,f),g[:-1]),g)])
            ok('coefficient formula',cc[0]==0 and all(cc[n]==sum(a[k]*b[n-1-k] for k in range(n)) for n in range(1,N)))
            ok('commutativity',c==conv(q,g,f))
# coefficients k^k k!: outside the class A, formula still exact
for q in QS:
    a=[Q(max(k,1))**k*factorial(k) for k in range(N)]
    f=[sum(a[k]*h(q,k,n) for k in range(n+1)) for n in range(7)]
    ok('prescribed coefficients recovered',coefs(q,f)==a[:7])
    c=coefs(q,conv(q,f,f))
    ok('formula without growth condition',c[1:]==[sum(a[k]*a[n-1-k] for k in range(n)) for n in range(1,7)])
# Theorem 5.3(ii): inverse and its bound
for q in QS:
    for _ in range(60):
        L=14; M,R=Q(random.randint(1,9),random.randint(1,5)),Q(random.randint(1,9),random.randint(1,5))
        F=[Q(random.randint(-100,100),100)*M*R**n for n in range(L)]
        cv=lambda A,B:[(q-1)*sum(A[m]*B[n-m] for m in range(n+1)) for n in range(L)]
        if F[0]==0: F[0]=M/3
        al=[(q-1)*x for x in F]; be=[1/al[0]]
        for n in range(1,L): be.append(-be[0]*sum(al[k]*be[n-k] for k in range(1,n+1)))
        G=[x/(q-1) for x in be]
        ok('F*G=e0',cv(F,G)==[1/(q-1)]+[0]*(L-1))
        A=1/abs((q-1)*F[0])
        ok('bound for the inverse',all(abs(G[n])<=A/(q-1)*(R*(1+A*(q-1)*M))**n for n in range(L)))
        # transfer map: T f * T g = T(f*g)
        f=[rnd() for _ in range(N)]; g=[rnd() for _ in range(N)]
        T=lambda x:[Q(0)]+[c/(q-1) for c in coefs(q,x)]
        A1,B1,C1=T(f),T(g),T(conv(q,f,g))
        ok('T(f*g)=Tf*Tg',all(C1[n]==(q-1)*sum(A1[m]*B1[n-m] for m in range(n+1)) for n in range(N+1)))
# the tests can fail: deliberately wrong formulas must be rejected
q=Q(2); f=[rnd()+10 for _ in range(N)]; g=[rnd()+10 for _ in range(N)]
a,b,c=coefs(q,f),coefs(q,g),coefs(q,conv(q,f,g))
assert any(c[n]!=sum(a[k]*b[n-k] for k in range(n+1)) for n in range(1,N))        # index not shifted
assert D(q,conv(q,f,g))!=conv(q,D(q,f),g[:-1])                                    # f(1)g dropped
for k,v in cnt.items(): print(f'{v:7d}  {k}')
print('ALL PASSED',sum(cnt.values()),'exact checks; 2 wrong formulas correctly rejected')
