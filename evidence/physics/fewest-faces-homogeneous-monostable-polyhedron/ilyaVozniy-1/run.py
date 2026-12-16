# Incorporated from PR #298245 at 0f44dd6509b6271673bcdafa22bd6456d3c34f64, Apache-2.0.
# This version retains the twelve-label argument and Reshetov witness,
# accelerates sector and dual replay, and omits optional prior checks.
# New: four long-branch profiles and peak_check exclude tree 8951.
# Adds a lower certificate for the sharp section with thirteen prescribed normal directions.
# Other additions start at "Further results for thirteen faces" below.
# Earlier adaptation notices follow.
# Modified from PR #298088 (f71bc70a8daca94fc01ad74d2b3b63fb929b169b).
# Add ancestor radius tests and joined_paths for thirteen labels.
# Local modification of rongou PR #296906 (68c9e0b583e04075f1e8e98725dd719457bdf815),
# Apache-2.0. Retain the inherited checks. Add angular_history, probe, further
# and refine for extra exact tests of marked paths on thirteen labels.
"""Homogeneous monostable polyhedra. See README.md for proofs.

Adapted from PR #287308, commit 226a54c50e389d6e18e93dc790a9f2e14a65a8b4,
in lefttosolve2/open-math-agents under Apache-2.0. This revision keeps the
unrestricted lower verification and changes the Reshetov check. It
adds thirteen-label crossing profiles, a separate last test of their
unresolved boxes, coupled_routes, and a 257-face quarter-turn witness.
Uses shared face clipping and omits unrelated checks and timings.

Earlier adaptation notice from PR #287308 follows.

The twelve-label verification, including numerical choices, is adapted from
Gavin Lewis, PR #273321, commit 830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5
in open-math-agents, under Apache-2.0. Changes here specialize arithmetic and
caches, use shared exclusions on twelve and thirteen labels, retain only the
necessary numerical records, extend record 20 for additional siblings
and replace the fourteen-face check. New computations are described separately.
"""

# Adapted from Gavin Lewis, PR 273321 at 830c0d1f, Apache-2.0.
# Modified for lower exclusions only, capping decompression memory.
from functools import lru_cache, cache
from math import acos, cos, isqrt
import base64, lzma
from fractions import Fraction

S = 2**24
P = 4096

@cache
def point(i):
  # Half-angle parametrization of the upper semicircle.
  a = i if i <= P else 2*P-i
  return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

@cache
def cheb(k):
  # T and derivative as tuples of polynomial coefficients.
  f, g = [1], [0,1]
  for i in range(1, k):
    f, g = (
      g,
      [-f[0]]+[2*g[j-1]-(f[j] if j < len(f) else 0) for j in range(1, len(g)+1)],
    )
  return g, [j*y for j, y in enumerate(g) if j > 0]

@cache
def line(k, j):
  if k == 1:
    return (0, S)
  w = Fraction(j,1024)
  f, g = cheb(k)
  # cos(pi/k) < w <= 1, checked using the signs of derivative polynomials.
  if not (
    2 <= k <= 10
    and w <= 1
    and all(sum(v*w**i for i, v in enumerate(cheb(h)[1])) > 0 for h in range(2, k+1))
  ):
    raise ArithmeticError("invalid tangency")
  a = sum(v*w**i for i, v in enumerate(f))
  b = sum(v*w**i for i, v in enumerate(g))
  y = k*w**(k-1)/b
  x = w**k-a*y
  return int(x*S)+2, int(y*S)

def tangent(k, f, r):
  if k == 1:
    return 0, S
  if f < -r: f = -r
  if f > r: f = r
  index = int(1024*cos(acos(f/r)/k)+0.5)
  minimum = (0,0,1,513,725,829,887,923,947,963,974)[k]
  return line(k,minimum if index < minimum else index)

def low(L, z, x):
  (a, b, c), (d, e, f) = L
  if L[0] != L[1] and z*b >= x*a and z*e <= x*d:
    return-isqrt(z*z+x*x)-1
  first = (z*a+x*b)//c
  second = (z*d+x*e)//f
  return first if first < second else second

def high(L, z, x):
  (a,b,c),(d,e,f) = L
  if L[0] != L[1] and z*b <= x*a and z*e >= x*d:
    return isqrt(z*z+x*x)+1
  first = (-z*a-x*b)//c
  second = (-z*d-x*e)//f
  return-first if first < second else-second

class Arm:
  def __init__(self, angles, q, n, mult=1, extra=0):
    self.mult = mult
    self.extra = extra
    self.t, self.d = angles
    self.q = q
    self.n = n
    self.delta = (point(0), self.d[1])
    self.co = high(self.t, S,0)+high(self.d, S,0)
    self.cm = low(self.d, S,0)
    self.dm = high(self.d, S,0)

  @lru_cache(maxsize=130000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    low1 = (z+low(self.delta, f, -isqrt(r*r-f*f)-1))//2
    low2 = 0
    if f > 0:
      lo = min((c*S//u+self.cm)*((c*z+s*a)//u) for c, s, u in self.t)
      low2 = max(0, lo//(2*S))
    if not full:
      return low1, low2
    hi1 = (z+high(self.delta, g, isqrt(r*r-g*g)+1)+1)//2

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      # S r T_k((v.b)/r) <= A r + B (v.b).
      # AM-GM, with a freely chosen multiplier beta > 0.
      v = max(0, A*r+B*g)
      u = self.co*v//(2*S*S)+1
      beta = max(1, v*S//max(1, self.co))
      l = max(0, high(self.t, z*B+beta, b*B)+beta*self.dm//S+1+A*r)
      return min(u, l*l//(8*beta*S)+1)

    U = top(self.n-1)
    V = top(self.n-2) if self.n >= 3 else-r
    if self.mult == 0:
      W = top(self.n-3) if self.n > 3 else-r
    elif self.mult == 1:
      W = V
    elif self.mult == 2:
      W = V
      V = U
    else:
      V = W = U
    return low1, low2, hi1, U, V, W

@cache
def free_suffix(n, z, r):
  if n < 1:
    return-r
  A, B = tangent(n+1, z, r)
  return (A*r+B*z)//S+1

@cache
def rays(n, tilt, d):
  # positive and negative coordinate heights h=±H.
  out = []
  for i in range(-n, n+1):
    H = (n-abs(i))*S
    x = S*i
    z = H-tilt*i*(S//16)
    y = z*d//16
    out.append((z, x, y, isqrt(x*x+y*y+z*z)+1, H))
  return tuple(out)

@lru_cache(maxsize=60000)
def value(u, v, a, b):
  C = u*b
  D = v*a
  den = a*b
  return ((C*(C+D)+D*D)<<96)//(den*den*den)

@cache
def fan_table(n):
  # All determinants of the integer rays in one test fan.
  T = [n-abs(i-n) for i in range(2*n+1)]
  K = [i-n for i in range(len(T))]
  table = [[T[i]*K[j]-K[i]*T[j] for j in range(len(T))] for i in range(len(T))]
  return table, [u*S for u in T]

def improve(H,E,n,base,stop):
  # Same two half-fans as the endpoint interpolation in the earlier verifier.
  # Accumulate nonnegative contributions from distant cells first.
  ii=[i for i in range(2*n+1) if E[i]<H[i]]
  if len(ii)<=1:return 0
  l,r=ii[0],ii[-1]
  L,R=max(0,l-1),min(2*n,r+1)
  mid=(l+r)//2
  C,A=fan_table(n)
  best=stop
  for i in (mid,*range(mid-1,l-1,-1),*range(mid+1,r+1)):
    loss=0
    for sgn in ((1,-1)if 2*i<L+R else (-1,1)):
      if sgn==1:
        if R-i<2:continue
        point,inc,h=R,-1,i+1
      else:
        if i-L<2:continue
        point,inc,h=L,1,i-1
      c=C[i]
      a=H[i]*sgn;b=H[h]*sgn
      prev=None
      diff=False
      for j in range(point,i,inc):
        cur=H[j]
        if E[j]<cur:
          t=(a*C[j][h]+b*c[j]+n-1)//n
          if t<cur:cur=E[j]if t<E[j]else t
        change=cur!=H[j]
        if prev is not None and (diff or change):
          z=value(A[j-inc],A[j],prev,cur)-base[j if inc<0 else j-1]-1
          if z>0:
            loss+=z
            if loss>=best:break
        diff=change;prev=cur
      if loss>=best:break
    if loss<best:
      if loss==0:return 0
      best=loss
  return best


@lru_cache(maxsize=8192)
def arm(t, d, q, n, m, e):
  return Arm((t, d), q, n, m, e)

@cache
def double(i):
  c, s, r = point(i)
  return c*c-s*s,2*c*s, r*r

DIR = [(x, y) for x in (0,2, -2,4, -4,8, -8,16, -16,32, -32) for y in (0, -2, -6, -16, -40)]
SECT = [
  (0,0,0,12),
  (1,7,1,12),
  (-1, -7,1,12),
  (0,0,2,12),
  (0,0,1,12),
  (1,4,1,12),
  (-1, -4,1,12),
  (0,3,0,12),
  (0, -3,0,12),
  (0,3,1,12),
  (0, -3,1,12),
  (0,0,3,12),
  (1,2,1,12),
  (-1, -2,1,12),
  (0, -1,3,12),
  (0,1,3,12),
  (0,0,4,20),
  (0, -2,4,20),
  (0,2,4,20),
  (0,0,2,20),
  (0, -2,2,20),
  (0,2,2,20),
  (1,9,1,20),
  (-1, -9,1,20),
]
BOX = ((0,2*P),)*4+((0, P),)

class Third:
  def __init__(self, t, d, q, n, m, e):
    self.t = t
    self.radius = d
    self.q = q
    self.n = n
    self.extra = e
    self.mult = m

  @lru_cache(maxsize=80000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    lo = max(0, f*self.radius[0]//S)
    if not full:
      return 0, lo

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      return self.radius[1]*max(0, A*r+B*g)//(S*S)+1

    U = top(self.n-2)
    V = top(self.n-3)
    W = top(self.n-4) if self.n > 4 else-r
    if self.mult > 0:
      W = V
    if self.mult > 1:
      V = U
    if self.mult > 2:
      W = U
    return 0, lo,0, U, V, W

@lru_cache(maxsize=8192)
def third(t, d, q, n, m, e):
  return Third(t, d, q, n, m, e)

def skip(m, b):
  n, o, p, r, e, shared = m
  if shared:
    raise ArithmeticError("unexpected descriptor")
  return (
    (n == o and p == r and b[0][0] > b[1][1])
    or b[0][0]+b[2][0] >= 2*P
    or b[1][0]+b[3][0] >= 2*P
  )

def children(b, i):
  lo, hi = b[i]
  mid = (lo+hi)//2
  if mid == lo:
    raise ValueError("empty split")
  return [b[:i]+((x, y),)+b[i+1 :] for x, y in ((lo, mid), (mid, hi))]

@cache
def suffix11(n, z, r):
  if n >= 0:
    return free_suffix(n, z, r)
  return max(
    0,
    free_suffix(-1-n, z, r),
    max(z, (3*z+1)//2)+2*(isqrt(r*r-z*z)+1),
  )

def support11(A, B, kind, suffix=suffix11):
  for x, y in kind:
    z = -S
    x *= S//8
    y *= S//8
    r = isqrt(z*z+x*x+y*y)+1
    F = A.bounds(z, x, y, r, True)
    G = B.bounds(z, -x, y, r, True)
    h = sorted(F[2:]+G[2:]+(suffix(A.extra, z, r),)*3)[-8:]
    l = max(S, -F[2], -G[2])
    if 6*(h[7]+h[6])+3*h[5] < 5*l:
      return True
  return False

# Both signs of each sector ray share an angular calculation.
# Each output row holds the two lower bounds on the positive side,
# the corresponding two on the negative side and three upper bounds
# on that side. The third-largest bound is not used by a section test.
@lru_cache(maxsize=5000)
def paired(A,n,tilt,d,sign):
  fan=rays(n,tilt,d)
  result=[]
  if type(A) is Arm:
    t,q=A.t,A.q
    cm,dm,co=A.cm,A.dm,A.co
    dn=A.n
    two=2*S
    (c,s,u),(h,o,v)=t
    dc=c*S//u+cm
    dh=h*S//v+cm
    def top(k):
      if k==1 and g<=0:return 0
      T,B=tangent(k,(f+g)//2,r)
      a=T*r
      e=max(0,a+B*g)
      u0=co*e//(2*S*S)+1
      beta=max(1,e*S//max(1,co))
      m=max(0,high(t,z*B+beta,b*B)+beta*dm//S+1+a)
      return min(u0,m*m//(8*beta*S)+1)
    for h0,x0,y0,r,_ in fan:
      z,x,y=-h0,sign*x0,-y0
      a=low(q,x,y)
      b=high(q,x,y)
      f=max(-r,low(t,z,a))
      g=min(r,high(t,z,b))
      neg=(z+low(A.delta,f,-isqrt(r*r-f*f)-1))//2
      upper=(z+high(A.delta,g,isqrt(r*r-g*g)+1)+1)//2
      pos2=neg2=0
      if f>0:neg2=max(0,min(dc*((c*z+s*a)//u),dh*((h*z+o*a)//v))//two)
      if g<0:pos2=max(0,min(dc*((-c*z-s*b)//u),dh*((-h*z-o*b)//v))//two)
      U=top(dn-1)
      V=U if A.mult>=2 else top(dn-2) if dn>=3 else -r
      result.append((-upper,pos2,neg,neg2,upper,U,V))
  elif type(A) is Third:
    t,q=A.t,A.q
    l,m=A.radius
    dn=A.n
    for h0,x0,y0,r,_ in fan:
      z,x,y=-h0,sign*x0,-y0
      f=max(-r,low(t,z,low(q,x,y)))
      g=min(r,high(t,z,high(q,x,y)))
      mid=(f+g)//2
      c,b=tangent(dn-2,mid,r)
      U=m*max(0,c*r+b*g)//(S*S)+1
      if A.mult>1:V=U
      else:
        c,b=tangent(dn-3,mid,r)
        V=m*max(0,c*r+b*g)//(S*S)+1
      result.append((0,max(0,-g*l//S),0,max(0,f*l//S),0,U,V))
  else:
    for z,x,y,r,_ in fan:
      lo=A.bounds(z,-sign*x,y,r)
      hi=A.bounds(-z,sign*x,-y,r,True)
      result.append(lo+hi[:5])
  return result

@cache
def fan_support(n,tilt,d,suffix,extra):
  return [(z,-z//3,h,max(1,-z,suffix(extra,-z,r))) for z,x,y,r,h in rays(n,tilt,d)]

def test11(A,B,d,n=12,tilt=0,suffix=suffix11):
  H,F,G=[],[],[]
  prev=None
  u=p=0
  for P,Q,(z,minus,h,bg) in zip(paired(A,n,tilt,d,-1),paired(B,n,tilt,d,1),fan_support(n,tilt,d,suffix,A.extra)):
    L=(z,P[0],P[1],Q[0],Q[1],minus,P[2]//3,P[3]//3,Q[2]//3,Q[3]//3)
    if prev:
      v=None
      front=back=0
      for a,b in zip(prev,L):
        if a>0 and b>0 and (a>front or b>back):
          w=value(u,h,a,b)+1
          if v is None or w<v:
            v,front,back=w,a,b
      if v is None:return False
      p+=v
    prev=L
    u=h
    R=max(bg,P[4],P[6],Q[4],Q[6])
    X=R if R>P[5] else P[5]
    Y=R if R>Q[5] else Q[5]
    F.append(X)
    G.append(Y)
    H.append(X if X>Y else Y)
  _,height=fan_table(n)
  base=[value(height[i],height[i+1],H[i],H[i+1]) for i in range(2*n)]
  v=sum(base)
  if v>8*p:return True
  if v<6*p:return False
  v+=improve(H,F,n,base,8*p-v+1)
  return v>8*p or v+improve(H,G,n,base,8*p-v+1)>8*p

DIR11 = DIR.copy()
SECT11 = SECT.copy()
SECT11.extend([(s, k*s, d,12) for s in (-1,1) for d in [3,1] for k in [3,5,1]])
DIR11.extend([(x, y) for x in (-1,0,1, -2,2, -3,3) for y in (-1, -2, -3, -4, -5,0) if (x, y) not in DIR11])
SECT11.extend([(s, k*s, d,20) for s in (-1,1) for d in [3,1] for k in [3,5,2]])
SECT11.extend([(0, k,3,20) for k in [-1,1]])

def decision(data, b, weights=(20,20,10,10,14)):
  # In regular subdivisions zero always bisects the weighted widest interval.
  return next(data) or max(range(5), key=lambda i: weights[i]*(b[i][1]-b[i][0]))

class Residual11:
  def __init__(self, n):
    self.n = n

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    v = free_suffix(self.n, z, r)
    return 0,0,0, v, v, v

def replay_single11(code, data):
  m, j, k, e, cut = code
  B = Residual11(j)

  def rec(b, low_angle):
    t = (point(b[0][0]), point(b[0][1]))
    d, D = b[2]
    if low_angle:
      l = d*S//(2*P)
      u = min(D*S//(2*P), free_suffix(2, high(t, S,0), S))
      if b[0][0] > cut:
        c, s, r = point(cut)
        u = min(u, (high(t, c*S, s*S)+r-1)//r)
      if l > u:
        return
      A = third(t, (l, u), (point(0),)*2, m, k, e)
    else:
      if b[0][0]+d >= 2*P:
        return
      A = arm(t, (point(d), point(D)), (point(0),)*2, m, k, e)
    x = next(data)
    if x < 5:
      for ch in children(b, x):
        rec(ch, low_angle)
    else:
      x -= 5
      if x < len(DIR11):
        ok = support11(A, B, [DIR11[x]])
      else:
        _, tilt, _, n = SECT11[x-len(DIR11)]
        ok = test11(A, B,0, n, tilt)
      if not ok:
        raise ArithmeticError("failed single-anchor bound")

  rec(((cut,2*P),)+BOX[1:], False)
  if m == 6 and cut:
    rec(BOX, True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify11():
  if 6*free_suffix(6, -S, S) > 3*S:
    raise ArithmeticError("invalid axial limit")
  if free_suffix(6, -S, isqrt(2*S*S)+1) > S:
    raise ArithmeticError("invalid transverse limit")
  if (3*free_suffix(6, -3*S,5*S))**2 > 5*(5*S)**2:
    raise ArithmeticError("invalid norm limit")
  if set(SINGLE11) != {
    (6,3,3, -4,768),
    (8,2,3,2,2048),
  }:
    raise ArithmeticError("missing one-anchor proof")
  for m, data in SINGLE11.items():
    replay_single11(m, iter(chunks[data]))

SINGLE11 = {
  (6,3,3, -4,768): 2,
  (8,2,3,2,2048): 3,
}

@cache
def suffixX(n, z, r):
  if n == -7:  # Record 25 also allows leaves at depth three beside the anchor.
    return max(free_suffix(2,z,r),radius12(2,3,768,z,r))
  if n >= 0:
    return free_suffix(n, z, r)
  g = isqrt(r*r-z*z)+1
  if n == -2:
    return (max(100*z,145*z)+120*g+99)//100
  if n == -6:
    d = max(100*z,130*z)+83*g
    return (max(0,1000*d,65*(1184*r+1000*z+632*g))+99999)//100000
  raise ArithmeticError("bad support")

@cache
def limit12(b, cut, k):
  i, h = b[0]
  t = (point(i), point(h))
  u = min(S*b[2][1]//(2*P), free_suffix(k-1, high(t, S,0), S))
  if i > cut:
    c, s, r = point(cut)
    v = (high(t, c*S, s*S)+r-1)//r
    if high(t, S,0) <= low((double(cut),)*2, S,0):
      v = v*free_suffix(k-2, c*S//r+1, S)//S+1
    u = min(u, v)
  return u

def drop12(m, b, prev, k):
  if not prev:
    return skip(m, b)
  return b[1][0]+b[3][0] >= 2*P or limit12(b, prev, k) < S*b[2][0]//(2*P)

def check12(m, b, idx, prev, k):
  m, j, first, second, e, shared = m
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  first_arm = third if prev else arm
  if prev:
    r = (S*b[2][0]//(2*P), limit12(b, prev, k))
    m = m-k+3
  if 0 <= idx < len(DIR11):
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
    return support11(A, B, [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  if ref:
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
    B = arm(u, s, opp if ref > 0 else zero, j, second, e)
  else:
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay12(m, start, prev, k, data):
  def rec(b):
    if drop12(m, b, prev, k):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(m, b, x-5, prev, k):
      # Refine the first polar angle once where the stronger record needs it.
      if m[4] != -7 or not all(check12(m,c,x-5,prev,k) for c in children(b,0)):
        raise ArithmeticError("unproved branch")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

@cache
def radius12(k, d, w, z, r):
  if k == 0:
    return free_suffix(d, z, r)
  f = min(r, high((point(0), point(w)), z, isqrt(r*r-z*z)+1))
  if d == k:
    return max(0, f)
  return min(free_suffix(d, z, r), free_suffix(d-k, f, r))

class Gap12:
  def __init__(self, key):
    self.key = key

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    q = []
    for k, d, w, s in self.key:
      q.extend([radius12(k, d, w, z, r)]*s)
      if s < 3:
        q.extend([radius12(k, d-1, w, z, r)]*(3-s))
    return (0,0,0)+tuple(sorted(q, reverse=True)[:3])

def replay_gap12(spec, data):
  m, k, mult, start, end, res, extra = spec
  if extra in (-7,-8):
    B = Gap8(res,extra)
    extra = 0
  else:
    B = Gap12(res)

  def rec(b):
    t = tuple(point(i) for i in b[0])
    r, R = b[2]
    if k == 2:
      if b[0][0]+r >= 2*P:
        return
      A = arm(t, (point(r), point(R)), (point(0),)*2, m, mult, extra)
    else:
      l = S*r//(2*P)
      u = min(S*R//(2*P), high(t, S,0)) if k == 1 else limit12(b, end, k)
      if u < l:
        return
      A = third(t, (l, u), (point(0),)*2, m-k+3, mult, extra)
    x = next(data)
    if x < 5:
      for p in children(b, x):
        rec(p)
      return
    x -= 5
    if x < len(DIR11):
      ok = support11(A, B, [DIR11[x]], suffix=suffixX)
    else:
      _, tilt, _, n = SECT11[x-len(DIR11)]
      ok = test11(A, B,0, n, tilt, suffix=suffixX)
    if not ok:
      raise ArithmeticError("failed path test")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def facts12():
  def require(t):
    if not t:
      raise ArithmeticError("insufficient projection bound")

  def opposite(h, i, n):
    c, s, r = point(i)
    require(300*free_suffix(h, -c*S, r*S) <= n*S*r)

  def axial(h):
    return Fraction(free_suffix(h, -S, S), S)

  def ratios(i, sec, tan):
    c, s, r = point(i)
    require(c > 0 and r*1000 <= sec*c and s*1000 <= tan*c)

  opposite(5,1088,166)
  opposite(6,1472,194)
  opposite(6,1184,185)
  opposite(4,768,134)
  ratios(1088,1153,580)
  ratios(1472,1297,826)
  ratios(1184,1184,632)
  ratios(768,1073,390)
  require(3*axial(5) <= Fraction(127,100) and 3*axial(6) <= Fraction(145,100))
  require(12*axial(4)+3*axial(3) < 5)
  require(3*(2*axial(6)+2*axial(5)+axial(4)) <= 5*Fraction(130,100))
  require(3*(2*axial(5)+2*axial(4)+axial(3)) <= 5*Fraction(108,100))

def read12(encoded):
  return iter(chunks[encoded])

def verify12():
  facts12()
  for spec, data in GAP12.items():
    replay_gap12(spec, read12(data))
  for spec, data in PAIR12.items():
    m, start, prev = spec
    replay12(m, start, prev,3 if prev else 2, read12(data))

GAP12 = {
  (7,1,3,1472,0, ((0,1,0,3),),0): 9,
  (7,1,0,1184,0, ((0,1,0,3),),0): 10,
  (7,2,0,896,0, ((0,2,0,3),),0): 12,
  (7,2,3,1088,0, ((0,3,0,1),),0): 13,
  (7,2,0,1088,0, ((0,3,0,2),),0): 14,
  (7,3,0,768,1088, ((0,3,0,2),),0): 15,
  (7,3,0,768,896, ((2,4,896,2), (0,2,0,3)),0): 16,
  (7,3,3,768,1088, ((0,3,0,1), (2,3,1088,3)),0): 17,
  (7,4,3,0,768, ((0,3,0,3), (2,4,1088,3), (3,5,768,3)),0): 18,
  (6,2,0,640,0, ((0,3,0,1),), -6): 19,
  (6,3,0,0,640, ((0,3,0,1), (2,3,640,3)), -6): 20,
}

PAIR12 = {
  ((6,4,1,3,2,0),0,0): 23,
  ((6,4,3,3,2,0),768,0): 24,
  ((6,4,3,3, -7,0),0,768): 25,
  ((6,4,0,0, -2,0),0,0): 27,
}

class ReducedArm:
  def __init__(self, t, d, q, m, k, e):
    self.t = t
    self.d = d
    self.q = q
    self.extra = e
    self.m = m
    self.k = k

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    c, s, v = point(944)
    C, D = self.d
    L = 0
    if f > 0:
      h = min((c*u+s*w)*(z*u+a*w)//(n*n) for u, w, n in self.t)
      L = max(0, h*C*(v+c)//(2*v*v*S))
    if not full:
      return 0, L
    M = high(self.t, c*S, s*S)//v+1

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      V = max(0, A*r+B*g)
      beta = max(1, V*S//max(M,1))
      X = max(
        0,
        A*r+high(self.t, v*z*B+beta*c, v*b*B+beta*s)//v+1,
      )
      j = min(M*V//S+1, X*X//(4*beta)+1)
      return D*(v+c)*j//(2*v*S*S)+1

    return 0, L,0, upper(self.m-2), upper(self.m-3), upper(self.m-4)

@lru_cache(maxsize=1024)
def reduced(t, d, q, m, k, e):
  return ReducedArm(t, d, q, m, k, e)

def skip74(b, beta):
  if not beta:
    return drop12((7,4,0,0,2,0), b,944,3)
  a = point(b[0][0])
  c, s, v = point(944)
  return b[1][0]+b[3][0] >= 2*P or a[0]*c+a[1]*s <= 0

SECT74 = SECT11+[(0, t,0,25) for t in range(-1,6)]

def check74(b, idx, beta):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  left = reduced if beta else third
  r = (S*b[2][0]//(2*P), S*b[2][1]//(2*P) if beta else limit12(b,944,3))
  if 0 <= idx < len(DIR11):
    return support11(left(t, r, q,7,0,2), arm(u, s, q,4,0,2), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT74[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = left(t, r, q if not ref else zero if ref > 0 else opp,7,0,2)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,4,0,2)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay74(data):
  c, s, v = point(944)
  l, r, n = point(1664)
  if min(l, c*P-s*944) <= 0 or l*l*v*v*(P*P+944**2) > n*n*(c*P-s*944)**2:
    raise ArithmeticError("angle threshold")

  def rec(b, beta):
    if skip74(b, beta):
      return
    x = decision(data, b, (18,18,30,13,8))
    if x < 5:
      for child in children(b, x):
        rec(child, beta)
    elif not check74(b, x-5, beta):
      raise ArithmeticError("unproved 7+4 branch")

  rec(((0,1664),)+BOX[1:], False)
  rec(((1664,2*P),)+BOX[1:], True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def replay47(data):
  spec = (4,7,0,0,2,0)

  def rec(b):
    if drop12(spec, b,580,3):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(spec, b, x-5,580,3):
      raise ArithmeticError("unproved 4+7 branch")

  rec((BOX[0], (944,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify_cut12():
  replay12((6,5,0,0,2,0),0,672,3, read12(LOW12[65]))
  replay12((5,6,0,0,2,0),0,672,3, read12(LOW12[56]))
  replay47(read12(LOW12[47]))
  replay74(read12(LOW12[74]))

LOW12 = {
  65: 32,
  56: 33,
  47: 34,
  74: 35,
}

class Gap8(Gap12):
  def __init__(self, res, code):
    super().__init__(res)
    self.coeff = {-7: (148,125), -8: (160,150)}[code]

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    h, k = self.coeff
    g = isqrt(r*r-z*z)+1
    D = max(0, max(100*z, h*z)+k*g)//100+1
    q = super().bounds(z, x, y, r, True)
    return (0,0,0)+tuple(sorted(q[3:]+(D,)*3, reverse=True)[:3])

def region8():
  return ((700,2*P), (1610,2*P))+BOX[2:]

def zone8(b):
  a, u, d, v, q = (x[1] for x in b)
  return (
    b[1][0] >= (1740 if q > 500 else 1610)
    and q <= 864
    and max(a, u) <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= (4140 if q >= 640 else 4224)
  )

# Third anchor of the long arm, after a small second angle.
def outer8(z, r):
  c, s, v = point(1610)
  return z <= 0 or z*z*v*v*(P*P+1610**2) <= r*r*(P*c-1610*s)**2

@cache
def size8(a):
  u, w, n = a
  c, s, v = point(1610)
  if outer8(u, n):
    h = max(0, (v+c)*(c*u+s*w)*S//(2*v*v*n))
    return h, h+1
  j = int(S*cos(acos(u/n)/3))
  while (4*j*j*j-3*j*S*S)*n > u*S**3:
    j -= 1
  if 2*j < S:
    raise ArithmeticError("third angle")
  return j**3//(S*S), free_suffix(2, (u*S+n-1)//n, S)

@lru_cache(maxsize=50000)
def cap8(t, z, b, r, L):
  c, s, v = point(1610)
  u, w, n = t
  value = r
  for f in (1,2,3,5,8,16):
    g = f*r//2
    Z = z+(g*u+n-1)//n
    X2 = r*r-z*z+(g*g*w*w+2*g*w*b*n+n*n-1)//(n*n)
    U = isqrt(Z*Z+X2)+1
    if outer8(Z, U):
      h = max(0, (v+c)*(Z*c+(isqrt(U*U-Z*Z)+1)*s)//(2*v*v)+1)
    else:
      h = free_suffix(2, Z, U)
    value = min(value, h-g*L//S)
  return value

class Anchor8:
  def __init__(self, t, d, q):
    self.t, self.d, self.q = t, d, q
    self.extra = 1
    u, w, n = t[0]
    c, s, v = point(1610)
    self.M = size8(t[0])[1]
    self.minrad = d[0]*size8(t[1])[0]//S
    self.L = (
      d[0]*(v+c)*(c*u+s*w)//(2*v*v*n) if u*v < c*n and 20*d[0] > 13*S else 0
    )
    if outer8(u, n):
      # Numerator of the upper radial function, scaled by 2v².
      self.line = (0, (v+c)*c, (v+c)*s,2*v*v)
    else:
      A, B = tangent(3, high(t, S,0), S)
      self.line = (A, B,0, S)

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    C, D = self.d
    H = 0
    if f > 0:
      h = min(size8(p)[0]*((z*p[0]+a*p[1])//p[2]) for p in self.t)
      H = max(0, h*C//(S*S))
    d = self.minrad

    def sphere(h):
      if h*S >= d*r:
        return r
      return (h*d+isqrt((r*r-h*h)*(S*S-d*d))+S)//S

    L = -sphere(-f)
    u, w, n = self.t[0]
    if self.L and 20*(z*u+a*w) > r*n:
      L = max(L, -cap8(self.t[0], -z, -a, r, self.L))
    if not full:
      return L, H
    V = min(free_suffix(2, z, r), sphere(g))
    if self.L and 20*V > r:
      # Upper horizontal component b, matching the fixed lower angle.
      V = min(V, cap8(self.t[0], z, b, r, self.L))
    M = self.M

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      W = max(0, A*r+B*g)
      beta = max(1, W*S//M)
      U, X, Y, T = self.line
      h = max(
        0,
        A*r+(beta*U+high(self.t, T*z*B+beta*X, T*b*B+beta*Y))//T+1,
      )
      j = min(M*W//S+1, h*h//(4*beta)+1)
      return D*j//(S*S)+1

    return L, H, V, upper(6), upper(5), upper(4)

@lru_cache(maxsize=1024)
def anchor8(t, d, q):
  return Anchor8(t, d, q)

def low_skip8(b):
  u, w, n = point(b[0][0])
  c, s, v = point(1610)
  return b[1][0]+b[3][0] >= 2*P or u*c+w*s <= 0

def low_check8(b, idx):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  r = tuple(S*h//(2*P) for h in b[2])
  if 0 <= idx < len(DIR11):
    return support11(anchor8(t, r, q), arm(u, s, q,3,0,1), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = anchor8(t, r, q if not ref else zero if ref > 0 else opp)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,3,0,1)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def facts8():
  c, s, v = point(1610)
  if P*c <= 1610*s:
    raise ArithmeticError("cut angle")
  u, w, n = point(1490)
  A, B, C = [free_suffix(i, -S, S) for i in (7,6,5)]
  if 300*(2*A+2*B+C) > 5*148*S or 148*w > 125*u:
    raise ArithmeticError("simple projection")
  u, w, n = point(1600)
  if 300*A > 160*S or 160*w > 150*u:
    raise ArithmeticError("shared projection")

def replay8(higher, data):
  m = (3,8,0,0,1,0)

  def rec(b):
    if higher:
      if zone8(b) or skip(m, b):
        return
    elif low_skip8(b):
      return
    x = next(data)
    if x < 5:
      for c in children(b, x):
        rec(c)
    elif 160 <= x < 165:
      i = x-160
      pivot = next(data)+256*next(data)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("empty angle split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    else:
      ok = check12(m, b, x-5,0,2) if higher else low_check8(b, x-5)
      if not ok:
        raise ArithmeticError("unproved angular sector")

  rec(region8() if higher else ((1088,2*P), (700,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify8():
  facts8()
  for spec, data in PATH8.items():
    replay_gap12(spec, read12(data))
  for higher in (False, True):
    replay8(higher, read12(DUAL8[higher]))

PATH8 = {
  (8,1,0,1490,0, ((0,1,0,3),),0): 36,
  (8,1,3,1600,0, ((0,1,0,3),),0): 37,
  (7,2,0,1110,0, ((0,3,0,1),), -7): 38,
  (7,3,0,768,1110, ((0,3,0,1),), -7): 39,
  (7,4,0,0,768, ((0,3,0,3),), -7): 40,
  (7,2,3,1200,0, ((0,2,0,3),), -8): 41,
  (7,3,3,768,1200, ((0,2,0,3), (2,3,1200,3)), -8): 42,
  (7,4,3,0,768, ((0,3,0,3), (3,4,768,3)), -8): 43,
  (8,2,0,1336,0, ((2,3,700,1), (0,2,0,3)),0): 44,
  (8,3,0,1120,1336, ((2,3,700,1), (0,2,0,3)),0): 45,
  (8,4,0,768,1120, ((2,3,700,1), (0,2,0,3), (2,3,1336,3)),0): 46,
  (8,5,0,0,768, ((0,3,0,3), (3,4,1120,3)),0): 47,
  (8,4,0,768,1088, ((0,3,0,1), (2,3,1610,3)),0): 48,
}

DUAL8 = {
  False: 49,
  True: 50,
}

def zone(p, b):
  a, u, d, v, q = (x[1] for x in b)
  r = b[1][0]
  return (
    r >= ((1312 if q > 600 else 1088) if p == 4 else (888 if q > 600 else 672))
    and q <= (1088 if p == 4 else 1216)
    and a <= (3500 if p == 4 else 3584)
    and u <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= 4224
  )

def region(p):
  return (((580 if p == 4 else 672),2*P), ((944 if p == 4 else 672),2*P))+BOX[2:]

def fringe(p, obs):
  m = (p,11-p,0,0,0,0)

  def rec(b):
    if zone(p, b) or skip(m, b):
      return
    code = next(obs)
    if code < 5:
      for c in children(b, code):
        rec(c)
    elif 160 <= code < 165:
      i = code-160
      pivot = next(obs)+256*next(obs)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("invalid boundary split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    elif not check12(m, b, code-5,0,2):
      raise ArithmeticError(("unproved edge", p, b))

  rec(region(p))
  if next(obs, None) is not None:
    raise ArithmeticError("unused boundary")

# Dual baseline data (free integer choices, all scales explained below).
from fractions import Fraction as Rat
from math import atan, isqrt, sin, cos

QQ = 10**7
AA = 10**8
BASIS = {
  5: (
    -463735,
    (
      (-6835264,4967976),
      (-3696794,6621279),
      (-646996,6772502),
      (1998728,5743766),
      (3892880,3806506),
    ),
    (
      (-7007369, -4254396),
      (-4054455, -6250762),
      (-1193330, -6876025),
      (1407985, -6420324),
      (3446666, -5089478),
      (4706734, -3063272),
    ),
  ),
  4: (
    -1419814,
    (
      (-6564298,5681005),
      (-3151960,6870944),
      (117549,6346334),
      (2714406,4549141),
    ),
    (
      (-7092412, -3534134),
      (-4255421, -5817040),
      (-1533616, -6798426),
      (977775, -6785555),
      (3055719, -5924047),
      (4505296, -4387152),
      (5166406, -2298493),
    ),
  ),
}
BASIS[3] = (
  -2461104,
  ((-6128350,6379270), (-2300603,6840701), (1120472,5312838)),
  (
    (-7104361, -2787143),
    (-4328413, -5344798),
    (-1704334, -6625441),
    (711372, -6966953),
    (2773324, -6489693),
    (4299917, -5328037),
    (5171734, -3628967),
    (5252001, -1487643),
  ),
)

def demand(b):
  if not b:
    raise ArithmeticError("failed dual geometry check")

def updiv(a, b):
  return-((-a)//b)

def raybox(a, b):
  return (point(a), point(b))

def baseline(p, i, W, n):
  # Return polygonal boundary of the unit sublevel, clipped to u>=0.
  _, f, g = BASIS[p]
  demand(p in (3,4,5) and len(f) == p and len(g) == 11-p)
  forms = [
    (0,70*QQ),
    (0, -70*QQ),
    tuple((a+b)*100 for a, b in zip(f[-1], g[-1])),
  ]
  for j, r in enumerate((f, g)):
    w = W if i == j else 84
    demand(w >= 84)
    forms.extend(((a+c)*w, (b+d)*w) for (a, b), (c, d) in zip(r, r[1:]))
  forms = sorted(set(forms), key=lambda r: (r[1], -r[0]))
  out = []
  for a, b in forms:
    if out and out[-1][1] == b:
      continue
    while len(out) >= 2:
      l, x = out[-2]
      m, y = out[-1]
      if (l-m)*(b-y) < (m-a)*(y-x):
        break
      out.pop()
    out.append((a, b))
  K = 200*QQ
  pt = [(Rat(0), Rat(K, out[0][1]))]
  for (a, b), (c, d) in zip(out, out[1:]):
    det = a*d-b*c
    demand(det > 0)
    pt.append((Rat((d-b)*K, det), Rat((a-c)*K, det)))
  pt.append((Rat(0), Rat(K, out[-1][1])))
  for u, x in pt:
    demand(max(a*u+b*x for a, b in forms) == K and u >= 0)
  # The common baseline already dominates the root on the negative half.
  demand(abs(BASIS[p][0]) < QQ//4)
  return [
    (u+(v-u)*j/n, x+(y-x)*j/n) for (u, x), (v, y) in zip(pt, pt[1:]) for j in range(n)
  ]+pt[-1:]

def weights(T):
  z = []
  for (a, x), (b, y) in zip(T, T[1:]):
    D = (a*y-b*x)/12
    d = 2*a*b
    demand(D > 0)
    z.append((D*(3*a*a+d+b*b), D*(a*a+d+3*b*b)))
  return z

def ff(x):
  return (x.numerator*AA)//x.denominator

from bisect import bisect_right

class Chords:
  def __init__(self,V,n):
    self.V=V
    self.n=n
    self.memo={}
    demand((len(V)-1)%n==0)

  def table(self,i,m):
    key=i,m
    if key in self.memo:return self.memo[key]
    u,x,d=self.V[i]
    v,y,e=self.V[m]
    h=u*y-v*x
    demand(h>0)
    out=[]
    for a,b,f in self.V[m+1:]:
      den=(u*b-a*x)*e
      if i==0 and a==0 and u==0 and x*b<0:
        demand(m+1+len(out)==len(self.V)-1)
        # The two horizontal endpoint rays are opposite and cannot both be active.
        break
      demand(den>0)
      num=h*f+(v*b-a*y)*d
      q=num*AA//den
      demand(not out or out[-1]<=q)
      out.append(q)
    self.memo[key]=out
    return out

  def intervals(self,ids,upper):
    # A nonempty run of active knots contains a vertex of the unsubdivided polygon.
    n=self.n
    end=ids[-1]
    for i in ids:
      start=(i+n-1)//n*n
      if start>end:break
      j=end
      for m in range(start,end+1,n):
        if m>j:break
        cap=upper.get(m,0)
        if cap<AA:
          j=m-1
          break
        if m>i and m<j:
          j=min(j,m+bisect_right(self.table(i,m),cap))
      if j>=start:
        yield i,start,j


chords={}
from math import gcd,lcm

def primitive(u,x,d):
  g=gcd(u,x,d)
  return u//g,x//g,d//g

def integral(a,b):
  # Homogeneous (u,x,d) means (u/d,x/d).
  # Both weights have the same denominator 12*(d*e)^3.
  u,x,d=a
  v,y,e=b
  h=u*y-v*x
  demand(h>0)
  A,B=u*e,v*d
  q=A*A+B*B+2*A*B
  return h*(q+2*A*A),h*(q+2*B*B),12*(d*e)**3

@cache
def factors(p,i,W,n):
  V=[]
  for u,x in baseline(p,i,W,n):
    d=lcm(u.denominator,x.denominator)
    V.append((u.numerator*(d//u.denominator),x.numerator*(d//x.denominator),d))
  chords[p,i,W,n]=Chords(V,n)
  coeff=[integral(a,b) for a,b in zip(V,V[1:])]
  I=sum(Rat(q+r,d) for q,r,d in coeff)
  L=[(0,1)]+[(4*r,d) for q,r,d in coeff]
  R=[(4*q,d) for q,r,d in coeff]+[(0,1)]
  rows=[]
  fac=100*QQ
  for a,b in BASIS[p][1+i]:
    T=[primitive(u*fac,x*fac,max(d*fac,(a*u+b*x)*W)) for u,x,d in V]
    U=X=C=0
    D=1
    before=[]
    after=[]
    for j,(u,x,d) in enumerate(V):
      l,h=L[j]
      g,k=R[j]
      # U/D, X/D, C/D are the exact running sums.
      t=D*h*d
      before.append((AA*(l*u*D-U*h*d)//t, AA*(l*x*D-X*h*d)//t, AA*(-l*D-C*h)//(D*h)+5))
      t=D*k*d
      after.append((AA*(g*u*D+U*k*d)//t, AA*(g*x*D+X*k*d)//t, AA*(-g*D+C*k)//(D*k)+5))
      if j==len(coeff):break
      q,r,f=integral(T[j],T[j+1])
      w,y,e=T[j]
      z,bx,m=T[j+1]
      aa,bb,cc=coeff[j]
      F=f*e*m
      u1=4*(q*w*m+r*z*e)
      x1=4*(q*y*m+r*bx*e)
      c1=-5*(q+r)*e*m
      G=lcm(F,cc)
      k=G//F
      u1*=k
      x1*=k
      c1=c1*k+(aa+bb)*(G//cc)
      h=gcd(D,G)
      l=D//h
      k=G//h
      U=U*k+u1*l
      X=X*k+x1*l
      C=C*k+c1*l
      D*=k
      h=gcd(U,X,C,D)
      U//=h
      X//=h
      C//=h
      D//=h
    rows.append((before,after))
  return ff(I),[(AA*u//d,AA*x//d) for u,x,d in V],rows

def lift(u, x, t, d):
  # Common integer projection coordinates in units of AA^{-1}.
  z = -u*QQ-t*x
  return z//QQ, x, z*d//(QQ*QQ)

def active(b, q, s, t, d, V, n, stride):
  l, h, u, v = b
  T = raybox(l, h)
  rr = high(T, S,0)+high(raybox(u, u), S,0)
  J = [[] for _ in range(n)]
  peaks = [{} for _ in range(n)]
  for j, (a, g) in enumerate(V):
    z, x, y = lift(a, g, t, d)
    R = isqrt(z*z+x*x+y*y)+1
    f = high(T, z, high(q, x*s, y))
    if (z+R) >= 2*(AA-9):
      J[0].append(j)
      if j%stride==0:peaks[0][j]=(z+R)//2+9
    for k in range(1, n):
      A, B = tangent(k, f, R)
      val = max(0, A*R+B*f)
      if val*rr >= 2*(AA-9)*S*S:
        J[k].append(j)
        if j%stride==0:peaks[k][j]=val*rr//(2*S*S)+9
  return J,peaks

@lru_cache(maxsize=1)
def projection_table(t,d,q,s):
  # Reuse the projected vectors throughout one side of one angle cell.
  return {}

def charges(p, i, b, q, d, W, n):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  th, di = raybox(l, h), raybox(u, v)
  I, V, rows = factors(p, i, W, n)
  idx,peaks = active(b, q, s, t, d, V, len(rows),n)
  polygon=chords[p,i,W,n]
  result = [-I]*4

  # Scaled upper cosines for both values at each boundary
  def cs(idx):
    c, r, m = point(idx)
    return updiv(c*S, m)

  D0, D1 = cs(u), cs(v)
  c0, c1 = cs(l), cs(h)
  f0, g0, w0 = th[0]
  f1, g1, w1 = th[1]
  tc = point((l+h)//2)
  projections = projection_table(t,d,q,s)
  if len(projections)>150000:
    projections.clear()
  T2 = (h-l)**2
  D2 = (v-u)**2
  for k, ids in enumerate(idx):
    if not ids:
      continue
    first, last = rows[k]
    keep=set(ids)
    a0 = a1 = a2 = a3 = 0
    for ix,left,right in polygon.intervals(ids,peaks[k]):
      u0, x0, z0 = first[ix]
      for j in range(left,right+1):
        if j not in keep:continue
        u1, x1, z1 = last[j]
        key = (u0+u1, x0+x1)
        entry = projections.get(key)
        if entry is None:
          z,x,y = lift(key[0],key[1],t,d)
          R = isqrt(z*z+x*x+y*y)+1
          Y = high(q,s*x,y)
          projections[key] = z,R,Y
        else:
          z,R,Y = entry
        C = z0+z1+3
        if k == 0:
          a0 = max(a0, C+(z+R+1)//2)
          continue
        f = (tc[0]*z+tc[1]*Y)//tc[2]
        A, B = tangent(k, f, R)
        VR = A*R
        # A,B and the following affine upper support values carry factor S.
        j0 = -((-f0*z-g0*Y)//w0)
        j1 = -((-f1*z-g1*Y)//w1)
        H0 = VR+B*j0
        H1 = VR+B*j1
        if H0 < 0: H0 = 0
        if H1 < 0: H1 = 0
        if th[0] != th[1] and z*g0 <= Y*f0 and z*g1 >= Y*f1:
          F = isqrt(z*z+Y*Y)+1
        else:
          F = j1 if j1 > j0 else j0
          if F < 0: F = 0
        G = high(th, Y, -z)
        if G < 0: G = 0
        H = VR+B*F
        E = H+2*B*(F+G)
        # 4*P*P*S = 2^50, 2*S*S = 2^49.
        C += ((E*T2+H*D2)>>50)+2
        b0 = C+((H0*(c0+D0))>>49)
        b1 = C+((H0*(c0+D1))>>49)
        b2 = C+((H1*(c1+D0))>>49)
        b3 = C+((H1*(c1+D1))>>49)
        if b0 > a0: a0 = b0
        if b1 > a1: a1 = b1
        if b2 > a2: a2 = b2
        if b3 > a3: a3 = b3
    if not k:
      a1 = a2 = a3 = a0
    mult = 2 if p == 3 and i == 1 and k == 0 else 1
    result = [a+mult*b for a, b in zip(result, (a0, a1, a2, a3))]
  return result

def cap_positive(p, i, b, q, d, angles):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  corners = [(point(a), point(c)) for a in (l, h) for c in (u, v)]
  # Consecutive rays and one fixed majorization choice per sector.
  rays = [(1,0)]+angles+[(-s*t, QQ)]
  Y = [0]*4
  last = None
  for j, (jz, jx) in enumerate(rays):
    z, x, y = QQ*jz, QQ*jx, d*jz
    H = z+t*s*jx
    if H < 0 or x < 0:
      return None
    R = isqrt(z*z+x*x+y*y)+1
    A = low(q, x, y)
    demand(z*z+A*A <= R*R)
    data = []
    for (ct, st, nt), (cd, sd, nd) in corners:
      f = (z*ct+A*st)//nt
      g = (f*cd-(isqrt(max(0, R*R-f*f))+1)*sd)//nd if f > 0 else-R
      V = (z+g)//2 if g >= 0 else 0
      W = (f*(ct*nd+cd*nt))//(2*nt*nd) if f > 0 else 0
      data.append((z, V, W))
    if last is not None:
      U, X, m = last
      D = U*x-X*H
      if D <= 0:
        return None
      idx = (
        0
        if j == 1
        else 2
        if j == len(rays)-1 and not (p == 3 and i == 0 and len(angles) > 1 and h > 3190)
        else 1
      )
      for k in range(4):
        a, bb = m[k][idx], data[k][idx]
        if min(a, bb) <= 0:
          return None
        e, f = U*bb, H*a
        Y[k] += updiv(8*AA*D*(e*e+e*f+f*f),3*(a*bb)**3)
    last = (H, x, data)
  return Y

def probes(p, i, b, q, d):
  # These choices affect tightness only. Signs and ordering are checked.
  l, h, u, v = b
  a = atan(l/P)+atan(h/P)
  e = atan(u/P)+atan(v/P)
  if a > e:
    a0 = (a+e)/2
    if p == 3 and i == 0 and h > 3190:
      a = min(a,1.30)
    yield [
      (
        round(QQ*cos(a0+(a-a0)*j/4)),
        round(QQ*sin(a0+(a-a0)*j/4)),
      )
      for j in range(5)
    ]
  sn, cs = sin(a), cos(a)
  w0 = (2/(cs+cos(e))-cs-d/QQ*sn*sin(q))/(sn*cos(q))
  if w0 > 0:
    yield [(QQ, max(1, round(QQ*w0)))]

def capcost(p, i, b, c, e, w, n):
  q = raybox(c, e)
  qa = atan(c/P)+atan(e/P)
  d = round(0.65*qa*QQ)
  demand(0 <= d <= QQ)
  marks = charges(p, i, b, q, d, w, n)
  score = None
  for angles in probes(p, i, b, qa, d):
    z = cap_positive(p, i, b, q, d, angles)
    if z:
      m = max(x+y for x, y in zip(z, marks))
      score = m if score is None else min(score, m)
  if score is None:
    raise ArithmeticError("invalid probes")
  return score

def rectcap(p, i, c, box):
  l, h, u, v = box
  if p == 3:
    l = max(l, (1610 if c < 500 else 1740) if i else 700)
    maxsum = 4320 if not i else (4224 if c < 640 else 4140)
    h = min(h,3584, maxsum-u)
    v = min(v,1408, maxsum-l)
    if h >= l and v >= u:
      return l, h, u, v
    return None
  threshold = (1312 if c >= 600 else 1088) if p == 4 else (888 if c >= 600 else 672)
  l = max(l, threshold if i else (580 if p == 4 else 672))
  h = min(h, (3500 if p == 4 and not i else 3584),4320-96*i-u)
  v = min(v,1408,4320-96*i-l)
  if h >= l and v >= u:
    return l, h, u, v

def subdual(box, axis):
  a, r, b, s = box
  if axis == 0:
    t = (a+r)//2
    demand(a < t < r)
    return ((a, t, b, s), (t, r, b, s))
  t = (b+s)//2
  demand(b < t < s)
  return ((a, r, b, t), (a, r, t, s))

def qcuts(p):
  if p == 3:
    return [0,64,128,192,256,320,384,448,500,568,640,712,784,864]
  return [0,64,128,192,256,320,384,448,512,600,680,760,840,920,1000]+(
    [1088,1152,1216] if p == 5 else [1044,1088]
  )

def dualbound(p, i, c, e, tree):
  def rec(box):
    b = rectcap(p, i, c, box)
    if b is None:
      return-10000*AA
    k = next(tree)
    if k < 2:
      return max(rec(child) for child in subdual(box, k))
    k -= 2
    w = 84+2*(k%16)
    n = 2*(k//16)
    demand(n > 0)
    return capcost(p, i, b, c, e, w, n)

  return rec((0,4096,0,2048))

def jointcheck(p, stream):
  markers = qcuts(p)
  if p == 3:
    demand(markers[0] == 0 and markers[-1] == 864 and 500 in markers and 640 in markers)
  else:
    demand(markers[0] == 0 and markers[-1] == (1088 if p == 4 else 1216) and 600 in markers)
  demand(2*P == 8192 and len(BASIS[p][1]) == p and len(BASIS[p][2]) == 11-p)
  base = factors(p,0,84,1)[0]+1
  for c, e in zip(markers, markers[1:]):
    demand(e > c)
    scores = [dualbound(p, i, c, e, stream) for i in range(2)]
    if base+sum(scores) >= 0:
      raise ArithmeticError(("unsupported rectangle", p, c, e, scores))
  if next(stream, None) is not None:
    raise ArithmeticError("unused dual tree")

def checkdual():
  for p in (4,5):
    fringe(p, iter(chunks[BROAD[p]]))
  for p in (3,4,5):
    jointcheck(p, iter(chunks[FOCUS[p]]))

BROAD = {
  4: 51,
  5: 52,
}
FOCUS = {
  3: 53,
  4: 54,
  5: 55,
}

def verify_paths12(covered):
  """Check the twelfth layer of rooted blocker trees."""
  from functools import cache
  from math import isqrt
  from fractions import Fraction
  from collections import defaultdict
  from itertools import chain

  S = 1<<22
  P = 4096

  @cache
  def trees(n):
    out = []

    def rec(v, lo, m):
      if m == 0:
        out.append(v)
        return
      for j in range(lo, m+1):
        for t in trees(j):
          if v and j == lo and t < v[-1]:
            continue
          rec(v+(t,), j, m-j)

    rec((),1, n-1)
    return tuple(sorted(out))

  def parents(T):
    p = [-1]

    def rec(t, i):
      for v in t:
        k = len(p)
        p.append(i)
        rec(v, k)

    rec(T,0)
    return p

  def lab(p, j):
    dep = [0]
    for u in p[1:]:
      dep.append(dep[u]+1)
    s = {0}
    while j:
      s.add(j)
      j = p[j]

    def tag(i):
      j = i
      while j not in s:
        j = p[j]
      return dep[j], dep[i]-dep[j]

    return tuple(sorted(map(tag, range(len(p)))))

  @cache
  def point(i):
    a = i if i <= P else 2*P-i
    return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

  def low(L, z, x):
    (a, b, c), (d, e, f) = L
    if z*b >= x*a and z*e <= x*d:
      return-isqrt(z*z+x*x)-1
    p = (z*a+x*b)//c
    q = (z*d+x*e)//f
    return p if p < q else q

  def high(L, z, x):
    return-low(L, -z, -x)

  def cheb(k, q):
    d = [Fraction(0), Fraction(1)]
    for j in range(1, k+1):
      d.append(2*q*d[-1]-d[-2])
    if not min(d[1 : k+1]) > 0:
      raise ArithmeticError("bad angle")
    return d

  @cache
  def line(k, j):
    q = Fraction(j,512)
    if not 0 < q <= 1:
      raise ArithmeticError("bad cosine")
    d = cheb(k, q)
    b = q**(k-1)/d[k]
    a = q**k-(d[k+1]-q*d[k])*b
    return int(a*S)+2, int(b*S)

  @cache
  def first_q(k, m):
    # For q=j/m, use only values with a positive Chebyshev sequence up to k.
    for j in range(1, m+1):
      a, b = 0,1
      for _ in range(2, k+1):
        a, b = b,2*j*b-m*m*a
        if b <= 0:
          break
      else:
        return j
    raise ArithmeticError("empty angle range")

  @cache
  def normal(k, s):
    # Binary search near cos(arccos(s/4096)/k). Every returned line
    # is independently validated by the strict positivity check in cheb.
    low = first_q(k,512)
    high = 512
    while low < high:
      m = (low+high)//2
      a, b = 1, m
      for _ in range(2, k+1):
        a, b = b,2*m*b-512**2*a
      if 4096*b < s*512**k:
        low = m+1
      else:
        high = m
    return line(k, low)

  from functools import lru_cache
  @lru_cache(maxsize=131072)
  def upper(k, t, u):
    if k == 1:
      return max(0, u)
    if t <= 0:
      return 0
    if u > t: u = t
    if u < -t: u = -t
    A, B = normal(k, ((u<<12)+(t>>1))//t)
    val = ((A*t+B*u)>>22)+1
    return val if val>0 else 0

  @cache
  def green(k, j):
    q = Fraction(j,256)
    d = cheb(k, q)

    def floor(x):
      return (x*S).__floor__()

    E = (floor(d[k-1]), floor(2/q**k), floor(-d[k+1]/q**(2*k)))
    balls = []
    for i in range(1, k):
      balls.append(
        (
          floor(q**i*d[k-i]/d[k]),
          floor(q**(i-k)*d[i]/d[k]),
          1+floor(q**(2*i)*d[i]*d[k-i]/d[k]**2),
        )
      )
    return E, balls

  @cache
  def nodes(k):
    return tuple(range(first_q(k,256)+1,257,5))+(256,)

  def upper_quad(a, b, c, l, h):
    val = max(b*l*S+c*l*l, b*h*S+c*h*h)
    if c < 0 and 2*c*l+b*S >= 0 >= 2*c*h+b*S:
      val = b*b*S*S//(-4*c)
    return a+val//(S*S)+7

  class Bounds:
    def __init__(self, k, box, level):
      l, h, r, t = box
      self.k = k
      self.box = box
      self.ang = [point(l), point(h)]
      self.valid = True
      self.memo = {}
      self.rop = {}
      self.lens = [[] for _ in range(k+1)]
      co = high(self.ang, S,0)
      if upper(k, S, co) < r:
        self.valid = False
        return
      self.xhi = co*(t if co >= 0 else r)//S+1
      self.rmax = [S]*(k+1)
      self.rmax[k] = t
      for j in nodes(k):
        (a, b, c), balls = green(k, j)
        val = upper_quad(a, b*co//S+1, c, r, t)
        if val < 0:
          self.valid = False
          return
        for i, (A, B, C) in enumerate(balls,1):
          R = isqrt(C*val)+4
          M = isqrt(A*A+2*A*B*self.xhi//S+(B*t//S+1)**2+2)+1+R
          self.rmax[i] = min(self.rmax[i], M)
          self.lens[i].append((A, B, R))
      if level < 3:
        for i in range(1, k):
          self.lens[i] = sorted(self.lens[i], key=lambda v: v[2])[:4]+self.lens[i][-1:]

    def chain(self, z, x):
      rr = isqrt((z*z+x*x)*S*S)+1
      hi = [S*z]
      lo = [S*z]
      k = self.k
      u = high(self.ang, z*S, x*S)
      v = low(self.ang, z*S, x*S)
      r, t = self.box[-2:]
      b = u*(t if u > 0 else r)//S+1
      a = v*(r if v > 0 else t)//S
      for j in range(1, k):
        cap = upper(j+1, rr, z*S)
        q, h = cap, None
        for A, B, R in self.lens[j]:
          p0, p1 = A*z, R*rr
          l = p0+((B*a-p1)>>22)
          v = p0+((B*b+p1)>>22)+1
          if h is None or l > h: h = l
          if v < q: q = v
        hi.append(q)
        lo.append(h)
      hi.append(b)
      lo.append(a)
      return lo, hi, rr

    def vect(self, z, x):
      if (z, x) not in self.memo:
        self.memo[z, x] = self.chain(z, x)
      return self.memo[z, x]

    def values(self, z, x, labels):
      lo, hi, rr = self.vect(z, x)
      cache = self.rop.setdefault((z, x), {})

      def bound(i, j):
        if j == 0:
          return hi[i]
        if (i, j) not in cache:
          v = upper(j+i+1, rr, hi[0])
          if i:
            v = min(v, upper(j+1, rr*self.rmax[i]//S+1, hi[i]))
          cache[i, j] = v
        return cache[i, j]

      return {c: bound(*c) for c in labels}

    def lower(self, z, x):
      lo, hi, _ = self.vect(z, x)
      return lo+[-h//3 for h in hi]

  def captest(B, groups, rays):
    labels = set(a for g in groups for a in g)
    for z, x in rays:
      m = max(B.lower(-z, -x))
      h = B.values(z, x, labels)

      def keep(g):
        a, b, c = sorted((h[i] for i in g))[-3:]
        return (a+2*b+2*c)*3 >= 5*m

      groups = [g for g in groups if keep(g)]
      if not groups:
        break
    return groups

  def value(u, v, a, b):
    C = u*b
    D = v*a
    return (C*C+C*D+D*D)*(1<<132)//((a*b)**3)

  @cache
  def shorten(g):
    return tuple(
      sorted(
        a
        for a in set(g)
        if not any(b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g)
      )
    )

  @cache
  def rays(n, tilt):
    return tuple((16*(n-abs(i))-tilt*i,16*i,16*(n-abs(i))) for i in range(-n, n+1))

  def test(B, groups, n, tilt):
    C = rays(n, tilt)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        v = min((value(u, v, a, b)+1 for a, b in zip(lo, last) if a > 0 and b > 0), default=None)
        if v is None:
          return groups
        p += v
      last = lo
      v = u
    gs = defaultdict(list)
    for g in groups:
      gs[shorten(g)].append(g)
    labels = set(a for g in gs for a in g)
    H = [B.values(-z, -x, labels) for z, x, _ in C]
    rem = []
    for sub, G in gs.items():
      m = [max(1, max(h[a] for a in sub)) for h in H]
      v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
      if v <= 8*p:
        rem.extend(G)
    return rem

  # Initial centered bins
  main = [
    (-1,0),
    (-4, -1),
    (-2, -1),
    (-1, -1),
    (-1, -2),
    (-1, -4),
    (0, -1),
    (1, -4),
    (1, -2),
    (1, -1),
    (-8,1),
    (-4,1),
    (-2,1),
  ]
  more = [(-8, x) for x in range(-19,21,2)]+[(x, -8) for x in range(-6,9,2)]

  @cache
  def gap(a, b, c, d):
    if a > d:
      a, b, c, d = c, d, a, b
    if b >= c:
      return S
    x, y, z = point(b)
    u, v, w = point(c)
    return (S*(x*u+y*v))//(z*w)+1

  @cache
  def reaches(r, box):
    a, b, c, d = box
    return 3*upper(r+1, d, d*gap(a, b,2*P,2*P)//S+1) >= S

  start = (0,2*P, S//3, S)

  def children(box):
    a, b, c, d = box
    if (b-a)*S > P*(d-c)*3//2:
      m = (a+b)//2
      return ((a, m, c, d), (m, b, c, d))
    m = (c+d)//2
    return ((a, b, c, m), (a, b, m, d))

  class Crossing(Bounds):
    def __init__(self, k, b, cuts):
      l, h, r, t = b
      c = low((point(l), point(h)), S,0)
      self.valid = False
      if c*(r if c > 0 else t) > cuts[k]*S:
        return
      if c > 0:
        t = min(t, cuts[k]*S//c+1)
      t = min(t, upper(k, S, high((point(l), point(h)), S,0)))
      if t < r:
        return
      super().__init__(k, (l, h, r, t),1)
      if not self.valid:
        return
      self.slow = max(0, low(self.ang,0, S))
      self.shigh = high(self.ang,0, S)
      self.r = r
      self.I = [(i, k-i, self.rmax[i], cuts[i], isqrt(S*S-cuts[i]**2)+1) for i in range(1, k)]
      for z, x in [(1,0), (0,1)]:
        lo, hi, _ = self.vect(z, x)
        if any(a > b for a, b in zip(lo, hi)):
          self.valid = False
          return

    def chain(self, z, x):
      lo, hi, rr = super().chain(z, x)
      g = low(self.ang, -abs(x)*S, (z if x >= 0 else-z)*S)
      for i, h, m, u, t in self.I:
        y = min(t, m)*abs(x)
        lo[i] = max(lo[i], min(z*u, z*m)-y)
        hi[i] = min(hi[i], max(z*u, z*m)+y)
        N = min(g*u, g*m)+(h*self.r-(h-1)*m)*abs(x)*S
        if N > 0 or self.slow or (N == 0 and x == 0):
          w = N//(self.shigh if N >= 0 else self.slow)
          if x >= 0:
            lo[i] = max(lo[i], w)
          else:
            hi[i] = min(hi[i], -w)
      return lo, hi, rr

  @cache
  def arcs(i, c):
    ans = []
    for a in range(0, P, P//80):
      b = min(P, a+P//80)
      L = (point(a), point(b))
      z = high(L, S,0)
      m = min(S, upper(i, S, z))
      if m*z < c*S:
        continue
      ans.append((m, L))
    return ans

  @cache
  def off(i, j, c, z, x):
    norm = isqrt((z*z+x*x)*S*S)+1
    return max(
      (upper(j+1, norm, high(L, z*S, abs(x)*S))*m//S+1 for m, L in arcs(i, c)), default=0
    )

  class Grouped(Crossing):
    def __init__(self, k, b, cut):
      self.cut = cut
      super().__init__(k, b, cut)

    def values(self, z, x, labels):
      h = super().values(z, x, labels)
      for i, j in labels:
        if 0 < i < self.k and j > 0:
          h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
      return h

  def tailcap(B, groups):
    k = B.k
    r, t = B.box[2:]
    c = low(B.ang, S,0)
    L = max(S, c*S//t)
    hi = {}
    for i, j in set(chain.from_iterable(groups)):
      if i == k:
        v = upper(j+1, S, -S)
      else:
        h = k-i
        m = B.rmax[i]
        u = (h-1)*m-h*r if i else-c
        v = min(upper(j+1, m, u), upper(i+j+1, S, -c))
        v = v*S//r+1
      hi[i, j] = v

    def keep(g):
      a, b, c = sorted(hi[p] for p in g)[-3:]
      return 3*(a+2*b+2*c) >= 5*L

    return [g for g in groups if keep(g)]

  # Unsigned little-endian data: witness multipliers, instruction table and stream.
  import struct

  raw = chunks[-1]
  TEMPLATES = {}
  cursor = 0
  for k in range(2,8):
    count = raw[cursor]
    cursor += 1
    row = struct.Struct("<" + str(3*k-2) + "H")
    TEMPLATES[k] = list(row.iter_unpack(raw[cursor : cursor+count*row.size]))
    cursor += count*row.size
  length = raw[cursor]
  table = struct.unpack_from("<" + str(length) + "H", raw, cursor+1)
  data = (table[i] for i in raw[cursor+1+length*2 :])
  from fractions import Fraction as Fr

  def inverse(X):
    n = len(X)
    M = [list(map(Fr, row))+[Fr(i == j) for i in range(n)] for j, row in enumerate(X)]
    for j in range(n):
      p = M[j][j]
      if p <= 0:
        raise ArithmeticError("not positive definite")
      U = [v/p for v in M[j]]
      for i in range(n):
        q = M[i][j]
        M[i] = [a-q*b for a, b in zip(M[i], U)] if i != j else U
    return [row[n:] for row in M]

  @cache
  def lengths(k, cuts):
    out = []
    g = 10**10
    for row in TEMPLATES[k]:
      a = list(map(Fr, row[:k]))
      nu = list(map(Fr, row[k : 2*k-1]))
      t = row[2*k-1 :]
      l = [Fr(v, sum(t)) for v in t]
      if min(a+nu+l) < 0:
        raise ArithmeticError("negative multiplier")
      U = inverse(
        [
          [a[i] if i == j else-a[max(i, j)]/2 if abs(i-j) == 1 else 0 for j in range(k-1)]
          for i in range(k-1)
        ]
      )
      A = nu.copy()
      A[0] += a[0]
      B = [Fr(0)]*(k-1)
      B[-1] = a[-1]

      def dot(x, y):
        return sum(u*v*U[i][j] for i, u in enumerate(x) for j, v in enumerate(y))

      V = dot(l, l)
      α = dot(A, l)/2
      β = dot(B, l)/2
      C = V*(dot(A, A)/4-sum(v*p for v, p in zip(nu, cuts[1:k]))/S)
      D = V*dot(A, B)/2
      E = V*(dot(B, B)/4-a[-1])
      out.append(tuple(v*g//1 for v in (α, β, C, D, E)))
    return tuple(out)

  class Extended(Grouped):
    def __init__(self, k, b, cuts):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.ext = []
      self.extension_cache = {}
      if not selected or k not in TEMPLATES:
        return
      r, t = self.box[2:]
      cen = (r+t)//2
      a, c, f = point((self.box[0]+self.box[1])//2)
      x = cen*a//f
      g = 10**10
      for index, (A, B, C, D, E) in enumerate(lengths(k, tuple(cuts))):
        N = C+(D*x)//S+E*cen*cen//(1<<44)
        rho = isqrt(max(g*g//1000000, N*g))
        # Affine upper bound on the radius by AM-GM.
        d = D*g//(2*rho)
        e = E*g//(2*rho)
        h = ((C+4)*g+rho*rho)//(2*rho)+8
        self.ext.append((A, B, d, e, h))

    def extra(self, z, x):
      if (z,x) in self.extension_cache:
        return self.extension_cache[z,x]
      norm = isqrt((z*z+x*x)*S*S)+1
      g = 10**10
      r, t = self.box[2:]
      lo = []
      for A, B, d, e, h in self.ext:
        w = low(self.ang, (B*z)*S-d*norm, B*x*S)
        u = e*norm
        p = w<<22
        v, vt = (p-u*r)*r, (p-u*t)*t
        if vt < v: v = vt
        if u < 0 and 2*u*t <= p <= 2*u*r:
          v = p*p//(4*u)
        lo.append(((A*z<<22)+(v>>44)-h*norm)//g)
      self.extension_cache[z,x] = lo
      return lo

    def lower(self, z, x):
      h = super().lower(z, x)
      if self.ext:
        h.extend(self.extra(z, x))
        h.extend(v//3 for v in self.extra(-z, -x))
      return h

  def apex(u, v, a, b, d):
    A = u*b
    B = v*a
    return (A*A+A*B+B*B)*(1<<132)*d//((a*b)**3)+1

  def above(H, G, u, v):
    # Upper convex envelope of linear endpoint lower bounds.
    a = max(H)
    d = max(G)
    if a <= 0 or d <= 0:
      return None
    i = H.index(a)
    j = G.index(d)
    if G[i] == d:
      return value(u, v, a, d)+1
    g = G[i]
    h = H[j]
    hull = []
    for p, q in sorted(((l, r) for l, r in zip(H, G) if l >= h and r >= g), reverse=True):
      if hull and q <= hull[-1][1]:
        continue
      while len(hull) >= 2:
        (x, y), (z, t) = hull[-2:]
        if (x-z)*(q-t) < (z-p)*(t-y):
          break
        hull.pop()
      hull.append((p, q))
    l, r = 1,0
    u0 = u
    z0 = a
    s = 0
    for (a, b), (c, e) in zip(hull, hull[1:]):
      L = e-b
      R = a-c
      z = a*e-b*c
      U = u*L+v*R
      if z <= 0:
        return None
      s += apex(u0, U, z0, z, l*R-r*L)
      l, r, u0, z0 = L, R, U, z
    return s+apex(u0, v, z0, d, l)

  def pair(n, H, E, P, C, target):
    L = len(H)
    ds = [0]*L
    v = 0
    for j in range(L-1):
      a = H[j]
      b = H[j+1]
      A = C[j][2]*b
      B = C[j+1][2]*a
      den = (a*b)**3
      v += (A*A+A*B+B*B)*(1<<132)//den
      ds[j] += (3*A*A+2*A*B+B*B)*(1<<154)//(a*den)
      ds[j+1] += (A*A+2*A*B+3*B*B)*(1<<154)//(b*den)
    if v > target:
      return v, v
    t = [n-abs(j-n) for j in range(L)]
    X, Y = P
    U = [0]
    V = [0]
    best = 0
    # Trim ends with no possible gain over the baseline.
    candidates = []
    x = y = T = 0
    for j in range(L):
      du, dv = U[-1], V[-1]
      useX = X[j] > E[j] and ds[j] > 0
      useY = Y[j] > E[j] and ds[j] > 0
      if useX or useY:
        candidates.append((j, x, y, T, useX, useY))
      x += ds[j]*t[j]
      y += ds[j]*(j-n)
      T += ds[j]*E[j]
      if useX or useY:
        i = max(0, j-1)
        for l, x0, y0, T0, firstX, firstY in reversed(candidates):
          if not (useX and firstX or useY and firstY):
            continue
          f = x-x0
          g = y-y0
          while i > 0 and t[i]*g < (i-n)*f:
            i -= 1
          a = f*(i+1-n)-t[i+1]*g
          b = t[i]*g-(i-n)*f
          if a < 0 or b < 0:
            raise ArithmeticError("ray ordering")
          if useX and firstX:
            gx = (a*X[i]+b*X[i+1]+n-1)//n-(T-T0)
            du = max(du, gx)
            best = max(best, gx+V[l])
          if useY and firstY:
            gy = (a*Y[i]+b*Y[i+1]+n-1)//n-(T-T0)
            dv = max(dv, gy)
            best = max(best, gy+U[l])
      U.append(du)
      V.append(dv)
    return v, v+max(0, sum(s*(h-e) for s, h, e in zip(ds, H, E))-best)//S

  class Sharp(Extended):
    def __init__(self, k, b, cuts, I=None, angles=None):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.extraoff = {}
      self.prefix = {}
      for i in range(1, k) if I is None else I:
        bins = []
        h = k-i
        rr = self.r
        lo, hi, _ = self.vect(1,0)
        xl, xu, _ = self.vect(0,1)
        c = high(self.ang, S,0)
        step = S//(128 if k == 5 and angles is not None and angles[2] == S*50//100 else 32)
        for t in range(S, max(0, rr-step), -step):
          v = t-step
          if v > self.rmax[i] or t < rr:
            continue
          t = min(t, self.rmax[i])
          z = max(lo[i], v*(i*v-(i-1)*S)//S)
          if angles is not None and i >= 2:
            z = max(z, v*angles[i]//S)
          Z = min(hi[i], t)
          if z > Z:
            continue
          X = max(xl[i], -isqrt(t*t-z*z)-1)
          # lower cos from tangent family
          u = h*rr-(h-1)*t
          if h > 2:
            for s in (-3800, -2180, -440,950,2450):
              A, D = normal(h, s)
              u = max(u, (rr*S-A*t)//D)
          Y = u*S-max(z*c, Z*c)
          if self.slow or Y > 0:
            X = max(X, Y//(self.shigh if Y >= 0 else self.slow))
          H = min(xu[i], isqrt(t*t-z*z)+1)
          if X <= H:
            bins.append((t, z, Z, X, H))
        if not bins:
          self.valid = False
          return
        self.prefix[i] = bins

    def values(self, z, x, labels):
      raw = super().values(z, x, labels)
      for i, j in labels:
        if j > 0 and i in self.prefix:
          key = (z, x, i, j)
          if key not in self.extraoff:
            rr = self.vect(z, x)[-1]
            self.extraoff[key] = max(
              upper(j+1, R*rr//S+1, z*(Z if z >= 0 else l)+x*(H if x >= 0 else L))
              for R, l, Z, L, H in self.prefix[i]
            )
          raw[i, j] = min(self.extraoff[key], raw[i, j])
      return raw

  def set_angles(cuts, b, k):
    c = low((point(b[0]), point(b[1])), S,0)
    if c > cuts[k]:
      return None
    return cuts[:2]+tuple(v*(8*b[2]//S)//8 for v in cuts[2:k])+(S,)

  def set_B(k, b, cuts, cls, groups):
    slices = set_angles(cuts, b, k)
    if slices is None:
      return None
    if cls == 1:
      return Grouped(k, b, slices)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, slices, J, cuts)

  @cache
  def choices(g):
    k = max(i for i, j in g)
    Q = max(g, key=lambda v: (sum(v), v[1]))
    R = max((v for v in g if v[0] < k and v[1] > 0 and v != Q), key=lambda v: (v[1], sum(v)), default=None)
    if R is None:
      return keys(g)
    L = list(g)
    L.remove(Q)
    L.remove(R)
    return (Q, R), shorten(tuple(L))

  @cache
  def keys(g):
    a = list(g)
    Q = []
    for j in range(2):
      h = max(a, key=lambda v: (sum(v), v[1]))
      Q.append(h)
      a.remove(h)
    return tuple(Q), shorten(tuple(a))

  def plus(B, n, t):
    C = rays(n, t)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        best = above(last, lo, v, u)
        if best is None:
          return 0
        p += best
      last = lo
      v = u
    return p

  def pair_bound(B, g, n, t, p, select):
    C = rays(n, t)
    H = []
    X = []
    Y = []
    E = []
    (q, r), bg = select(g)
    for z, x, u in C:
      h = B.values(-z, -x, bg+(q, r))
      e = max(1, max(h[a] for a in bg))
      E.append(e)
      X.append(h[q])
      Y.append(h[r])
      H.append(max(e, h[q], h[r]))
    V, U = pair(n, H, E, (X, Y), C,8*p)
    if V <= 0:
      return False
    W = min(U-V, V*3//5)
    val = V*(4*V)**4//(4*V-W)**4
    return val > 8*p

  def grouped(B, gs, n, t, select=keys):
    p = plus(B, n, t)
    if p <= 0:
      return gs
    out = []
    tested = {}
    for g in gs:
      q = select(g)
      if q not in tested:
        tested[q] = pair_bound(B, g, n, t, p, select)
      if not tested[q]:
        out.append(g)
    return out

  def stage_tests(m, k, d):
    t = {11: {2: 6,3: 8,4: 11,5: 12,6: 9,7: 7},10: {2: 6,3: 7,4: 7,5: 5,6: 4}}.get(m, {}).get(
      k,5 if k == 2 else 6
    )
    n = (
      12
      if d <= 12
      else 15
      if d <= 14
      else 20
      if d <= 15
      else 23
      if d <= 16
      else 26
      if d <= 17
      else 34
      if d <= 19
      else 42
    )
    return [(n, t), (n, t+1 if d >= 18 else t-2), (n, t+2), (n, t+4), (n, t-4)]

  def check_code(B, groups, m, k, d, j):
    if j == 0:
      return captest(B, groups, main)
    if j == 1:
      return captest(B, groups, more)
    if j <= 7:
      n, t = [(8,7), (10,3), (10,11), (14,5), (14,9), (14,15)][j-2]
      return test(B, groups, n, t)
    n, t = stage_tests(m, k, d)[j-8]
    return grouped(B, groups, n, t)

  def make_B(k, b, cuts, cls, groups):
    if cls == 1:
      return Grouped(k, b, cuts)
    if cls == 2:
      return Extended(k, b, cuts)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, cuts, J)

  @cache
  def earlier(cuts, d, k):
    for i in range(2, k):
      success = False
      for c in range(cuts[i], S, S//128):
        v = upper(i, S, min(c+S//128, S))
        if 3*upper(d-i+1, v, -c*v//S+1) >= S:
          success = True
          break
      if not success:
        return False
    return True

  def addon(B, groups, m, k, d, j):
    if j < 8:
      return check_code(B, groups, m, k, d, j)
    n = 12 if d <= 11 else 15 if d <= 13 else 18 if d <= 14 else 22 if d <= 16 else 26
    t = [3,5,2,4,7][j-8]
    return grouped(B, groups, n, t, choices)

  needed=set()
  def collect12():
    groups = defaultdict(dict)
    if len(trees(12)) != 4766:
      raise ArithmeticError("twelfth tree count")
    initial_count = arm_count = deep_count = 0
    for idx, t in enumerate(trees(12)):
      p = parents(t)
      paths = [[]]
      for j, u in enumerate(p[1:],1):
        paths.append(paths[u]+[j])
      h = list(map(len, paths))
      m = max(h)
      if idx in (4309,4601):
        mode = 2
      elif idx in (1677,3151,1782,3253):
        mode = 1
      elif m >= 9 or idx in (
        285,
        508,
        630,
        685,
        706,
        713,
        716,
        717,
        889,
        1097,
        1216,
        1268,
        1289,
        1296,
        1299,
        1300,
        1529,
        1576,
        1596,
        1603,
        1606,
        1607,
        1721,
        1740,
        1747,
        1750,
        1751,
        1797,
        1803,
        1806,
        1807,
        1818,
        1824,
        1827,
        1828,
        1832,
        1834,
        1835,
        1837,
        1838,
        2064,
        2186,
        2241,
        2262,
        2269,
        2272,
        2273,
        2417,
        3289,
        4705,
      ):
        mode = 0
      else:
        if common(p):
          initial_count += 1
        elif tuple(p[1:]) in (
          (0,0,2,3,2,5,6,7,8,9,10),  # 3+8 with a shared first edge and a leaf
          (0,1,2,0,4,5,6,7,8,9,10),  # 3+8
          (0,1,2,3,0,5,6,7,8,9,10),  # 4+7
          (0,1,2,3,4,0,6,7,8,9,10),  # 5+6
        ):
          arm_count += 1
        else:
          raise ArithmeticError(("uncovered short tree", idx, p))
        continue
      deep_count += 1
      trunk = max(paths, key=len)
      for path in paths:
        d = len(path)
        if 3*upper(d+1, S, -S) < S:
          continue
        if d < 4:
          raise ArithmeticError("short mark")
        known=covered(p,path[-1])
        if mode == 2:
          nums = (50,62,74,87,98,100) if path[-1] in trunk else (59,70,100)
        elif mode == 1:
          nums = (57,67,79,90,100)
        elif m == 11:
          nums = (13,4,6,10,14,15,15,15,15,15)
        elif m == 10 and h.count(m) > 1:
          nums = (18,9,21,38,55,70,85,100)
        elif m == 10:
          nums = (20,20,34,52,68,83,100)
        elif m == 9:
          nums = (29,40,65,79,100)
        else:
          nums = (36,55,75,100)
        cuts = tuple(S*u//100 for u in (100,10)+nums)
        if len(cuts) <= d and cuts[-1] < S:
          raise ArithmeticError("insufficient thresholds")
        for k, v in enumerate(path,1):
          if 2 <= k < len(cuts) and (mode != 2 or earlier(cuts, d, k)):
            g = lab(p, v)
            if not known:needed.add((mode,m,k,cuts))
            row = groups[mode, m, k, cuts]
            row[g] = max(d, row.get(g,0))
    print("Twelve labels, common, special and path checks", initial_count, arm_count, deep_count)
    print("Twelve labels, profiles and groups", sum(map(len, groups.values())), len(groups),flush=True)
    if (initial_count, arm_count, deep_count) != (4644,4,118):
      raise ArithmeticError("unexpected distribution of twelve-label trees")
    return groups

  selected = 0

  def check_row(mode, m, k, cuts, row):
    make = set_B if mode else make_B
    apply = addon if mode == 2 else check_code

    def terminal(box, d, gs):
      nonlocal selected
      if not gs:
        return True
      if any(len(g)==12 for g in gs):
        return False
      selected = True
      B = make(k, box, cuts, 3, gs)
      if B is None or not B.valid:
        return True
      gs = tailcap(B, gs)
      for j in (0,1,8,9,10,11,12):
        if not gs:
          return True
        gs = apply(B, gs, m, k, d, j)
      if gs:
        raise ArithmeticError(("unresolved extra profiles",mode,m,k,cuts[2],d,box,gs))
      return True

    def rec(box, d, gs):
      nonlocal selected
      gs = [g for g in gs if reaches(row[g]-k, box)]
      # Stop with a proof for every extra term or continue the traversal.
      if terminal(box,d,gs):
        return
      token = next(data)
      cls = token & 3
      selected = bool(token & 32768)
      if cls:
        B = make(k, box, cuts, cls, gs)
        if B is None or not B.valid:
          return
        gs = tailcap(B, gs)
        if terminal(box,d,gs):
          return
        for j in range(13):
          if (token>>(j+2)) & 1:
            gs = apply(B, gs, m, k, d, j)
            if terminal(box,d,gs):
              return
      if d >= 23:
        raise ArithmeticError(("unresolved path", mode, m, k, box))
      for child in children(box):
        rec(child, d+1, gs)

    rec(start,0, list(row))


  class Peak(Sharp):
    def values(self,z,x,labels):
      val=super().values(z,x,labels)
      if z<0:
        for u in self.offsets:
          s=(-z*u+4)//8
          if not s:continue
          hi=super().values(z+s,x,labels)
          for tag in labels:
            val[tag]=min(val[tag],hi[tag]+s*self.cap)
      return val

  def peak_check(index,mark,shifts,maxlev,mids):
    nonlocal selected
    selected=True
    p=parents(trees(13)[index])
    path=[]
    u=mark
    while u:
      path.append(u)
      u=p[u]
    path.reverse()
    require_geom(len(path)==4)
    k=2
    g=lab(p,path[1])
    L=[g]
    off=set(i for i,j in g if i==1 and j>0)
    counts=[0]*(maxlev+1)
    tips=[]
    def visit(box,lev):
      counts[lev]+=1
      if not reaches(2,box):return True
      a,b,r,t=box
      z,x,h=point(a)
      M=min(t,upper(2,S,z*S//h+1))
      if r>M or not reaches(2,box[:3]+(M,)):return True
      B=Peak(2,box,(S,r*r//S,S),off)
      if not B.valid:return True
      B.cap=min(upper(5,S,-S),upper(3,M,(-M*low(B.ang,S,0))//S+1))
      B.offsets=shifts
      if not tailcap(B,L):return True
      if not captest(B,L,main):return True
      if lev>=6:
        n=12 if lev<10 else mids
        for tilt in ([6,9] if lev<9 else [6,4,9,12,2,14,17,21,26,33,1,-1]):
          if not grouped(B,L,n,tilt) or lev>=10 and not grouped(B,L,n,tilt,choices):
            tips.append((lev,n,tilt))
            return True
      if lev>=maxlev:return False
      return all(visit(sub,lev+1) for sub in children(box))
    return visit(start,0),counts,tips

  checked_groups = collect12()
  # New: also rule out all choices for a maximum on rooted tree 8951.
  p=parents(trees(13)[8951])
  require_geom(tuple(p)==(-1,0,1,2,0,4,5,6,4,8,9,10,11))
  longpath=[4,8,9,10,11,12]
  # Retain exactly four extra crossing profiles for the long branch.
  required={(False,2,29),(True,2,50),(True,3,62),(False,4,65)}
  sizes=(374, 655, 301, 127, 629, 6786, 3293, 634, 201, 208, 231, 405, 1023, 1381, 2493, 628, 1403, 176, 619, 76, 169, 38, 49, 14, 208, 560, 4542, 2877, 1071, 360, 227, 177, 71, 2, 219, 848, 1265, 1031, 653, 305, 356, 1312, 591, 2057, 1446, 1077)
  used=0
  for ((mode, m, k, cuts), row), size in zip(sorted(checked_groups.items()),sizes,strict=True):
    kind=(bool(mode),k,(100*cuts[k]+S-1)//S)
    if m==9 and mode in (0,2) and kind in required:
      plan=(100,10,50,62) if mode else (100,10,29,40,65)
      require_geom(cuts[:k+1]==tuple(S*x//100 for x in plan[:k+1]))
      g=lab(p,longpath[k-1])
      require_geom(len(g)==13 and g not in row)
      row[g]=6
      required.remove(kind)
      needed.add((mode,m,k,cuts))
    if (mode,m,k,cuts) in needed:
      check_row(mode, m, k, cuts, row)
      used+=1
    else:
      # Sizes serve solely to advance past unused proposals. Every retained
      # traversal still checks its full box starting at the top.
      for _ in range(size):next(data)
  require_geom(used==len(needed))
  print("Twelve-label groups replayed after sharing:",used,flush=True)
  require_geom(not required)
  if next(data, None) is not None:
    raise ArithmeticError("unused path instructions")
  # Conditional on reaching a mark at depth 4, 5 or 6 along the long branch.
  # At k=3 the forced cosine >= .62 (rounded down) implies axial >= .40.
  # At k=4 the forced axial >= .65 (rounded down) is incompatible with reach.
  require_geom(upper(4,S,-S)*3<S)
  lower=S*62//100
  P3=upper(4,S,-lower)
  require_geom(3*P3*(40*S//100)<=S*lower)
  for l in range(65*S//100,S,S//2048):
    u=min(l+S//2048,S)
    R=min(S,upper(4,S,u))
    H=upper(3,S,-l)
    require_geom(u*R<S*(65*S//100) or 3*R*H<S*S)
  ok,counts,tips=peak_check(8951,7,(5,),13,16)
  require_geom(ok)
  print("Tree 8951, no mark on long branch, no maximizing mark on short branch.")
  print("Short branch peak excluded in",sum(counts),"boxes with",len(tips),"section tests at leaves.",flush=True)


def certificates():
  # Numeric choices only. Each record begins with its two-byte length.
  raw = lzma.decompress(base64.b85decode(b"".join(ARCHIVE.split())), memlimit=64*1024**2)
  pos = 0
  while pos < len(raw):
    size = int.from_bytes(raw[pos : pos+2], "big")
    pos += 2
    yield raw[pos : pos+size]
    pos += size
  if pos != len(raw):
    raise ArithmeticError("incomplete certificate")

ARCHIVE = b"""
{Wp48S^xk9=GL@E0stWa5C8xGsBn&k<Ks5({{R30X*!+05lIxxdM~T+9Qj=)4i!Mb2bKN6*QQz>SyxH-UOi2#ggr(sxPE9U=fxYzDzu)(Bx3u%A)-FTqU5FXBNw4YB}m#n$Q=23`oRMcJU5!FfPZB2_Is^#q$OG#
?28h)iK>3$YDiV59`O0Uk>XmdyceD8L%_TBk%_g-5_jkkg7VRKwVP)L5!(SOk?LsY5r)KTm>t^;it9%m1nZ$g3A!NpBXwmB5JLdGbZAw?P9FV**YzVb@3@u?LDRt8m^bE_K5J+B<+RTRJ}vl(Ngb{}KT6?f>P${L
0)PYY6At?#ev8L=8H9N5{;M>5FAw#to2OaicW{hZHw)AO6B6&>MKJx0O;%t68-xe3=;XXjA3p8He|f9F4x59Z`(mI(Jvtm}k~nHn1#vP36CY~`7*qdmP{d4EX1#vY5U?egb<B+xHBrWl7(l>qxt-=#CUo#-lfNb?
J;<t}AoC9ybUtd>TDxcuyQGx?FhT<D|3e#gST~pfSBw85%(YH5FzeE^;UyEXeWvKzj-ET0xKXAp{}wMcw6mc<M}M3q#Dui=+$=qLhp!d&zfVI4v-$8=y?}=YrZ9&Z^8nDY4LSS30%i+(R3MI1)b}RxiIz`tp|9Zc
CrtnO(mJTI72Zn4yd>iXvSM}D4@^R9%V&57pT$uPGkvMtv311fdnJ&Fs$c%~)E#OOas8m^B(wHk4yB;eCNV%4=#jhjKP3+%1xGx0&%|74Bn%#Oya;1RFWpeX-^@RTtAycS!%J$o7BW#~^tOTR+lve}asT^Q3nV%V
Dsu6=8bO4#yISVpZ;HNjX2r>$CmiD2>No(PxBsQGJ$(@0VDUV*ST>tF&>y~GY-XlLe0#z1P&H6Z0@O8neE~837m{g#Z7L#?y|{;Ta<mG0960B5%dzV%@8C}a^hr@)FTnC(_PkxcP(Bc|W$#Ys^LoH1ApcPMwcAbj
m7W=@%(c@g7!j<j9_s;ntY4rsN!mUhE-eI}MoNo31sgIy(O71KQ7c$b1aE+=<Kem>1l6t;rc+>M<K(&&c+=Kh(3=R2_$ft<&YG8%(4)v<YZQXW&cI+4T00MEE=Gndaj%kj{)70`C!F=5YmP}U?vOVFy#wP_p|S?F
^XM9<XQ|$jz!}(lO04H=<@oGEqtVP#N&s(u*VFlR<UPjp#FJA0_$08E=|GV$E(yxC6glSgT7cAwByv`31<Ju8{#+E0Q}bkA40rr8VW&C@=p7z1`LST{>yUVg0Rhxsu?xKwaRW?I?d+DVA6&U_T4sB61PV9M4(r&v
SwT!*#7UQXfP`AFt`HBt;jV7?b}DC#$ppWx)I3^!u5_-e0q;t+bh<`5)>yA8LP}HgOM2L$nkvjNz<Y>9&9jpR&^Xu33@(tY6y1=9bt<-85J<=iAQ=-4S0!9K7!NhXlMfkdx0)Qtz2kZ=9LiFNF|EK+BzUY3HRePS
4S(r;4^{zPcD#i=Ek6iadiE-u4nVjZf056Y0m&RH5y{<4YucCLlfpAT-7A);EP$de*YkO})j!4trBT2dnaXNNH@W?2aT>i0*|iWBDQ}wleJNbM9=8dSFNf^1{>_6JA;QNozxCOXTSV!f3t2?DDKY)&-0O;}w=?fR
?=anSF67C~_`y9wJEQq}NK3VjQ3H?GZO`qW*z7o)wS=|Mrh$;x=sn<MH=s&ztVzM;C4->-a`N_8KfhzK-^KFLA1=XoWM0lBRU!qkWs_V3GY9>I-ZS_*)_*o7qhqNS(#k;os7&hbQ0J()JE@%HHu>=uOLYagqdmPC
m1|K6K*4*{q@&}#$MM|vXE>%+?-R|Be)#BowouCO29&YMB>Mn1%C`aDxIDKlik@p~zF4ucsU~)p>PX5Yf386NJHj6*ux4xa*Vf+=`9+C8p3D_Bvq}I?c>9t%eRGfbSCpY6^_H61*j#P;mDNj)YcF=A2crnaf}|D!
PI5a8P#O;T6h>-#_HE-qw@B!Kxhs>2)fHC~)e{g}#BH<@Bc<vQOq}Gv<;R#-&jg<=S0Ly|M1W~18RIq)66>G6OWh9l2o^E_4wBa||A4mY*0nXpi&YVvICI%z>gJcuCo3=4YhxspM~4CKgGQnqMG<YXwqTn@@ZI*R
)!rF`&MIgD-OY~d(4-N57N7P>aSx#J-DdUnL$BORJ$jeyN&zG%kK_4|_QmO@P?;5VS!#o=(@b^vF8~<Pm@I+@fcgn!lh9m;9d|fbzn00ucHlTyP1jd1oOq={^b=2lH3L5n-0W-D53?=Ds_t3pHnAGxRlqi%5&N8{
<^!EUTtzaP<U9UFp@Rh+(^O%=bt$1J2@zEzG*t`>sfwKJ>=**`D03TTBy_LID6_kAwMV^JQHQRWdZ{8;&SoAJ6tGT-X-$k1%fDTUtOzD*O7`yyW0cF+{lQSCo)~bY={AP*r8XF++Z2C~4BlM*6NkHG5qKO47&r%E
aHmGdj6i2I2p3CbyTiMJJs(5WjM=Q;6x?!W3PVuZX=e(Q(k#{3@&R<z&S~Q-3lPDZ`O*9-sEQ;7byH3Z25Oc3cP%qg{a@ub0tSb|-i~pMZI_0epV?$FC{!nHv=}ap0OcaiOK>(XS~>RAKgbi%rB)c>ohW8lrQ77e
j7jjPtPI7b62LB;YeFUIks_(_%^<-7s;Wcm<g&xj26b=ty-asu{{*e#u&!i2aLTHJRqyNYvvELq2Dt%MFipNA^IjLqfxtH_ZbTvy30YD9$H^l<ayLyFv~X^(XlsuPa{Xs9ks}bDD#9PK%cxQ(`Is<$MSo`ZG)}{>
DI(QAVp7f!EBT6i)My(BQ3VWLqU<ZDF@L;LlEy=lda>e|!Hok!eS5v51W9U}Q%U-tqYt>8U1<9|;Gb!Z%f79dlx*|h$i+%1K4tole4}V&37T{j5>A9cxKoIRsjkLMfBRczW4Aq9mc2<-5Jdc0%3W+i@U-jSs+Jz$
!fH4LSL&s|G{#j*c3hFpN3mC*4xL=4dOA_>(y=~#yMO!}WNfP2eQSeq(&P1my+)F><l*N$?nA>XH}{cWXGL-YFDRbYCse8te6@D>6gyOhK{m|?(Pr4uvMk<?6GPCQy~ShZ((BwuJ@c~6A!r&lJ!b~&TwP#t65)3M
1~Y-inssIM+)<IdFOf2xNy{{7+cdu0uDf1VE5_Fkc@7{bWPbD-N`@AsWAGLRB3EzE00Oy@n?$z8O2dYxA&h9oULGi<JgQcSV1tT2tYC!BXiHa&GCGWNStndw-MVYgg)(zJKT=ttj$OV0L#AzJ2g(l&)j*o4eE?AR
L^<v~9M-6gMoaC(Q&jOAA|_D)g)Bon;?BgDv2QIz;3rsVu%rHTA}ny{D)O<2=?*!%&pWLs))vzXtH88?8SVm=7_bs)ZLbf)azGW%@j47^x+0WLhe9=*Uv~|mD(c-Y<v{T8bel6oFlyH|u7IhCSM-y-vuDXCBPGTN
Sfy*r)r#=2q*Jfd)g7?UO#eT~aIQx-e^g(*Wl{BT#Q@74CSNp;|1#Q*_D?#4;!#RMS`obPkR90(7&a<}Ny(I%GZMe1??;}Y7x7S9NZ|_gCO3lrQAzm5Tstqi-!+tA;bA~0pEl7hPWOmuiU=u(S2spcM%ZUptlA%5
5_2ErUB?ZL?n7P$(=D9RG+^g^3@0ywT3uD4ROb^e-NK_u{9`|%EexzhX^o>K@96>8^xna7&%EQK?VBLD?OSC86Cp=K`@&eFc?pB({OLIia)?xkEQ{ScZ5CrBB>#990ovGiRr-t2WBHvK=3H=1Bg<?vJ`11eS#%8|
{`M}clpy9(Tt`y+SiLt3I=>V9;67Zj0&bZ;Bz=~3wtT9e7V39|q}q3q1m4&`6Z!0SS5-+Z=Nq9=+Ds$ds6ZO%e2l$^VGnMP()Wyzokd1kI6xXDc(rvc<F=)5@iYrc6cO&Kp&2H`!_u^66`q(;aCm`yqkQRN$ow2n
#5rv@ETf`1+sZEPYu*|0Z$Q)5=4A8!EOI53ch3K_O5OBGIp8)+NK&u_QVk9wpk2+<bGd@751pfHvZ^hQ0936$S$`F;0*gWtEIC$osy*fIGKN-cOc^4?j05n*`0L_!p5xHjhpnlVMvK<W4VT>i3>%>g*Z|j7M<}+m
$>E_amL1<sOoOP8%=h4w-<fG`&1*_j!zA3jZboLGaYb~jsKzVe1n^doEAku*J}yyn4!wx90L6p2=H`M6cTD(72;N<y=%7PD12wmTKZU-9_wq`yffis#A{1lW8{3RqxgEKtkxjwhLis#Tx4r(Abf-9bFdJMBxrYQa
7qDXrD`FK*P|d%23XZ-_9D*5V<;|UJc`~!K_sqt3;pMPoLe_gPSI*5NAQse}^!F2sZ{45i?f&RHp);Hj={ZzAO8&+agSIV#{0;xxV~74KMV)7UTU``8Vyyj6vlH?J-xde)jCE$2Alm~fqj-*6?g<jR1LJ@Bu{G#0
W4%EF{cAeFBc9&JES@|1CzE?hpYIOBhw!S>MzQ$OPLVVGZzjBhlK2SNQl!hEnXwJ4XDt~Qr`iM<Y#_E9QzWin=Mzf<Xu9>(;G2$lW%sL?6LR#W#-ZJ+&|@IZKM99_E1*5;m^KgN2?)2nb=@1QpFx?Mu;Cs0Bez%1
wMZV1lvt)Iz0{>Y-1F|601+_!6_8ht>=*1aY1e$!RbFR583oRE@Oy<@g{r$n0^<(1l`C~R3))~P!yGESTR{uTOO3dLRKE7>SipSaP$f6BAfp|D=v~>=C5|3}<=zn^DzOJ}8s{ylFdBv^AfC}^h1>a2D3XjHhkBkF
OKy?rL#^gCRQ5@jQqKTz&<A|5-^Nx6gArt=ou5D$=s2<OovRKG5?-?1%_7(+s_;AQw{Kv{f?zGA_?NhLPbtd}86@$|Smlp2>lCzYpzIeuI)I7QOH_VV?Yfsxj)7E9I*f=w&BOz+&*Ujoqe(4(qVsucjDG2toF<@s
R`$YS*J(^D+8+nzg&#Ec6}{r2Z<-u^hX~3s$mv`KO4V3s(s-AWgF^{>;$ADHEmF?o4*lU@bpw^D`r~CD^2%Wi+-a^@xV(w_pL35V&!NWqyGXK_+#6s91F>TP4jK$#g+_6jLYX8yxRe(uz?lU=cwVcM=S0gjg88Z#
->M&7V(}yN1<aWS#HoiUL06*fjwZP8PAW^A%=5CSXCG#JZ2pP4p=N?eZ+t~#CufH?5n=*KCG$N$v2@oyidl*Vu@`_PEc}4zNrrJsz0pZ%!~z(C@L~+waja;2R0q4zx#ym2JCRZX=f7;q!bZ@~c^T7SaE5WEqf1QN
al<eozZx)rT1?T>QH4z;)VH~n^PwG5F|jBjW)4^)yJ*%fLw+$=QBz;^?_c;YiG6|-EyxB~J+nf|9oWEsvPY6U(ua{jSx@9z^St$=bt$_N-g6@2N&`W{t6)g#(Ed2l812Z>gN2SzUN#8Q4lwm>(WN`4W50X922EC~
Y|g&8lNofJfp;{fX6NC+f`?l6`Fd0)Hm3eb+uyTtqLhLeqPeX`<6e$;Rl4Ys+4IY)0T!GltdAc9PT84hIg*Ne^S!BQ+2Qe*)IKP4MLvdLK}cnPsDZ)iR>70KaGDp3fihxH3(>1e(nMCMFJjAqYA2b5{e#6I>T(Py
D;)E4{~{1=K>UKE7Gl(f<&nl$j+pO~s8>DX)UK+~4q8=*O_G+XK-n!q1(P_K%a@=OhRP8LV+(!&{MIT>hX%!#dq%Nb3a7|o1muM?SJj3b8*@kvwdQ45jXA#mDpVvbiT^bj2<7KTW#t}@L7i6SkFjzEU!-t&hXnN!
@oQqzvPs2TQ8uWeA@SYBN66z0d>?(6+~*#9+=D|IH_-2rEgfb?{Jwg~9UkDnnmI43RzP4V^At|#6>rDl2&xgZe!}rsuXR`X-9~y{3mi1+gSaM-AKGUVy;J+Me*s^<w2FLSC}u|o5q18+Pd2+gQ5K_qT~Qs}k1UNR
Cl1GNvfqA5k9_yb*)EwjbY@>Z?slnx`&gcBC|KDtcm~Iq8A}B*!XSY+T0~#~pa~`;wNNEUx4h(2b>y=T4zp47QCd>sK`Y!KwLnBlnJY#E-ymdKzcZhIqMUaAgY6Kh`r><#jijtJf}7xaAADiwm7MXm!LWPyTBiJ_
<dOokQlvXsHCX-f^NN70@Xa%I3{~^zr5y|3YemzPq4`Dfq)p*dYSGX-o9f&YG37hqgynn0S+OVtiYK?@4qNX|x_6_wZpa!xdvhnGQcZ<-o#xax*SqEA4oqC=qog4n1wJg~ji<tO0{#A)h!(NxZm?EwUM|S#z#;FI
eG$)Lv%p|M=K8`@HDjPrl3Hlo7ILev8b5tsj8)oArfmFvB-3<+;rHCnir0iZWUniuH@eO;WTX@|hDpTAJR^hT4c^+-y|fdrO4-;oj;t#WG!ZOaIjJOizE67x8LUgX53hZop_E%8mts&nH&oF+n!4}wY?W|2$UJhB
ZoAf(<Br3ZAR#vgZ7#jQJLeh@(@0m27Cpz&AWk+4K*jW>M?1{|P8i|`N8b7!5tS~)L%UEZW+($|_USG3<rHJz{;j{y2DX0t-sZT%NK#xc^~a>quF7dM(Y|ij5OxY)iQJUtr%!MC+>3>5ZCP<6pq-V}ZX#G0rqgo$
%c5pe9+@pJ%XYhA`6_<TC@k{=P{@$+>FV~RO|8)=hc!l`Tx|h`2`Di9VKAm|QB9qe@Q=$KcD~7yONC+gJ=|bp@PZ%>`^Zzk6&-4%nHZ|}3K}UQk<1ph2tfhyqbzM$HzA2jrCUKRoz~`f%Uv8TI+FNiYno{H^Q1P0
L7`*$m{ve8(OcFnLB!VN4r+Hk@h`fKEZl5hg2C$EDknm(O{5nek2(DYO0WUZM5k+^4$r-xqO1g+$q{snog*GH?sPc0&m6VtuQ=FLi5R~0P&ViX+Qoe+En_GC71e(oi-?XdY16c$BKh8OS;E=es`sj%TP+AlPpU@E
S=LXdL(Fz8oP<?3Y(St3*XB{b<Z9C)DGDG4i&4tVOr(E|2-`4+ufaw!?;5sB$liGcZ>@3xl<d9lX{3#YKotdS%XPLdZC$n-KS7Z-O0aFCY2+~jzw4CIos`|qua@q>UH_c!zPt#M+-ur|-&QLDa#|%p#(0Id_iW!Z
G?TcR&QxDs^9kEH%j$|0ISp=%&O_Gn;re^|6uJln#DUq<qtBw#O!!Nd0<t2bVLs1#EUiMft@ygXN?^5~N$+EZ0#m<&LRj&1bOYP_w*lvp)6Yw17+aCLei|1pJ^L<luGuyTGVaWPK+%$vbvfzL4rB<xiA;HncX)Id
t+m0FH_lkISdll8Q5cGyb-<4=g;8q>v9ohABDQY^2{bEsHG7juJJ?+eJMB1%rSTcuFA(iB`)~VAt7L5TZ6E4NVuN80Jzm$1J%L(}82uempNzY=o~&l!p+@1OtfQrdh4%nhT!%jK{o5RF5<?nZaWiWjS&eB>XJU^?
k4D(N#nZlo1>vUk=NM~zZ>Wj;$mTk9_lK%||BjIo7l$DQ!*7grF?6?S=*F1B*OZm%qA<93!z@N7QqSXSGG?f|qd|11<N&#f_~K|IN0HmSYzJ{l9{-3rOP%M@PVYp0teT2;h@>k>gKZ0mkr$sTnrb6Ii3g!#Jv47O
oZ<k0#;~&f6|CC2=5;K!y*1-{*L2?ou=+7^&QP?%KBW%2*TZAJ&~l2wKsim15>v1^Y?W!SeT^M1?!RsJnMJ11NecuD+K+r({I)nbHB1w}oHTDwpOG%OR|xI*rVXz$&Ib|>4+ULU>NBIQiCeo<T=Q0-Q_7|+TAijK
F&P)<$>0_;9o{vhr;B_H?7G?&D4%@@FU&`VLJ=9iImQ!v0D)wNt#SI4@M`x#VD^T-RTT%F5ddL@_rRdjRY=GA$v7`kR2(bx7s;E_31QFnU62uadLNENWy#DjG&@!8)wkE7BvT`&3+b(c2t3||2SNX1Xe`ljPp@^e
Idq%6f~Uts5~GtQg1c5xpp2hc%NKajp4(gRRa_j2W6GE;KdiE=Zh2mBqMf8R+#_mpfT<?Im~gm(qzjdlYu~j!f#7L!L-4q5SqL%zv@4-($E$4NN&OUH{c~h%Ld^TIKG6Mr54|K!dwYZ)UQp7GS5ZEeEy;$((7-7H
i1Di0vZU*Pi!b&kbMTUI2FDH|Sva;`r2b&B1|fBEXSme@d}J6wmz<a`%;IToCQDSC7dSs0lA?w7Up1AL_3JoifH(>rZn}8d?Dy;J1SD=L5*t8pTv^)r3$cW6xl%7tQn-9zCzW$<n^to(9#ZNZuWWaMMVou;;8h)e
$sm<QCbuQ9eUT+2n-&OX)3=E}%lNHYtO;!-SgP<23~`B;oRbPX_kK(RVp2Sqi8C!npJ0CCxU*F2NAswemhj-o)=9`InvrlW(+MwSlby&(8Lr19qJ+iTLyvAGiG4Un>kJu)3F+o_-3=*YCWfI$+GjO%&VFhXn%V2C
0r%AFw}Kgvce(EI3;N;6)Gn!0K;7E%4t6_zZ2I{O<9-j|uFyAR!yZcrTCaxWnFboH+)V+|H|q<Pwgx(=Z>eD@9$SiZ#KZi2;{%3^9}NC7R-k<G>q7>fONwq<I~XBXkAMZ2G)TfQ{_|3O=yoK<e`iF41J+4Ci)w~q
n0F6a_RMt4e)(|kURk~!7-umVK+RpcvBt#{(glEJt)N?_C@llu#4@B(4@E7q-ZdylV&2dosm;V+tHxySDQ`l#_@1g^H2*N2pI$}u6Z6}6gCKyv9G8EJ42u#?HnMwp+u#Tjy2svs_|ly<Y|6KaVhf{rST?r!i7RaK
B9|tC6NHEkD&{4Ox+t%+??B!{+ZvM)7MCLEQI|1bQNcIWgZvif|J7{hQix2Vr$@!@^FfCcQ|vysWqd=A7szp?(WYvfDXnT>0UvX#*)Enq%Lgg0BJkX{uchQlpo;HVoZl~Le|KpjMcGiyL<Gs>g3QJsIIK=u?4DmL
q%l5$1892zFR#E*{u-oZ&Y@wE5$LB?NwCg~2Tatjh$PpMG+dm&8N;*N`o=#-i@zNZ%BZjf3dIiXvUEU@2Sks(qeFoXmW)f;cRu2)J9ji!BH$~1aN`k6Uy}fBkq=zP*iuHXSwLQyp<OLe40rduLZ-&5sgfDMMo3KP
XmoXQGjv^D^u_xe>CQz@DX*5-o&$zx89*&{(DZ|iCl3T(L+h@%S1;uhq+{O7kTbC6_#_#&*2<ZtrWhPn5#Zn(!N>*#8{xTVZG}>SxJGY_EsCw1{YEbBke0?esjrtVVgMpTIvEA&4^eNjI0Nto6Jyo0AiZK}P@8Q3
9M<cCwtqnYlNIcicXE~E$W=zP_V?vyH7+zElSO{jOx3g{1uoyt$BV|H+_zF&Upm|4W6(cF>C1~vKxe8^HkSyBdHEk>Nzw-{ORv!dH`h(xcw&sbW^6QE+qVhYV>Yrr>Kf>#Mp((NV;Ysb|M8N_Uh@Hha;O%u>4~r-
RGJ(6q?-r3g+o_^0X@b$j))RBk$@OTO+|tCy10{z!!Ck$dXq#%Nr#6$yb+g3=$}0;yd}wS2~?6|yUk$)(bUfL#W|rmul)+6WOKN`+|sJZ#kx$vh7xc+_0%dKSR`V#HL|-`UD(VUbidYJh}mymUVG7?1gS){KGQ9X
+;<xT5*UXyXuS|IiAshtKtPR;8+gz16tKl0&-BKWf6+Rl4(OhV)L)8_sle$8QPdtSOJFbnEwEemoUL8g>U((Hx7tobvtd*R{E5P&&PI>owu9uElgR8H(f)$F=p!pq*T0AK?e2!KLk%dzgv44deP8{$+_F3CZ`t3t
A=Ml7-IIi#B8DO^rTaU}YD6ZcO)SA$vR*nIm?n`gFehk)0H5^BV}Fk68qIRnoH)=k*qA#r4dR6MYEg;tj9ZJXp}*D_^bZ(EgWodxVHKFRuFo;DWy4#pW<((%oX2}=d|N~MDtH7Qd?o9z&+c}Y06TSGwoW@MR$Bzp
iyi=OuX;Zjcs+UY;)M02#nb{k&v|j+RW7P<hgGnBnZ|A>FkiI*2>f{XvpUOMaqAVlnXfWJ)5u7Wc#L5!3nPx}8uq=C(J`YclsHh>O-^NDeHqhH+6b;+7k)#1mDG{ybDjez0Xv<o$f~-e5v>Ax0Q&Tlm`@D*V8()~
zXp8ax>{5yxahfVE(c({-*OQ^S@??LlWND;MDcDf6p?;b3i^w$GJj#<C@zn60SCt{W<4j(Dy~ot`+)pmnz9&0oj$&DxYG6H>kw-vK=yeqaG4T(#o<_6mLTKVI+j{@<LDBaJ5M*_Blyf<EW${iBEP{WVSg0g6V<+T
47EG{9xZ1$7!WAvrsLpT4?pSkk2cs$qK}0Kd2pHg+2!%4m<O%~;5$^ERIA_OlqMUJE<Nt^*y59|(OVsg|HA9s(m@Zl@*2aD+(MYQaG!be!PJ6Cl`zhTTQKjAc%w*O=d3bW1{QY=uix-&z#yR`SOy&tS=8Y)b9RN5
=?Hn1j(UPnyVR}1xam}2V~q&oD&9_gVT|YL%w*8%+f`%rK@a=MLgyO~ZKuO?Xt_uqFv38E46}Ui6L*1pbs<crkJMT;x;3MWVMd~3f#Zh?#jUt1eV;YP;_sTq*&WrkF>;RSz5?{`l(2~e!AJ(ZMJ*^bpZ|-)?5G+B
(1r;MvA(PzH&VxjsW0!pEh~~;N0yTuTIl}Wg^wFEB$v2FF@F?{nW4NfhmWru)-lcnb~hDaxboim{gF4%VO`c@5`>2E-PBK|DnV_L*S8ovi;HMGi`E2`3?L&4Q`kq#1hR4fgn;B(CUc6al%YOL`gAD%iovEn>UCoL
#JR1ohB|);J)w5j5AO)mT}E!Y@C9BT83CKiZ~xT{b8Zd-8`AgPp{;~vlH@1Hl;od`fyb|?gSI~Yv>Xu&ml8N_b&T=cQ*kg%maNn?MZF;g3Z|T<VXF-c=#i;6s8R0DD%eeid4sRyUGDHFK?%R&FU^(;s;|ZqP)(;c
T7oKuzlCO>Q_zG5u-LfQy~NbZnDPV&^qVe}kC;R;MA1GT13ifL8aNF6gFZtF)s{&x$Rpc9eW3+igS^gt;0prWjnzO~)f|he7ohXi&^S8(F)lEGU-W3d<K_W9P2xqpzmCRK6gj*BvL<ngGVqy8E1dM)K0Mtu%Aaq@
%7mTnr;Zp!`gl~SE_p!NTVMf}sUh=dAfozsp?HCI`R&}(%ZZ8niB!I$GxcH!45nqR(-So<tzcyF7U2E26D9AEiy-{J0?w>btaaB0_9PH0u~EnF?ZS+4_g6bD06SLV&!VA79zlrueP@*FZ3T~(;oaP_<{u;MKRZxj
)x1FA@nHELneM;-IDhB7L$G>iU{a%}L%$XpxjI;NI{k1aW6@pjE)90}B@IEyW>|t*NK+=`YC$=!q(_T;33gm~GcNxMI;7#oo1C4Z7`(F=*tW@x5CXZ6*^T4MJd7vdqZv}db-{(Nxc7b7^V8AC`&;szu=3vJrA>S0
y?M&Uhhe4wyJAEKSzq4P#g)Iq=p>|F9h&Zg6~WlVjQRGA<hwyLzvlD}o!a66<?tllVN5W%@I&Xiv@*+R;{Qj0X=>`VsE-+7foj3b*%b|hN0605DxUT!<1CirZp|YYd)te3z;au`9@ShEu3XlkQ!A#*X&JNhuS;!2
#mkg4VoHc-qTL$&LJHCnedmQguh)X_nhN4H48elk&8w(okUs&roj0RD7#zF0WQStt;qzn-n@@-kt_6aUt#@AM@^-%F_eWk&%YZP@`<nnOG<#XMWxXt@coRc)1vmwIEDY;auiLC-Wgacd@Ib2<`RIn)GI@z*38%*d
zSK_%$-O%kCLg(jn~NH77eisVKRcl&YrU7`aR1?Qfn#CzQc<FEHi!Gq<JEnHSUwzy$yNX+^jzcW7OF&o0j_ucMI0;}_2Qx@30WCsg<VMK-g!}<JP<<Igq4%Mt?gLTsS+gm?%yj7XW!PZ)6gUE4WCF@ehuc!lvyKh
V9RjCH70#A<?jn1=P@-^A!aCG6?$Uu#9aY!5bQ=s+nk{|u~ou<dguXFoDM+dcl*Kok`1#?#Pwvs+a!*m54nR{=yo|_%P^s=s-*XNm&-;V6(FexRUUWi>m35K6+fzGiBZF7Mu**tRKL4jX=*RMOeMO>vs^%I0hM+m
l&fy3<>>cE!muVLxaNyeHPO<v`Mq!$k4rcAv+mDBM8LEOYjOC8HD(CK%&Rs_pf$=Cg9q1fl#LsZZyz*)VVYvI0Q^dJG2F$BzePxBo$m7rnVNjai-?CU-m()@d0^t8kmzk6GG29#pu3kz_r3<Hl)~+v^dilR(*yBK
RQie)2~O6pvivBo?GrI5TGqoMr|$f&Z@`;9k@;SyHU8>|fmZY=2`mukVz%qC1+Z2}XLBdz(@n-4Tk2ZEDZM$jvu{id&5IKw%5F=k+F3P6fZ&uTV8`gE0VUG5*>k_t7%VFR9}=Lgx6X(WdRT`Si{kC4h~WzJmJzKB
o?Xv6(P>p*G_XmxY7y%|UBQPXExDL>e&_<xylGp3WgImrAiG`h01gB0Fy#%VOocLVVg&5T(!kE>&HT8GWlZZ^l_=Z=jJ$Z@pfRE+5@Wwg?cyV*cE)VHk6fFFGYp+sK+UTa9rc-*$h%c&8h6ZHPV(=9Tx{(HhV;SB
A0m*mbqHw2ZfSvJBo9A9G@JS5dxBQQAaRJN)=R7LE3z2AS;V+Tyu8f+^$5PMd-(j4V)|ngFVNU&Y?q#pXli45$B>U%12k+8KqBJ8mmjOX>FAKpUvTMVlTtq}zDn<t?WyQ3P?81+<|>U@{LT&2ypf`J3BT9DzGK7t
`Jk=M7**!tSOwZ;{@K3{i_ZP0lHb*m0N9vzbm2Go|C!@~R<Wnhukj22PRBi%k?M~B^R^!93<yTc>bMGnEbvdgGh=4s&hK#wRbzN*{|oH&ao;bJX%+J&7qSeYV}shUl8fiKdtvP3tQ_?(G!Z*KH7@3=U~8~vp0@;2
j~@DYMKK8Ku9fiCr;l<G|8F`ZpW2T_Em0U7qs5wf4Kr3Esrd|B?J-Fnp%{2v+&xMAs^4?L7CptHp}emZiX;?}J}t6$>7U%kLrVdvuyBP~iWn?*GlPUM+2sCc%2+979}<a>#Lz^SCSmdvUgk{8Yi~T=&kF1?>O{c&
H4^>bnDEK>K0+)0ZR$*!0*VWnOz?&M*ba;$v9hLKqYG2HAJGTf>3b=92nhYR?*@V_UXZS%@wNUQj+Sz#!pr*rOjN9tdV!q31}XDP3KkQ0eZ}OvX=-4J&+3MZZa4JsW5(+2*?f!eG>p5s&W4%yo0u&ZekQ!Jn*o#K
%33lRDBSK4Z3W!F<)wM)T#`29{&EXHmsQIKEi8;e#p72He;c<ynl*<nd`ZQ1ul;d6j+qce8%a<Xs*OGhw67Cx&@SjgJ;-~D!SL<Selh}kT6Pp|HengD2BGW$g{AS#i2Y2@eHlx(@`doYPlPymWqcN9p0_;FaaNt3
1E^ZH|BAOmdV%_mQ`)9Ytlq39TPEH(7{!jv_v6)QkYz#B_&!j)`=vb*NMni$M5Y{{<uT6%+eAsiVH-+VL74ydP8dk?6H9KB*=y+-zJ3#KuY4G0!5vItqNWSV+(5R|GYJGj_srE8Wfx@M1j9jESF?NrMkb{Z38{A^
s71U8gIa|!HQq4<ZYz;)wZ*Klz?5#sk_9A=v<A6k2rnlWT&r5Ob(cGS6F})wFu=RQV7RzG@nusb6^F1G9mtspZ$DuErl}$S_n1$x2mdzyfK43bZXA2;y%fDi8m=87_v_yVF)G@(;_@vQWEscsShKv>I*HeP56<TB
$LVlXkp4`z$145F0+11xyTZJCBk-pY8vterT^iFM$=i7{c_cC<8oTLEurljFg?4&}u~-<&Oi?;qv{NS{YL>ZWAv<UQwm0_Of@<AZ7>POr(-y>R4!TxF2QE^B&FHYtt_u<g9G@2z`IK^c103yxlR4{XV{Alq@Jyfr
9PM#QlclYY2#<c3^paijrC*MHVb-4GWAViXxDhY))pg_17V(>Tuu*Zi&b3ltppLy<56~cY1K99WYVz8jtS8h`2WMH@cQDO5m3mxhQ=pA|3zH)5u?!#(n;-z*bv|UbFVyitFh@`Jo<@mHaJRvjJzhtdN&zD8!3Nwo
$|r2#-SSC(f1V13q69bycjLylqy_Vq?DL*aC0-3_+@EmLl~KAJ%^h|Z#}gyGc%C#+*i%fS4OSn(gyC`+i0C!BP3C23hwJSm-1L%8XkHdZd#xc8y@^#+Asxx&cIijSOb8i?Nl^;Jz1A74cq}VD9~`Q+$r~7#L!(M0
p32);UH#*?g_uL+<?kYk4TQa<%OC7K#&@lMGRMQ_>jC-PjVb;`><}$6u!=f+U!MAsqc_o4?axDS1_e(0F0z#rFdS&zgL3?DETs>tpC1j*sPW&HrQ%))dFjjJRV~d;_UH_sx3bno_|h#c@{{KFnV6eXT%2d`W)1OM
*9N5WQLqNrEb7gWMCn&(Yll@&c^S2rIJZzsr!O&sd&BE6?!<v=_8f4fMFBf%1fB!<UVatK1k_J*fShEg1EkLZfE#hDbmHkYf_^_l0yy2Fefck+ru-3TbVtwa<?n!(AfqZZgLbxSD!Jrb5i8pDGWaA`wcib{h8&A=
;bfrQac`c0uM^g?JJfRVB6b_OqzH7*%{WgT^DZ8{wrDs$tVLr9*c7quVCJ}Xn{G=ycK4MGKRI<t+R$dy_**UAmB+T#R_AC$N$$MYBbp5y4u8T3u6OWa%;oQek2A;ZAs3?*{Pf_c;Bk#&@VMa&1r&`AsmsrWReSxz
lx3RF@dRx7_3MEzR)v%Ku;g)$n0;$4(HIpX%08rHpOo#3ak#J24h3hQ4$O;0O{w5X7;ESyQ0h*;3&T;lJCFR`#S%R?s8X#IUtcB0e=+}c$38aGU(Yyk)|6Pzd<oQyzI*Xv2_|w4n7pn4+_e@Qq(yXDE<5}@X{SKK
VNnfv!TuML{je|46c~UmSF3bRi*KH%t+aBX-LhN}H&ZCV26U-vUvou)^wB1l3h1#q?MaC+zO}(aW+Ky$YB<X)K;R%(A+SCzinNV`CD5qB<#^i2o4gu%vm#ik2MVfM*-PD7|Fo8PZ@PtLNFy<mjuyJ3o*IO^^cpig
rF@WMed8ji`6HG0ZHNewA*LH@81)H$pl#MUOi9_Q=r!v?t5R!a<pfU+{ls?J&}xN@AdOSS4TJMJ^ez1~Ne|P?GFY@w#wJT<j2E{Gyh@4V#lFu$fu!2I@;9(n4=_7^9)Tx@(A{50Z*VX1MLCTMW&dC#BS-9)vjj2l
r#l21sB}<7d4>k|3qyj1y2Os?ELpOq<^gFCxTMSbChPD8cp+=_YC*%QxPdP7=OL)1zp5qwILnRPVLr6T$-6(yBjzy3iR)caMYXgzbn`5DZ)0e;J0(k~C{7AsZuYpjyIRdLXWoiM9urVOXsGxa_Q3yNZGUT3;^k{l
3n)PhX1-_4{{EOzEJO>W2Klg~JtS^7dTLtDRPy93iIEPoTpg5CO6n2w1z;3B?|%-{t;i<xhU`aWI7ozhWIjf$QXXBK!kVyZs3XOE5@|u?BfFI*H7Xv{?N`f}zrY60XDnd1pA!1n^P--t=#x7@Hu(*6X1Jjm@}^)&
pILnw#>!S#)amqHp+G3t)&c8_M=z^QMJs9t4J$)Q?Q!psqN*lUGl;xKPD<vflf2PnI9~35b8v>Z8CZ<BMs&atTkrtTUXe~y)GZ?hc%g$_#xsa*397NIebD=T)_XfcI^di<3g-IWuLR!|hKn!J<`U$!*QQ_v5wL$J
yYO+s=->3wN%p!cE|}y54t+Ul6b8J4SHNI<kf|F{l8BYzssDuNFfo`^+|lj9;EBW|P7H!Q+C0-jWJ2O9F;W2Q+dSfl;Llw3zo|X``M$0MXrE!$=id>s0oHJ%ZJ%9+@T+<oVzO5&ZN!N+d|2Dna<*wPypy=s-1Lq)
+SyMa3NO@Gj@jra#yV7smn~ch2!K3Na>fUwGdM2?J?_;mOT;16OSbviKfvD##292JXwBU8yR#zO4QuY}^s<~%DF7WHbL2=wt4XW-Pq3g_|7$F`C;byL%#D!qtmTxJKj86GB^0I2;Dby)b~%c2K39yhG?<r@^-pD9
;#zGd5D`&d(o~MSk%5U!N$v~9ugW9@f#jjuL+-bWs`;sn6dQ`0_bsDWDPW7Mb`YqT$mp1c_Qx=eaM|M$;icP%vI_0$DRjZih{WIaCy&i=H<y;!RXx|}-<2j?(zhZv)d#sYFTpz3wg~V7CdQZzv}E-{pqAie*3VSp
d?92Zw+Qho&~6spgYmWZ2jZT$T|lv^c3KLSwAA#0d%=??No;};iO^SD{8sh3acJT8;@SQxbR`+|Qdh5)4c$gDrlXblu(-zBJN+*x05xI}j!kwU&_jEnC9F)Z$plLu$As@O+EQo29;tSzLVBpWMxTc@qO*7ZBdAOd
cjF5{ph*r3I)-+;zl9@EIVBtKSi4zb|0<AVj~S$N5lNB@KZ}XntRc%+<rx+;1$hsmNXEdxS7ZqcS^y!K6`t8Na`UGOYo`m|@`+r&ZjkVIZ~eAqW<U85GsVCt6WQE?=bjWyQ+o%QzigqxM<mME4JXU3?6Rn_gI^=9
T`w`)<pDUh<KAL)n_UCrHOca260^Rf;u@Yqv?Psc*5n`j%cv8Kz=wMi^lEpr<+uQ#%z&klR<s_V1)f>_436K)DjT>Mi*sx)v%JAn895tT7t-cY>5VJPB`;Pg$N0hyHLQj1DWUm?>=arl3LrWehN78f@J=e}z?rld
HGFb0^-1J!GBp{YyZwd?fT7}f0IG{{uj=JkQ}kt>9b!`wZb>Y_ewfp_`#IovNOfd~AeqasLosWRbjC)G653c#p={%gFJHbsN_NL}c5z~~x2O4b(#iTe&&Ltp(VYZ8PUt*%y`s+11dDgMWXb6<IrrGqR4ry2!z8G>
kkslzYZOypG7Ma#lH(80X@?b;sk!Ef5J3}QqT1KN!vEWvg%tAJS4Feb%LW>Jar<)y8E9fuA`3b?@x9k%0T@QU)m~$5Rl(a_-0+4=SJbLeY4!}(O6E9(ByH*5LlvaUvb5`7dnviU)={Dby+=}vLHfly#J;?-#V72U
T)-Z4NUpE}*{)@U2;%LRC4uP~jD5KwGWupC8dw78edM1BEBbw3sHA!N$^_kP@f=@czUy`CAH@i~&#j|!{-Kf}!Biro;M9xG4$}z|0|T*_Pgt2a&^1yT;@4b}$xGn&r$qfDPdeS3iyjeh&<dD=*37J6Ylppj6yg_R
Nb)1n;tmcS{(|c5RStH$0I4*3GnpfA$(EIBwZvTbIvGZXSn>fvQ1A*4*ZQ(H=%Hah$`nkE+^Lf=#i^Z($A$f+txb&4$BdIfv0y${Wpe0R<5@jWdMtg{5Y#6=KpBQpl~2toqPqPun-dU0)zr~;3Vu`@TTy7wMdNUI
mmC&4ePti?dO72v4$kMI{hMYaNI=q2-FAk_PUQXIM~@nGfs~4I^&+9){*iRB`(X?Axe3x#dBM*c(-AMrJ~A7oC0|I{L7GY%W1kuKg)6)!TDV9^1RILF=$Q09+Ychq2oQnr`${^v3r9fXeNTA|;WzieBVNUr2Po5*
HkD$IKpZBM{VRcLatC~RK^Q>kp`?v1s0^R#rO>hzbyIAQk_}yDN&-d(2LNtXdMdzBU*yH$brYM`u=$-W1)q?4sDf~B`UcEHV^OnT$l?fFR}Pw`+K(<CFfo$)>0*y<6;sOd+CG>$^sigN9Zl5&Nyt$l%ZGDg%zBRE
0Kd?CSZocvZ}gEpKNbv$IUWZNaC?&0-4wtR*kTJ;v<Dt)&yg^-8_M!GMI$UwRO~ujFXGiFR$>^VC%!2GDCa^yNmt$57H`Y;IsjW(hChd67<3_r1-o@+XSF9cM_b$w`oT*D54`c>5worekeVF%5ua0XhJz}@OVb^0
xDes2`;J6j9S6^m4Ku*r4D0O2(t!|*qM?DZKVl-hCrTLZ+tWJ(06<Dl18k6J9-#U;D+NzDyTa+9+C>tChmG2Cc>3MbA(UM3OW&f=P3CdzZZznvzJQYNKolf@S4x5?57d%#V`-H1+npkl(n1J_JPBj(T@}vhoLc8E
8>WCFD6QjQb{g?~Bwma)JUk|$%sGPPE_!_sL$2~Er~R3<x+4L|U<s#c3HXYlO>-3Y%T+&|L>JgH4e&vG8Z~=RQrvHPS#%@;aCf^J)qCS-I+YenGOV3{#?{I$EERq-x`Hcfidvz!_(-^1qwb_`s`r)YG2Y54egA<~
Rg62OL_y0^q2#DWZXfW@R5Lti-7fB*!*oIIzQ!v82CMn>kO~LE?=N5W><`#cMM#jn<@WS%sJ%;PY#GgY0)^v4dzxGmrfo@4&v_^lxCUB*(;}6)xT0EsEZhJEB130JdtCo3<t;^hn7eD8Z%3oYo-{p{Mr_?N=Zri2
bC88{U5#ebTW$~ukv-WLZ1a~8Nfudr)Y0M}NAL{vyA`h$x#*DpA|GWOpJ@DB;=e|PN05Hs`0WoClLqrm_3<n>;#ig~p|tdcwQ|h3;9iHvT<ggTtT_>_Iqi|@pFt?uX1YoPUpR+$sgm}(+HdCyp|zoZ8@~LzB$5eK
?U3<q!&kX){pB6#Rx%%B^O_>?FM^|vehei30*Z8eQgvH?)~ZCKpe<}?aQWPjU0vN<tQ*shi^$f*hn=x+gFz=}bJ@@u`~T5#YB!=8Ec?LCy?4Vn0^_0Hrao=+ko3XCZ0Zd~NdIna=>fZJl@&-{z_lJqS|8O~``IiP
8vnYM)D*OqjMtU!I$c}5lDEXJ#H?;yz7%R6TTBD=GI%!O1eqXv5=U%kGTceFu_Mr}+PHVsiS(_!+eS7cIv5P7gh%S9cX}<xi&W>@qRz)skf}e>+yu*20mq!_DF1*91MPhf&Qn7n{$Ow47g6(8ON|X4*Vds8K`g>0
+j2PT(M}V@*~M3hm%iK_9t_B~8_@_6*VdfYv)`412M(*bnOPw;Y<nnBJ$E$7QEK8E@*ehhIgwt_s>J~1KUIm$^<7}eOT*=+CDPVPVq)25oqIL&(lXTW7_mF9dRuW|+>+*z?A9Y|MyR2CfrsERK5Ky&i4dyKt(oKO
njb_lDB9IcP196dBUsf}|IF+<I~G(+PP!^?!UMH1w$=FEPDS(o3(piHc=ust=+B_$jv)pVbHE^(X;B%g&8+Mr=c@}^u4`?(D1_d8iZJMG^4xxNc+)J8+9e#ADpe>3OG(SlyXwjAC~YQp!ZDAgDpUVf^EW2A&tB}&
ZmBpS)_>YeVTmF=c@bWd+tdqe<-==ioLy(l4~Mwc;2mBg)X7y3U{*x$=90B}Kad*)7;X|NYc<hNJ0MBO#;WLvZ--~4zV?OgiNCQvo0{Swk4D{F7&IkgSP$($HURio64N9E{8KZkht=lF=1fn1YAa@o(iq$Ai}0F<
RF0b&(Eg->*N{)|LH^;B8@d~nv~V2GDH0y<45h(%2;SR2lb9R8-5sl~cmf3m<(V0nf(#+(_;~YkU6?rcH7mOQatM94o$W$^phRtNa2@Ubmlk^$-<VF^hfszA1S3-du|q}b=ySjlN3~I;#)*yw-(f1~@R%xEP{94r
NAnAR80#b<0jYY|qr30;-Nm$x0Np&2!#(F9FHNdp7hr|}3Iz6!s9FwwO)^sa7n=nVCWaI{(7xkT6E<=skcJmTvzSbw>n2Yp0e9ktg~{hVi9ZNr@9rI>zf-=?g4HNbC9#LOmK7%Dq7{I3Q)#Lb&A?VFO8w18dxS0+
C3_K-dkCtzFzEj*7v<%BVfc}TpYutj7-kj;;4}H1^7+s^c6`iQYmUx4|0g#S%34c~UA4(xkXsgwSJW9T#JcUSnlGY=AX5=0QZux@x$NCpzUogY;8z8tSTFJQP;!SXthtqBM+<9KH@a0!MvlUHxzrnO%M(EXr59Zo
E08qW%%4jH8Xe>-{M0b2K7aU@4};9Hq`p<h!3i=IXJaaV>CTK3%&h8itf}nR$>r0~&s!q;#mI}7+G~VS<j-5|U?vg9^TRl@{`S*zN`}w~zEf=iuoo&Mt?rJ^8OTp!Vw|M^GcVl=_8ho`Cj(veNvAvJ%;}f`_rW6G
_}7VY*G9D4gNQw`w@)*+&WKKSo|NX4!Pn9b&>tmj0-Na~aKDUYBNwdKbUh-XKr1uDRt0|E1i#FbHv<DDV(_sQXrzeIq>`2axER}re@QEkWQyP5uY~~6O^Cf4o6$jd+AqOFqI6Bu<BJ@pk}3Vaki+-?_g%D>C;}sV
(=rd5*U;!D9gWo!hCI87+*IF?(ZmiWYNWWmH*FK{4S|oYNhM(W=32M2p#+qfoG^WeEd<Beb86)QVpCY!G!BH4DPYwVNzg;vP8SvJOpvsa2Y9S9+{%H;dnW4oUr1YQjGIsjDd+}xW6hi4Yb$%w6)Ec&#wOd;BvkKR
4VWcz9Y97@7u5BLwEdG%;$9>@NPOm+Rz4)fd9|88P$DN3X`h)5weLO+68(6K)7**ty&R{FAY%1)Xl+qSJBDBDoGB;!*jlg^FOshG8yAC|z`vAl5pEcmw%e${q3rmWUH&PUa&mxa`I;oSBa#GtNnQ!indtomJ5`@L
%&)5l`MPZVSp<UA2G}wqIWklgHH$roGdonYavLruf}$WT4M2?r!m}M6&-FoGmiM$NzK!9dHUHmBC`9RT{ut2ni^95Jym1EU!~gJs$LCA7OTtUtp)a6?V`kqhj3A+XOq+$iUq)aOzp3AX)*MVzPSepj&8Xoz=E9Zw
>mG}C18h|E_7kXD+YP)5N9q;Ey+KPBEcE-j-ML{$h|>xD!#-enLC<}4BTNft55{_djb8h&GwayMXcaFj`A|`TAgv`FpD$fv-mdQ9_5XWwtx%7EHA>+FZXg>*k~Qa`0<G!$-Z&qIZUa?g1(0&u1P6DgIkmV&@kF^9
@8c+7bzYZE+H6YsD-UKcCfZpw`mlL*EjZ(W?zM+j;Xaw|U9pM2>v~N`^9Vd(kUm-Q;}3w>UL`~ozOC6#+zUq(=FL$Lc6IciEzZj7)Qn-Cu&`rZHw5{?M;)awTJ)ls=0Opac@vi_Ie!it@%M8GKvL@06y~`Thd$#a
9%Rj`E8u%obyBIM@BfaQx#)C(w%ykUv_vt>ZAc`L54X3xU+ujlkcabA@2IkjgtjZap`2(<pU^oXTc#By@m0xb!&GFqZT3@6@)#k4CDqrW<s#s}MW+IsSvRXz#+ldUl2@5wO%kuWfhi4g1)k=f5|SBSc$-m*IEG<@
r?bLco(fkzgtW^E#6ImU4+Y2SgV?}Y_cy8$oyOBAV2faJ%(Nd2*BZ|NIQH5wb&ceu>pis$u9zp{X<g(Z9u(?m*p8usXxLAiUH;NJ)>eQKk`LPEDQwfvG0Sva93su)B0nMV{WR)e9qe@Igz8jh+;O4fU=kjrkXiw@
yLh0i%W@Y1kArBqfNXL5HVdpzH?5E|S%cNgpw_mCU*J@%irCrkz?Wy2c&HOX=+7x@5qj}Vf6bBjsH%&;Dj-s*P0AAkb&Q6rA({c^ryAjmL6u|Bu<yWwsKF!0B~Z@<w`h9OyD^Nup|LpC(+$I3f1PhYerN@1|6-K+
p=qa+IW?y#hg%FkvQi;2yE?-Cf~Z<r-k@o&?b2s&O5Rm(cLU>=*dRrW_NOJBBb)QHqlYs3RwU<#uwW`zfP6udn(fOc!*M~%FV5|#+_m5IkP4iE&gW86pjjm}1<B$KZ3M~6O)rxG*h=9L;1vof974TYC}l@*cL1Jj
8Sn~7zRQ?El5-!Cl=~3>u9jkyzi>(lgT&^-xH~aN94r%LC91`;lzgj#Gw}N734~BMIE_l66j*Hb@nS-EGg03T{JRf-PmB-lb@k4aeGe~-QCfd1ESdjj$jmmzmTT&A2G*+&Am2%dZy}yZ5?wLnxYW)hj(6kRv=-m&
e4}1sL1@D7#NG6kBwIPdaa~sIQQxo?cPBmDTR-3UP<py`M5JTZH}-><9_6m5bk-YPQ80iXEM4KJ;qVVRg1>`g*MKPAXiBPSUd|}vO{rIzzq-NbRx5dpq(>|LkCM0{k#=)Z%`9uV|7Td3opGljR;{cAJ>uMfrh?bc
+Y#^iAz%lcVC~Bg{v3`y0d8hn$_WkW+cTcU#A`6!pnm&W-8c1PFM*^aNOlOcJAUe@L`j(`^30k4kDR4jEQuFf(L=U6tA+wl6*A5(z<9Kg9L}0}AFs+4hPDMUQdlkggVK614*)8fuPJ$wF1EnBEz7i<!i<BSnxjf!
JMoo@4fHhw-RPCnQaY?`G*8wkLzBwd+1q_g`9`G@mSK^3C^_p0i0QZFsYU}T;9eFZ;6e2y1P$OoUSl)V;`v#4x9j}i1FASq8aq$e`v+EOna%gWU_IoizAF-r{D%i6#-DR(>o3OXTa~5_!+o{<&u3_t^}Y7m^k7#i
MGRJh|5|S3^bRuBwVwyocmDch2=d{clf9+v4FjrJHv0<Y(RkSJ!)QGrTI<_GL}s|@Ml%Q({i`IsH@<*;r36)Wap(}poVXV{HvE2I%jChlt{4k#Rbd!4T`0_8@x>ZQKaOjjSWXX8hc_1Xjus~P1{9bPYp)kh4Uv;b
X<aB{`6!Usz8vmECdpIOD)wfO1!Ud7GZZ#E$@A(GNfX!Mv6I-Beei~OV_F7R@<1*mn*JG-5&4PoLRS(C=af;zz%-QWSHKhyV2wO2nmT~aVm7Xf>L%3xQ!BejZM$kb=B2ypXyONL|K6G5<mmjG0#Fxp0>JrTNM560
XB>YVa0$sYDwUowJAj{q#T#Ul!I=3DMBkpGKm>`RbY0fpEOEEI3$)U+2?RqKwl1hEt7VMID}r*7Q5hO{-+WfrKaU_&`4Iwfbco0j7VDzedNk(EQ^5DaM49tIJ7#h8WJq}e#MV<C^=ZbmZzd;qp^@${9-_gaJUlzT
3!tIuMg;;HUVQE#c3TjvvtQ$1o%}8t(z|Xo0KMO^=g(3WW0mXW5B{F$t4<DWk0&bk{DmOx3{DyZv?{w23XV6k6LW*U**GrXIV=D`j`|2eVLu)0Rx{|~nLmo)kH!Pn+}cYfk|2n;c#?s2K#2VzGM|o!ljfef@Gi~g
IKH00EW&<yX2~wEIrsUFVo-$1K~L~yR{mtyGp|>M6qoODY3d(&z<>V3*srLSWF3GW8^c)S-Tb#9gQfu=rKTdcAQzp<g)49uy9sJbeyvCz>AKc<9<os4L=fDS7;Za$2ek`&a;;4bc`NVdAV=9p<OzhPeF!kR(`Q`g
Ir0~bv`6@7rjGKog4*)n^ngr=L5Vr15hmvl;kQvh<YSu$oW3JfOz~<M*9jZE>x&m8Qo3t2s94B{P$xD*>4^wyB`E-eWxJeaFb>dcokD8bI~=>wD$p_?$4`@Ap7SN`g0aOXjx58WVA`H92`N%vSKPtJTLX|Xlae3{
;3{R1I~K4uAx<2IIlHmZr*Gcj#pByGH!%9JHZCJ-f`V;8&^A8HNQi_s7+9C+KB%psyJI``wblvWZ3C>Y@Kqmzz7m1<XNmP&bL;unVSmH^X`VsNr@-)FaQb>G1$9dyuXnaL;8$*eg8ysA@v+Yuc^7Ws7zE}Qhi2xy
HL6XebqmH`1>mN7aoagAAGyypB=~jm&&)R}FCrT@5_rL@Z00=m*j(-exT)}E>xc0}Z1Sg4ZAHXv;stczhnXy{h><aj0B4(<RgaGFo_Tq4&=zKh#p}$^|BUqC^LHLf4w}`H?NF2;UJppX4YThid1OTWNjEbD4+hh@
CFamV4H8A1>wW1M?~3?)D)yyZC?sRhZD2J*S~}7%v(WQ9$d^m$IU<Ml1@ZHgkj;*m05g`Gj5)GH%Ef*DoE?Qf!uvedeAk|7BWKC)wFoJAYln}MJ<3Il-PyOZD|@T6I(HK8U;g{0D9bXz$)cmkG%ZZFkg6FhJVja)
JKAm>C#+VF?mNMNW-doxdNl1A!LtyetUwXo)WvD^AVP;x%bFGRIb?lhcS5wBxSv8E?@d3$!0a)Y>q6PevdOv9YXZ{~Y0Ixw&ZjOoDHu}Ht@ZL8o{h2KyF$yxuIK_;2lD*0Id9ZSE%xZ2sCHLF4Fw@^^*T>O+Ts0&
PS)3cVe&$IbC*Av;)Rdj-fWz$6N{kW`@r1iJMM}VjrDZeuf^u;Z%<3*8qONj4uy<ebqSM~RpKQRhTNP_Lv%$xcqPD5jPfQv8z>B_T-NeBQ-_|$mHyJP61Px-vY8`;&{w7+O!c|%vEm2>f=>l_QLDreT)LLm*2%=6
ji1e)fO|NI+U;q1)FN6oV00g+f=d4Onr&B0j7xv@@O$yTwhfvJ*Wev<hl>iOwz&3Td7T6sxWe|Mpg%AvOoZnYDDrGs>^Il*O}=fPyYvqG0RqQd_g(W?>kyyq19;n&W=R=PX!%`u@9W^{Q!Vy4`p(Deaz2Al&D~05
^`m>CAI{xNN}71*<)Exi3_loK7Cg((tH-<cO_bf`sUeN|hmTjgUZ!w<LntL&9@%SuA#+~s|GupX*e|zN;uf$ubV<{-XZB1=_$U?TDmzU@cjHR1zMF(E?Up*aCTG<>`^%rBr_O?un*Qq0&kHJ${&$1LdFl4^?tS$X
FB;%PCbw4G+MKeU1Un#iAH8Cz`g>p}sDSkpNK#tU-b)B+;FH}4M7&5@tlC~L4>Ncnx`&|PdwS0Q&1AwxsU9rYb5zcWhu7MqYib;nd;=&h2qt;^NBOZEgL3XC*2%%aPUe=xVfMAkE==P4MPWd^^qCK=8(4=VM~uT>
ej#E`W=D2zfbtEg))1&lu#;1$?pwn=k75U=uI!x`!UztU0EVEnduD;DT*U_W0uyp*!dEWxEo<@49TLhutB(tJJz(=GzC-s&xxwk%z|618E$YN>sffv_3~S_4Xc9;g&LuB7kVOfyW4S}?G`))+#aowcaHvcw{*Oud
t`;e-QH6S|r=)(=#w3UjmenBZ-}@vjDDE(k1QdVvA{&;@`SqlxMi=X}`8DrP?&7Svs0@fSOhPr<rGynSFZ)Z(GT0eO*)$s>r%6GWU7q<3HewWrk@@*2i(Gyer_gyMFw~pTY}N|nDN|O0eC)E`TMZM3s#d*0v8thn
HrINgy<uwap*zaAW;ODTU+}#WM@D}#Nn*$F9g4ho2kw8KvmD(NMy%eRSOX1&HNS#qsMD3U!A}8zw%0EFGTTm_3SiN%1cS$D`NuU0Y9kv<bOo)eGERRWm;Ihz(7rp68@|TK4m&dp%rZ!eJ6%;l31vI}DM@vD-R$nk
`!eq6(u_b|3ZnX3&B1?c7{y>pB-C8XRhX!gZRT*U5TLFheNJA_q6<VMjeNRR)AI@<|NT*Owq&+vd|~P(U&Y~>?mkjt|EX{9oVLb_oJ=fdHZvmDO*c5bGGB=El|4CPTQ?NgT4(jDrm&vz5GP0%IPL{@K$4TQMFEr~
EG>0cXag-bE?7QCFN!DWiD;Z1sq6CL@Il}_5?WQq4syzVtbmNjL(@`HmEgEG)PS^_LhzgxW~ps}+5YKlmdExa_kmUv_OX(hvK-CH?R*?)wmqC8U7&b?l{z`cX)0CZ=<Ym&q{|?vZGMZ3XN7MZ@GM-k|MGK`8>ult
)xQ`__+e%cIbK{!>hx$VDqcAW2W#gmzH-sS%ld6U+ng0wWGsMmmz<rVlTtIB+Te4F5iZl10=^YD<a*pB1<-+ql2UwM@ah{TMu-<m{*-Ck|9c-<+&J)uOJc(8i@U`~<S#;Z6a>yBG~u85WD`@mGT0-UdbKSXTnUJ}
kg3(`xi^eOByHv(fMEEoaWL$W%>#`J{m59oHtlB*u{U=IOs+s#Y&k_;K-4Ohx|UkuubRSW<swyP;bCF)l7H!eK%!eCNE1G{iT^s0zjeuQ##~?Dm@%8>(9C!Sj%?;8S*<(g0;-}vrmta9iUZWc`NR8qmEJ>6<eHlR
e@ZGALN(<5njP%ad>y3v*vjvS{7qgkfy{x?EM7K9mx>@z+&Yz4ANH*<_r07dyTiZC?yLT1zdrCP@7DB)JRU!Y!KY$<;%?ls@|m_S;P)rItphu{`d~~1A`&wIH|-va<4dgEECS!>YBA~z=`|0}0I%BAQSGA)i*>uJ
53mndlP2s-7ZAzUsX7HfBkZwOt(HpIGyQvI3|g*TxE|P1T5ZiGd08V*#{;<k4?zw*DM;lajf!UH9vKHtBL+W|(<Vkxh_t~GKdkXUr1_BwXh1-L!luoYKa|61ePfpl-7GB$5*Rk3dggQ<_pN}%-}T}vbP`!FK1YHI
$L_D&xapF4bTM_)j{6KDC`x4nZV?}3rOU0tD=C*GB-3fmud0GK#xDoGURx>TF8?7utV}pQYem#wP#MPqTbX3qv06)IL=jr$9bCMcfBVoP4m2j^y3b3OUavpu43YER_uyD|1}NMjfCqgW?}jx;kIXD``t<Nvm|dkl
CHC?dhU9Wh)edq~``-~iF;9H|cRz?}cX<>}75GjUx+1s4NsrB@xB(^`=+fdQY`jTv;V!mJX8Pkj083S89s+7=gq7$!VD$s$4aU!4Ueej!Ypgv~m+Czca$b5nl;<X>s*weCWyngb-<xS95V%-GjHYZZF;|JE2X!<M
r)F3Dn33>u2o*ql5-e)|<KCYXPj5E-jLMUml_iV@6)asI;&HUMv@~}==NpLbFI(j!oRl0vW8GD4BX!a#8NF#0^5{oE#nsHmwM}gkF5@>5m2jxc=dS?F=i-3#KDx+QWoor_zBq8rqoI6)Z~Grq|AlEYVB5bIs5YAF
ToQGB$gjfd$|hr5%a#Y*3UpeEKl_@}G<eea195)O)vUL;9|kD{`&9}wldfEpQ#f*RgPLuVT%}1P@u0+9mN{0-adxvit(0_2QwY?rZmq{t=J-5{bw7u}1N4%=cX;ue>%jRog)h<?%lxwKI8v%`XgS2v2-jZO5aD_(
%U3a&Y;*3Fn%aaQHicqO%?#KUXTT)eAo#J=P*&i_?Jh?OyNPpTD|ZFZz%@%t*_Lt;TH4B(*I-|hspgPDY$8tAIq;8fgA#C7_4XL+Rr#j7;-zmd{zeN&>V?UEOq>GJs(2HSsSM)`x=1~$sJpX=le}`dtWpy`pZ)d+
OvI8~>N_G2Md4N=AeI<sZ-t@LDe)3Wk`M^WT3MJm-CwpM%Nea4#-h3=)p#0pMRvf+b@QNaVZzcHJAOZk8R;ANsmyZH?*S$sQ`2jcyCG9#Gd$|X9~eE=LaLs2N(UZqKrpjtK*ojDLumH83Bmfm$KrB4PT-_6a=@gO
{*4xA_+G;B79p@@bo!L-csV$bnIz>pU?)hS4id9~CIi@yT?Tmdt^;&~hJuGP(eQ~2_Hj_kn6aUFUbmK19sEOnz|QAVbVh#utbh$518y~cYH)L|uR2Vt*yXvwp(;7%Mx4NopJ?}=vS9|vM9o$qi39rjQk8|})sWU|
q{mSCc?M(?CAInR+5w^6<_m02@Y4_q>aHz#onS-Kut@TBb%Rni>Q0qX!9%>-ekfrJ9p<np8U9^#$}R_KImLuY;-%&-Cf;x3KDknpjcG5;7NmfcAq1b!?B97AcqF+ONn~p#pCJ{edXI@dYpkKFK&6ZMC@x&~KaQ`c
@mn9<S$TYlQRQ^jD$1G9NOB*ljCC+`A^PgRl_S6!rbIw#O;2NK;k;rbtTW2kn6_$k*Y4ysDKJw-?z!%jajFW~ea)ObzQQp1*{mL<J~gw|ASf_sAf$t}WSB+E;TUk55P#|Jjv7uwMtRQJzFEzsg)7@S^_*;^A{EX2
6@H<B7fE?F7``VDYb!^n)qu)iVW;=Mb~DudQ>N#FT`IISs>17yrD&DBAs1nM5&S9q`KeuNr@>(H>)&qu6l1=zGL~qRZJ7#ZSB_q+cTAME@$Wo=8e>dw-5Ya(%#F1ShBK{4<N=_pGEy&XoDZa}KJwjt70H~4yMuQs
KQEPy9EFqAb!1eRz7y+6V|c{BKc=`n$Munj0Q{QR^(5;?R!_KLD7{}k^6KEtaWOs1p_M>8isT`ZC07~{Wq8j=3u}o7{B7~XXm{DGt9fbM5vHZCffwiIBG+&Az24Wuno4IDNn!U8v0Nt4@~F<)3L(-_sx1=L|L9f-
yxYv#YR`&2M_xhg>IFk&2rD4AbgNq0a5M<+<(S)8+4;TTJ^GDsTrdx-(79q-n4((ZtE2ryGwzU?1m=l?f|Ur%h6b{kixRO}ct|u27Dp%flyEw&5P2Blc3x&{;SqhixW7SY?wmAX6!DXzC26)rjS#78loXl;G%i{-
?@-<|I4wJ?z(*cXJ4HnUoQr7R!L&$r#-n!TKr4xKF54Trw{BTFTZ%rJ=>i~sdW7wALwv?j37#@V#@|cc?g>%S0bl${%pgPoMnrwbZ9UGghD=rKXQpGOEgyLE+M2w=s}Tz_L<K-XjK1Jz7iQ&a&OB3kjK0ZW*h4;_
NLV>d&U{;QVBsHyDhT0{?GyZ4IBTqb*l%*VYU6)T&W_mqQEJ<R1LnN}p$mAI`agId)1G=G;>xHH^4OEU7(!0Ja#Aa}#PpKlhvnks;aIS&p02|d@x*)hZhh0l2E6BZVTQWwzx9v+{xseKVvGR(Ycm83T=g%l$hZV`
KKru0eR{hS(y#*wDJCHOtn$!foLEuP4oorl6hy=(ey+0@wx)os@`79yR62k6ehL5&5Lx4FR+iFHNAyPRvH>)~WF<rBba&K~<MD2uq-kbV+o6R*Z<1xGWii1`CK~-XB%iPR4)&TNAkn3|w7qC>B9OJ$)1;8O!}D3@
-f7;H$(s`joHJeG%)oC%z<-4l_0B-hZ=0CuJ#!i;AHldM|FOD(u#@~&YT*LXW?hs1S5m<;c;ZTYZH*%1Wh&0YPuC=cO|8@e+!%@7f%Y7k0v><=)!ODrQepqUGXxhTF(PS%3$Y2gE{y7vPyi!EI5?~}cE0VFZe%Lz
@TF)@+bqkb4KN~!=*@ulvg_Pw63T}OKe(V>-rV!6Bxmu}7ggK8Wk!Q9CebRBA0->q3Uy(@%{p}2OK^%$9`!w_h+f;gNbnE>CqSNBSM*XYblx+gX4CkxTc}{sOSYz;wQS$j{V@kT9IwleOV`u+PLz|6Nv=P<3!3J0
CA;XGiw?aajMvySy?SC~M;9ld6P+d?;uXQRswKj8!SG)yq?JvzWZM)N1w)B7{Rzq|ON!EbYp@{$ztENWtMWypylDSW>Bgrrkf@8#Lr-5sL9j0LvJW`wxRC56-Ic%#Wt~ZEnt}Vy;T@R~vI=Kx=mOJJHZm=vOoLnm
hC4P-p<rQ`$69I%7BBR@Px|t3YbRF6trJ|?R<|kH<lrtdPOkortm9AyW`=V=Y>yMG2<_HeS{{VZE6zu4vTUxwRQT^4UuO%5JK8-54}$l$ZYzBf&#`m-PMC_K-Ooldt<&OfJ6Yw%(uq?6L%XSl=ce;VbTH$is-Zh{
H8RqM1I4a<2a8U265~=}kImXFq`U%q5q_m0^Z6BBs255l6Lst|7#Ter7g;uXkCZR74bo1F^sI^xj-($oDq1P>%Yd~7$=OdxDI)J^hlEFW<)9S3>Z(B~#DXl@2*Qr5?P<WZE7cM&FQ?3CpSHXaxfW2&K4P|RT2ti0
5p=w@6srm?N|r0hc|K+va51J|n=<yXXd@NY?HGR)Y%q%#L5>?q3ChXsRl`d%s2aT_r!kYhCii-5*_$OB&feXg!gylGH8Ew1h{xsk3ukdIk!D2cix_F?C28mO)T6yW*ecw_&Qig|oc&3H1VmK88DELJzbq7DK!=IA
%>E0tO)ZYZ$zJ%N!S;6Q83~OKOEx^>jhHPpe<8HLM-6yryl&G2_omjxFy^v8G@#4<i-)5M*X(lXnf{w?23A&ml79;{z|rPInC(n5$Ad161<o_KjjA=Xq&yiS7wWA^c=of=%gie%lgU7XwhT$#$dMZ_e_e!5!Z_&E
J`xpqG${37<>6EWfPS_RyL0*v1}SfDXeWXoJ{3RWoeBB-LjfHKcA#t<zeZyb=(>L2=~W1sr{J3p$}9V8=w8oqB_`X%HgHH67WL?Bn|8u0eY2H3^$x%c4q>TQ1VIY~VR?%Ke~3E;FA=3{kz$%jUCeKW^cXK2!;Bco
a|YLNE8=mr_XJv>>PXn%>UWL9RCH{n$i42~or5~!fbd&DX~M&8FrqI>^aDKE^e7~0Z%@eNsBtvJk3j-}+(C#j@d^1m#>~jP1$qOZiG=|b&yzu)&8O|FDB~U4q;cQz`@pe4i&=M0<g7zkC7TytdVyfWu+w9x{J-88
F_Hq5cAYFY->t+3xlXpP5$7O*7fE^2*M>dO%<vr>+6j=~d=Vdjt3WYfEWUwK01ZSP(|?RN9j^D6<sJQw^wc}mJ)(B!+)}Wu|G?)S+t8Wz&HOI~6G{w+$(#ARq>Dd@wx)0^mD=&@B8oq>M_28@PQ;B_>VQ1iXSW`t
yEhc&e-t<a$!;_bk|(?e>98H5!#piL2rciX`uH1c4?5cSpxw$q=%{zIIUs@d{q-N%LO43KnM}v*aRt?B=2TkY2yE-_(z;{)HM-)DquTDNY_$CP4M$7oKeM%_^4lL0cGA(j;=B)7z=RC%k*(Jd#dJ<yCaNSdWV<IB
Vw@^-S-Vh3nbxHm9~AG*1>#UmjVCm0WCKc_P!H}T6S0y-s(|UjM+<)HBMOOO1%7lAA(JNJ#90|Hy`1n+PYIJFy8RM`Zu{==oOeO@&8@g+{mFpqA1H{;fs3Ea!hp0;-MgX7D78R%y$kT)f=kcMag(_BK0a$*0coY;
DA|?*dKYwd_v|5;f<sXKu;N;*qSWQH`XE)<$oA3GxvDw&?Ioe;^|)<fV6|gim9<7pAoa}6N)|g=PpLRX_2f5>`OS^>%ff^sDGc3~_5mnr0x6I|o2cLr@vJ7UnLJo?l0)rH#US>GVx=V9wBca7E%RPFT|{rDb5w#z
Q<k1W)bO7q^!N#yoc%frn*Q;~LTHc^hF`XX<yW^(xs-7n18IIM+ZFh9?Fx9qS}HM71bc@euaj-(?^64!e9S^dJQ2SJcN2srRuIso;v{jlfLgyLS~qlOh({HdCiFRyWZH%3MiA=fhUn5A8%qVGDm)^DNkzZtwq$i#
exSx)3U)ALT<GKypc(s<i2>|ZK>DR;qYpqHPMt_T))Vdhy?MsS){?^y=;9G)6#8lXM9BR)Eh~058C!DO2``+jOe=#We31PN?)`cO)fx~S_n`UpcH)Oz22b)CFFlZ>2q1+GhyaSXZs{qC>hbP^;C+ZAFenbLTL%B;
`#J7ER{cy~!E!4thlk`y8-G?HjU!k)#<dbj4b}@2G}8kgm%ANV*hq?UT1Wz1Mr`Ay_DQM2;3)}bGo1U;ylfy4HC(xJwC-o?p-m+KHyjH#kRI$59JJ_wAZ6?O(u9~RhuN9LQI+TSFS?cUf9~}Wh(-f`tsM*D&I(dC
ks`<cfuJlo1VKRiVzYOcGQ9~Z%1w9(T=b6H-NmLUDOzbEUh{R|B2~CorR-7+l`9WLj~yz#-y|6S#uuq|zc{~d`QYAEfUi3LAa-%Oppx?JKTbcNGa!?c+)Y+naR{I-?WiE<^kBtF8HBj8OZwOJdr_B``btewq$8S{
aJtB5u##zai>wIQ{Pd<gqKk`3?2Ps@!ge{r0(-T@=eTR*-JDajkV4DEXWHml9*{YO^otmNOmUV(IkDFxCrN_RM?lAY+W_|-tlmvxX3Se^S91{;{c|iNR|aB9nIf=(AO$yRhf1O+EBeVQSOv0;{WRek{%V^K;Z#MU
%xVKUQ?ID_f=7e{jc)pdzwa7i1%mErJ|%+!bNv0t`JbtnTIg|kq=rltZow4|8(baJs*EJDYWoFCj^nd%A;g-hi`QMx>Zk8Gb+Wr8USNyr(SCF8yqqO6%_!y_02zwoTkLfgHN*lQTm0HA8uuGPkPvGK0AuHQx)^-w
z&2hjl0o5Do^k<4Ch+%|KzvYW&qqC>+;i4({ttCNc{igzt_v^q86DQGt?%vZAg<ji&roYkq8Oy|=~~lDN&8v{li+tZmlOa8%lRrI%*5xcQ?X32LD<TG3@AzN!_t#Ul9P~T3~{+xz4<V-^8TDq`A4~vJvp|`Higqz
qD^)s{&1a}0yzrl1r41ocf7ZG1@cMJ!418+QK?I`;SM3+I+$z=Q>}`yJLBLLAF6XB=G6`&WjfdC-!N8zu3|SVoq_wZ%Y&k+@Vbq4i2un&#p&?AX|%jDIhA-tWAT_^T>(uf*Cj9}X9)Mu=MYI$>Pval+$Uj%NQmn{
!~QSr5GK%WCzm_2FY88iv&Nfpl*9!e%V%kaTa8KCb?}QIjml^dZ^<<p0+gKQrpFRS&T&SF$3#>c8cEM}IWvp>`g1>~Re4$IDH%_CO5&(hl6K9Td+x2L0nZ$?36|bbu)sCcaC^sT0p~jfZjpSQ<LqIW_DJQ{HhyH?
+pV4Jrf}$5%&%9q<iv;_MP;yrO6BfBLC4~7^Q~bSa{G4pd<}@yu&r$7a98`aB>2JA)-L8QM`$Bw@FtC@Fv)zT^iR4#IThEI`L#91EG8!&ayKO;a+DzEguje=e0(P--;|j_O550rk7a=DaZL`TWeSl!YK5!(wNZj3
t+^V(^X`J&jE{qnD~`*VPY~V6t9>qKeFO4Y<%~ICyYJh@FPEC3inpYkDAGNMl!q{IHL3v`?*We>!NR7;<pUf%CE9Yc%jh50b^9gPdNM+OwA7w5meS#khPgmV_$G|=BMkX~%!@dYwIx%@<!3F5tekfyP^4Q_9e!~r
j?%*HwqYJ@pbh#5CuEn;uoyd}1fXpZ(vl*MBs#KJ>eoF17Za>*TG`Ec<a67Nep-^jQg0fUtem1cw<y;zwG?T1tE8{1z<!2AJ3#sF-wiVU{!o$?AWe--$J3v`Ida%JA%HC0XP|$;uYJ3;8k7v}*2{g7;X|n<c%h)-
h@}5~BKroKbvDc0Km(U&6pCN46y|eB15@#Y<rq!Pv5J_qN+m#$EXD6qT=6?D7`VCr1HHWylb##gXmt=-?gNXb>>^$thkF{|YcU(;eJX3Qxr_?XVIEgeA$X9hdytj!YAxkv4*C_z3iuwOg_~&x|6HdA{^gR>I$EXO
!H9YRmJ!Oi;VPT^RCOeofw39ze0hX;^qA2SCrai<4)%xbWeZ*lt0RIrJ}7;bbzoCQ+j(t)vp9+iNEG@)csxPfwT_#(p6)#u4PLgj^4L|Rq{|7S<lX6bkgH-;c@qk$Kul*X6mF#*{D0<ZS>~w@#aAyf@*q#s+@T`o
9SOQiA(jS7-=)J)=|RhpGjcL!L?B`j+=oYJTy_<x!T!eo;$qk)%#zEJA9*!9AuE)W2vnfTw0GFjWllO)ZsSHGB(X8vb^K}hctIF5i<aO$B{f+pb5IlP#@2E$Kg&G9i?_fqIUg*4&>+qir5x7YMv>8#>)S_*Le<>7
?HS~e%V%g&TCU>AqJqzGQY}!#7$9x?J*G!J7rvvdjU#HxvzdubeiQG)ET3}XTZq0yj8r`KMndVrzq@`losN83oPa#c#Vzl?JAvXh40YeQ%AdA0E8q2M1K3K$-a?36mKA5BGh0EEDOt2fu&(ep_)*6sC0E~3&IT;Z
3EHu##B%~@*IpnJ@VV4o5)Q@G4?@A3_x-%##!9$lS}DiZKAV2btvaI9JnRKN1pRkY^*4_%4J8R&V`2Bjj9_haq9Z!|2R6XSvbHOF&(+&lnc=Ddl&!oUEhED34zrb~F`9L@oG3S;2x)gb9y0jS`~6NTBBeFzpTQp|
*)S6>D%WWelX^D5`i_!q{2Z%JO7dmwATJt%^NLfYRD&5;9n2*!-iq|VMyK1<$J!=<wdDNIqXL$r!eiv;w01-f7`#2}QtsUFGsNDmM;7}UET?kGc$xn-nj+LA?yZKzmn{Ah17h`ywzQ{x@#yEH6M~aYl6$62HKR*|
|NM};0HdS~Py)meSF!6DzRowBS1qjoP+R_|_0`NeMW_#R4CMtA!H$)v&k}|kFP2!!vxzp<_tR-<cBQNXR`)|vOK^GV`u4st%S588@rZ063uI%3<`l$7uGG!RYJ|*yq5UM!h*K**0z1yoaOM4CS-COMsh|rY7((vE
65MHOIIx8L9})(JotplpT_kjFx8k(Uj1*n36*v4xJ;>5wVKJSdbP3Wu?c5$y8IKF}*h80jEZn&13!M()pFvVf+LOSf`@3WBb3x7_=0eh|>vs@{d>jjCQDI+z^|+d)16~N^Fwmc+CGVkk5KS%zUjN~=FUroy5dmQ>
Bow-+ac-Y(&n4XxGGMVM8b0krq*isgB}*G6?-YJ;7<LAPmgDO6Ub6lgH-<<?F<3z`V;SsBLEqi25WJyp?*odS0Xj#yzD;^>A{q!pX$X`FS{XkNqfTd5>fuYHIw}KG29BZa-`avKpZdLbU(sNyqZZN1NOqJea=nD0
+DxEJQ9xrrmtrXIZh*hU6g!$>b841|zT4207JnNMq*MwFw-Zj826-p_wE^49P6RsB$Q}unBoB>v0+D}J#+s;;QdZOjOQ{C00+@j6Xl}dtoS+SJkeIa15i(-c1O8Tk>p`Q%j$$2Dpa#p6fcAo$59Pd+az_5MeamIR
7RV~6nlzsCGh`sAe+Hg5`iM!_k4sYTOMQS~T`l&&Ji@hQqmTed{+Uy~Fx=_E!>y^1^&lWmlo9E%+!bX7_^%2ZGxwmSo@nM$bqjj|+6H{QhF%^5TSx`AemoVQp(hqGx7ot8Mfsuw7T;f))sOiBJ+X`=zq;Q95~-`h
T%o#9(r>H^j(SFCQ@Mo+$s;mJTPgkUNS<FI*wdirnG#k1KZ!iMCt_WHEs4&|s+jJ@MpL{&!QJ#oG>iK3x<I24ufvO#D+H$ZR^@1}H}O=Q#C*$Zgi(Pgh@2gsExW)pG2{8n^|QCio#0Ksd~-CF><Ur;2g=rdD}N+e
K8>c43oexjS-X|VwpT~Z<~Y@mcJQCh6`~gVo+CSC+Ps!19~<Sb@7R49`E<feF)?MNB_V|yLlI6B{tvNdm*~=$YJ_3zvqi9gj|@v}<rwOdO$Hj8rn3cbI*;fSfja;@zNalCoCzRtJ{G(mVPYuH-dh*pLQ26CP2DSo
tIT`L)r%+dG@^#u(5lBm+khMCA6%n-^k*;pFw{hX+=TZOFMs$ybz{*%VoGKXioPiv(IntRk)T(78^add=Y%6|grhxO^q)hc&D)hEpablP%yT?HRp-{Mj(O6>bXRY2?}G?=0=s<b<6zZMeM}wC3OpbXSGXgCC_ZY5
JHI}qVoBar3P3$Tbi#7LZfhs50|u7xI<c9bGxKjf9^yDGJ(4*fx@}Okvm*Pizt#Oon9J_(RNFMYj{+T6@yr*In+H8;<Z&NdJsf-`)N-nErmVBZs@R)BV?v9^iAj7hgOFX~F|9Mow;!mVop!kwXWZqNqyU>SnM62X
drvxdo}<-yqflj~<wlCZ3)*5_UJ@W;yZY=fmnIhR?%vx9{`uf=373XL`HG0^kHeTk`tCGH#F{p1BUqZ`(dFlTr$-Cm|DgB$kHN8l!Zb)9%3oeKN^ZY3+EIO^xDHX&JA(er*;M2xd}NgRQj0u9IRvG(io`v@<!||H
kg_CrBVRcks)<G0r>C<(UiVG>=T5+BS}~!~Lk!q5-@Q__hJJWY`@VnWPHGHg&>Vo~1yEN|4XXR@&Sds(U8CCaA)8{C85r0>3RCupJb-!c*P^B<|E77q`#1W{MAZ6kS+t00WPD<x33#O2JTF5AZw4xkEYQ_4{7ReX
H@ZzT?Mm|tXR7MYi#j-FWwbZfe*JMoDV~iYaWETx6B5d}bk^F<i>{J~s%F9;|D{#7(UQFmV+%z3=I?61f58JIJT9jDlN1wNBxFw2_941RS{y9M4$)$-s+sNhlkJKrmMP3`z{`SR&i5@CtI&8eG|ZN{pSvOL$x_zp
XUh*1)3*EPJ=rn-k%QJNoD74CkQ=;l8>IFNWN^na<LyNAL36Bo=2c9j1R8j;398?x+eJ3gT@8vi8vsgbGuEGQH&SRUg<4;K@*P{tgS!Eoz*&;_>^0whc1Z&Q@d25ypY^(7XEQ9w6P7i}rBw^xI6HcZGKnb!jcY@l
w4zefknjEHxBnZGF=nBt%OsgOVgQ-dL13HgGd2}BlTN6Ecn;?x+_sb@0-}M=l#SaS7Oal3x2ckqCbGVnr9NQ>di4KaLAC}J*&9rp55&Fo{L$GF(MWN^!)JL{n&17|&~Wfw(;sOhg|jaC<HH8x@FPU!Rzg}J3b(27
e4tSbdQa;SLyrr%D#Sh5D~xd~15&+5Y``0Ac3P_flP$vbmiLr*H*zik;FV3oDxd)9xEqM;U?FTmtg>*AA?GyhbLVIhTWi65>Rj`5Qv?%PMhq=<FctU=b;m;ur`<tppAw?@>(0Fj=2Y$v;H$nJ{F+JJ^UH)!NrjNR
O4bx(d65%nm!bflx}Fo`G`6H-3GG%LE;<FD>Fn-cx?RTGHQ-lygCGje0Plk$$P9bUE!ib??JA;c5jckrc^vQfp}8h@Haxet10=M-Onj;0QjBvs9u83hwfSxlt#ZSlzktW|>6iKSBfBxmxB(7i(MJQmOsjeLX%DjN
H-#7bFk1Ol;nT@x&u3hhsW~RioM+ucj{6U99B5yW@}?LwK}ZL5MV4BiR}H*p)*gbccXS1&JaMRkmu4$@QQw(hvJ#{q{=N>4^1Q7<j&=UZEvbPGVa*?c%64QwUu#N`hr8+!{IT#RJDp(5#5I6dvAJ6H=y>SuieK*n
PA&gmp}puzZ6b?f3nGGo;~LS)4Jsvby`1;I#q3<P08`F9+SglWvEEvAOn+oq6>-)!*dFCQ-{Zrnu2aN~>-s)*wwW2KK3%KyNeC3~PB2uo#s+j{ks2duy|6TPoX6dgdw?7IeoeMdywl6R@zT@U_vnNA3scBies$Lo
75Hl)8Guz!OMV%4xh#$jB_k#FlkWQs6kKn$&EKHLFA0<!lRRUlSJQXHVi8Y};5UJ;1spYokKVt~3#xo!VzJ6v@bsM+85YmFg|~;aL7%K~WFa~<*`19+*riJ9XT~IK{*Z)VGF0lB=1Y@~fANgnV?uZwK*E;<P@xbd
$h#y)Rvl2qZA!OaIywVs9szu;n(oL7)Kg<SiAx`-BX0$^qd)+`vpO0P2n8;2+!=Q4jW0e`&uKXR23XTO*FmR<!fzB-4*SqMT#h=8IO3zEnFp6+4Sow?_e1t#bC&jL5l|*Td2D|TBq3~aGmoLvhzPfJT_?+mKlw-p
xpkjgykE3Ege?&nWx>M-G43%gT#=b=QU!ig;{rPF{rO8;=z&W4$&6B3l%-n(Urybk&>`jrPRxDmL$0|Md7vD3?q3RjEPDE#PcK9;MpHcvJ}&P9$j4@Ms?}OQdG&qCP0eN@BL0o)G?hwZ8J_^$-K}}sMO;>aRp@Hg
^*j-l?gJxIb7Y7VcRw1BVe|BjMg1(lot@nfQm}o%dbP<Vpt@=X+LWc+JogiYDR}|Bfs(c&Lto4!5K;I;c+T$O`KAMKKgNVehZnMF(Nt$22x)>PK@3v@AL3((H}JK%s>1eag8(00g=T~&K{pl6P*upTc71UI?Kq<J
+qkv2H0klsA>b?jk3?%h?I5+ioL&cfV<26Z@^R=?2V;y4zW`6X`<u_o5ec#0`&xPjv<L!A4byqK@axJT#)bhY5`?*=Mr?e*a-RI;Tio!Y(jt7+Vzu{Nz@(oayuGtd3DH3klm;<HFtOm?0KHI|9^6B2<;9d~U`c%c
y;S8L`(O5T_AXj4aw8${ihSsyZJdMH2!dM_IX(-ViVll)9@z!hpnk_#L}8F@IZ(?vUO_R6)nw)BcQ5OSi0$WW_2Va2C-Uw-!+&CbYGao5?_4js0TXogf*Rsu8b`ZH@_#TmmYzSZ4WE#ya_6_KxMRQ>L@Z4Qdkat#
)LX?S%vC%aG@kkI(VSGx;Qt*RNs~Gd7M><%#h8~ZC^-{@$6uA(i$UNvTQwdQ{mNQw?Sv9GeN)KAEtj3zISq)UHY)psZFc(7;3P+o8cuCQQCZz^j|7PFLX8GDljTYVKHc4Q&kmH+M|B4Y4qA1N5sc2%O${HytY}YR
e!-5mT*xbKfP{&L=$|<Rx(&53&i%kNgBH|lzp5Su!3`Kmc9f+x@Fm#y)1Qw;Bs8#5Wj@ePJ}e4J&t9I-jjiHL#cfRi2TdzU&;2dVpqW6FS6F4!YXa=wa#}Z}AIQt9W`#H;*2D?k9Qrt`2n`rHc`=dYzt1Hn;6*On
O9^eTexP&oyHg~)1C$soeu)nIrDv^BXt`~I2K(u=jj{d*1c~-QCx2a?>a3{Ic9tnpFVIue)v&HD$ON0WS3N)U@glD4&oDaE@qq_MG}e^F&`#5_d~VYXVVHkqTej&i`-yV&3Oys#nU+c}aurCDCPH&$uSvb3CHl^w
in-T&E#1-5Z>SW5u*&m@3AK`Veu2_U4=Tnm@&T>1(=Q;q2!bo-@TC!S1;XCOM9&+*>r9f#2b#0w?k|nNO|ZRcBU$67ru-?<2#ym!#E?F~_GC)!KQ8t-^S0(fC`1=nZCs*w*>Y4AE2_w3XpXn9HqZ#;r!JDdS@T-M
l2VFYYFTt!)Aka>rxCkgUtRi5W*zDA_@_~NG2YDf1^3nOE{D;E2d^g94M}YMB$hZnd33(R2CD?OnCGDpP+Fna5X}HSP$q(erI=plVkJ7dRh-VsL6&NwE)@pC<8Nw9z?i}_r5jokQPc^U16aP^YFTEuX*GY7{$=eo
ax|4j?e_#6rUcKF%5|iytRso6{9n(kUYk|-T;OWNdkkO5&)tm^G>mVHkLZ#=@Rboio6eNW90ZSH_e`Db>=>Bdi@eFe^q&Y<p!Luj?Dy&MeoL?ho;aq9Py3ap(J{X4mR>hXy@wT908<yu3^0w6c*4>OgMBIlr+wsy
Y4jpZBMEAw-D3D<r!V*U!9hNqDRP*iYwbuSPD99M8qzZbxtq*HDWFDEd@yQ!Cjydc)UZ;l^ngIX8aqO{7DXrkf3LT5?6rt_-sNfZ#^$tw`+uur{sqxF{i!07`DRz4cLkx$`7e!CAO)c9CQYI&+s#iXGjbGcG^=Dq
ZuPvTjJbg&!USu@Xzlv`uK{JyfRGd2Y<ME7-omB8RfU?MaI;X5WRGt&4XIpxg+5IxhP%2ybL$XZbsb*-&_>y(F6dnH%pnqXA}?^xS#MGPe_g!YX*eb`8E{8-Q(0w@Lt7{0>0S*i=rOw9v`R2vN7ubPE;TFGpcvv}
CSXRd_j>5|m=|tx^&jMze(RCgyCWwYek6e_qjH4{roQ`qcBT-B;~D94*%jT;crPJ^e|MF%n-QSdqxAEF>?TKu$8^N-U-31L(@&XAC|E*Aj-S|spRd0$%?3%(n5k<u-)CW-=6m@{^R#GEdoV$OWk0*$b?g_oFpAIM
T=wVIUgqM+Anu&V^j1X8nbkct%n<xh(}(!8_c&Z0orcpPnT%%e6l5-KD}*J2rNpVe$BoE46D|-UF`26GdNAhBaD)77qaXu&s_@Y|I9s{uT=N%m-!554P`(KEiOyK2o-=E!Bl{VWrBuW)S(P7st51#-NHb+O_A#2V
JaT+_C>RHyD*eju{aALileq)L@<6XfFPjGeCQtqzmTGtWSx<IqYtr_DGfCj7Q(kRuGRh;qZ~4Sj<trJ4NYZucN{`hdDy)=^uJdi^Q!TMiSEe-wU<2NBhE-bqM*_;)6&e}{M=@nMjbB^usnYO7<#7q%0Y$_XbIoyL
_C)_{@{zI1)OuJ<Ri2&-A!idlF4%MOu7@$*eRa!Zf6{Fg!p72&H*XBWyu;i^_ajZDx5BS_{R4_vXey49f~UgbP}i6DQC6^B`~I~v44qN<otA093PBDfedx(X2_X=B;c2nhzU=O;R%V6UKV*$TntG3D3nF_!qFr|=
$FI*PzQDrov?gL*U$JAn@F=FfarKJ$7$>vpA*mGNJIJ*GvG`X5rHNZsXQOYci^5VU=8aIo*5xF0jNOrsagojQIs`nH6|YF$IctX+pMMXWx5oTp#uEfR--dM%`5oZ$wCg<9598qF@piZAyo(jTe)=(mRQMKi&As>G
hW@281&CR^Q|)>m%mrueg$-QvcbPtKJgS*!p_VdKAC7PYS7^kMq1jF85@cmF6I=osnJl3tUE<TsUYy4++|51>d4;%Ty)4%TS1m>05o7sGK}+<#bZVCWU-p%|SmZg(Yc@!|-+n|}>$cI3=Z{@O6$bE<j2S2Z3@EAV
by|IPQYnlV-Nz5i4m|W)dc{jq+wCup6o_^8zoqdoA(#=R;EUE{giAock?*;|lm@s|>E1l^cGc<s+Rr^aeakm^LPCdAqb&o)G9M(~Sk&288cc^Io0Jlhmukje`%DaHIz$k|E|Bx83V(Wn9+QWPpM#iV?{~>)_&vC_
tGSgl&$0Lbe&Y=Xucgp^OV6f*5zQNh<9r>XjKxwPY;#$;#PgO+CFzXUMZ97R8(}*D)Vc5?YQ-J3;sq<&1C=ppBUDN3we8eqs!UY0%u6N^I32d|)EC*_hOhd?t0}U!(hiGxl!FyWS|nrpXK7w9KGUZu&139a1W=^=
pg%gl9lq9Pk)=^$rF-D-UoAl=CHiTPMEva{h*HA!l17lJb+gzs*)cs&EH-Q;wYGS2CN-8W@AtHi)lt+PPJIflCe1*RX^#Wj%Hl!)?g0aRIlMQHP-4k0=wE*1ii>gJDwC&}9lXtpdUTobR)#|mm-9QOl!y>w8gW_P
VoWsr@6@7M9N@N7u~*2c0B$9$tSV8BD*%VCvp?(u?aLC7r}@G!b%+<3$>Ij|3tQ}E5frv|_PReZ2Z=ivABGyQ{GhY05)HCi3N3enoGE~KRTZ~a91J)Ra>0bwlSQjR2|O>_9(6lI`qJh_md5h)erL%2$%ijLsL<T!
$Xf{c-E^p@a&ErqKo-V}Y$YOVXLb}ZIWJ`%1fy-N7(LF`wu)J0cV=-o#waIEEs8AioSl|4RM`PD@5W8^C8fY3JMd0fBn@&8XY~h!mQlxCm^XAEff*S<$9-T7XEC7D^4V<UAXY4;+6e(m(mf)q&k2Ef)Vg1Eaevx$
w*FxRjYij?&;h+y>3%&sPqT<fBinABkyyz5Wt)uuKjv*IO}4(D9;)g^HL)YaFwO{Yzc+|(i58XQW(5Kxi?-x_&?JW-W`Er-CpKY*yw*t=5@I8(tte2VfTW9gGKH}OcgdPV4Ui&Ux`H-iapLhxm)0sY&*b^cbs(}6
6bmG#XVe}6YEOgWQ|R-9^V`BD#lxmacp!igt)`H#!I1>=<A<WiRDtVja&Gp_1PZB)ImKjrP=@achaH>H1TI44@$D&*H+&XZz{LhcH&sVypElKJ*&P3kaLJ<ia_TGU7QRvVsjSGvhenHqyx6_^S0}(sjs}$ndlVck
ntbuVFHr-^%>bx!Is;?flR5)#t;7GWvnG|008~pe?pf(tlOIz#zR+m`Q;18hN7%xM=1X!g>L}OG0P-A2cH8Iw>QMkDb>1L`7#ZfPn8to~G~KbkzzO9*Nbu#Cx5c-gP;URhvv`ZLLtNK5Y2MX))4VKfzBFTc^mD2(
_RYg6t8FR}u%79~t6lCNiwR`#ct*Nu+-XCHCAq*i7bhH@GI;KBnY^&m=#?<M9gi(mW*ZjbYzSiDZoS}iApQ)#8f1(SgTc1>Fwl+ObInp90dI)fxH|g&sS`EjP^{{FC%fxR`-<SaRR<l8Pzl&qJ4UzV{LPJ{=P~sA
M*)}SradmAQU>e4VT7IVt9!jlEhvYzNcUw`XUojJ=&eajPC*qY-$ggP9gKm6eIZ*-u%>-cQ|eKNN(-L$R7lgbt8wr~65OF5bn&lCZGZJ4dw7)TQxe~Y;H}*%urG;$f?VxC3%^~Yz#IK}+1~&zWR3DHcp)T8sE)KE
&4FFv8(O&qz29%9KhFj!=Q1Kh9O4da9rvXsu9z8Y_g{dVujZ?88qLbCQpBV0@M($Z<mSE3JV+ev6GNmJ?g3AJbIsM%7#GuL9K?#~#e7LM8>-TeGIfG*ACvR65~kna3Z~BGu4q*R9kU}S`R<OGdk!81J6yLHiuNoS
&?Z=xx_!hDb7uX6@>NGK9D8&z1rwmw*mC3*8vXF&`5{}XJZHeD;wb1>ZZV5gSfwQcMGpIP!nGydcEFnf^0&sr>%+u{gRXaBClIl(Ve(c7f4BB?0zx84wcDAoQP&8leNb05pT8w)%-Z|}bm)Jcq4pxL?+sHbUIGE~
AX-I4yVx(P$%LqSv4_;#4t-u<um*PO{6&*>*N37X!d0a2S#Naxg~fO98%*|uZEFD=qAX6mbl^W<>P2b6q35ADPEc^mD*9Dx{f|n@2==XOMa0!sdf?+-!&cZ*RPajY^2qU>T6c2zR~U-4vBkoztAhGDM;p+J`rCN{
1-{ZV*{1<Tms<;gnWFrVM4az$3{~=rYN~gq%lPw(+xXY`0-vSzu9epaL5}^Fi^%W@V|fZ>R`W4xN15&GG$8H@)P-&5#rK-e7f^hQLgdmS7SHmad}zLm=kmt576=uy=1aG-p8+<#{<-{V6g9j~^7V|oIdj=umpY?%
fa}4^urE6K4B>ijb-uKp(~cy9p*j?yzkuOO<gKX<Yl*7*2bFKgD`SwjEmQ1`07QobDO6<O(R%D^8j|Fm-NdH$4l?meEgK-roUUbw>x6=v6_2Ab*aWU-$FIfYxt}$we&s1F-0oE57`I;+Z+d5Ns1J888z93yxHb2v
>=yh0LOnXdGT0Vb8Y)H8n;NS&@t(bhY!XjRZ;>M6W3!AG!U|$sAHVQ<bIEZ$2zuD$-%;3KbiRtK)YsZ*Ad53PrjINja148J?MEh0LU8eE+DMx_L)aP%Z%v%(jjc^}3^a&e8Z^wi))~w<y@h87K{SZLKC?1s^kK9!
4!r`>FtD@Xv3#%6=>zHTI8s}|PKgfs&BUyhf>&Sa${q+6(l7Q3r|ddGNK+bEaZ(<O8l)Bhjz2o`xOQ`!e&h(I?OqU$-eCm`!J1^&NG4jJz0UxkJ3?CljWC}L=ja$}m7`W^>Qxa0Awa+XqT)~)1RkgHC$55wo^mJ)
w9Im$bYU6!G9yuhghmJXF%@gyHGSRR4xE*fQ|$VJ6iU<(%S?JzFw~&HP$q>tn2P6VA<n*x25iF_Yf7?hlLsLua!*q&cR1o9vMHqE{wCNJ9333p)VUC*7}DA-p^zd4n`i<G3pnmtQgh3-YZo{?MoK{B>R(dK-<~3%
rg<uAi!w<P9c9Q*NV^h<z*O_~>WJ;f7k76HRzv*ix_sJ<DF*U|vcvFDppd<L=xU3t@TMe~N=N?M5W?&is*g|Gc6fetJA~8RDF9C(>eN8_?~UPMoVb_ldl>(LOKJ^>2p6}__s6f=;RSp6A>KbDJR$8A0H{1_Hw2!g
4a+?CwaEh+VJrB26uS>i(_Q%nsM8`T4spWIJ8ob9tD~6)%vvqhIw;jct#u19l}bCt5YQE(!++A^6Z$t$R$_=7qMgHIrpz~kcxMUu2A!-C|NhK;TzDzZ>5B1sal^XKNw2%zA!OUAbRLiZ{%Kd{E)?)x6UTv>LhL3-
XQU&BrSIiL_?D?{Rf=1dCR8y_fBa+v@%C?5_>(@n7f-k3Y-A+VxZ&~lSC_xlYKWvKAxE7D7Tc~YE-g2g(x+%|-^t(|Zq?BwxY?%IvGrSxJXAen)^kMP3x)<knL3JW%*RfFsaYppn)4~0)lRpS$5|AevcD>26^?iI
U=*_T0%XJ?Z-O|WK^RIy&$Rd0y>R5pZk6skq9%JA7YgdTy0jz7f1pK5ReMxEBLGjwBU=hlgIn^LB4Rob{XqbE79hFl!6uRAlc8WBvVV_3vIaORsl|D6mb>N4RCuX(tL*3p1#)3m3s&%xc5;AFLHWLtnR;5CNb9O^
EYW5v&m1O`=*SfmXwZ9AugaGuu0WJbMCT$^KOoiJ_@DiRYVK*RAWGII2ZPK~1MwC(3XOJVBme`w)k%ql-7jsayH3%hx75`KJ;oP4wG(m%Fy9c0NxR;H2NDNwZr5-0dw$I(BDwEm7gB9DW|^*%ztkLTY?oF=F)~jP
xeaF9s*C<Yx!)+JbO9Rw_f;B8_g~oLcW6jIz8Ag`GuL4Z`7zw}o`uj1o?IHO_pbkw>V+tNi-yk=vwy&5C!Jzf#2Ut1^{}79Ti5<iR@Cq>yu)EQ#Dq%9ODc!t2TCXPN!L?kW9GM4cSF}e4vh800^0?>2a=B+MfJ->
hwO1CxFO{#ks-!0FSiJVDUyjgH{Wki1G&|B(u>Q!J75sMm~Exn->E%eOoC9Et0TPDYpwxSVE4X`c5Yl^P(h71@k?M%W<om{vW&u)=CdljR1+n!iC*?P`puQ93bVP%-m__bmy5)Pi<D&_&dpCkEF)R#>0C2U;s<ct
G-izQ_p1RpF|8SQ4DH*djuf&@p8;$|l{V_#AelL<I@SJ2^xc|U4;2&kJQou2pa*YBTNAD3@t*=1^|CU_N$1gsMjHPegRlz3#O&y?obOsUkEzZj885W;3Jmhm5J;}{U%|jj%CH?1?DcY``M)7?bu{<I2;^3(OkSSc
9`Ix-Jq0BeN)x@YDL@V#yji>XqId4na2skQyVnzHGYw7Z1e7PqNfJ<sg>bt@Fvf*ZE9-J@pUy6nmawB&u^aP9zWTp#h&yb_dOkX6wooEyNXiP*J+LsDi#43~bQxUIT<2%~!{E{I+Z+{N`+Vb!28zvTNr1{|-6r7z
n{qQ}^=xR%+Jz19NgLrEbU`MH=`a=j7VX!JjW_92n$yL11uYg~f;9*@%HV0;SxvxgN+XX!oJ|8Y3aoRTC6^KNa&f37weFu$qivZowZOXG_n_N0+Cg-|i)5r@HU)evaGANPLz+RLpfLrhz0(lS2~)0xmWpe%8c}Yq
`6~XYLQ>PQ)d}bmH||xvE39^G-vtjjbptaF5v2mOcWy?Y)7tu-PZj@o?KyDd!44PL&aRt-7Zr+3jxq-Gj1|6Rbo+!m1z7zGOpID{B*uE_!bh{jmC%36Qo=@$TJGb?)_A;}c2*-HiEdn36rZE>xdnlzy;TW->qkN2
mFs3+KIP^llEXxW%LNF3Gk)fWa6o0DmuA~RTQDy^s#EmQ`ip7QwywF%G~TfQV0t9Ez*F)w4%WTg^sp}DU|4PAp?fds8nkzB4qmT|@1=^gg=*6q14KE(Q*PXC1H;TXq|l=pp0a4DE1gHCO)H(;Ih}yV@saxVg;i$2
pHAQOD;mI<EfYrm-Su+FdW)LED9r9(yL|_y*l#vnT_fGaHzRgab^%!|U@c;EJG&*}IKW`~<wX2sgAv-6&rS;gK!$=hhf__B@}99-NkW1Y+%2Gfb!ITv%}gAOF=xSOHsx_xw?QtB%#t63G-sXYVHb$~d$0RW^<Qj1
tl1eFv+nvja9IX!utA+9)#E6P6R_Hh80@`HYt0@S?3BU<Pd$K(Qp3ite6(&ZCr?Eq9C~?<xG~{<tMu_u2o@!!7?qVnuDYzB&ro9oHUkkV<>~Cm1L}*6tFjXK4;h?=y=mGgxzEixf3zbRH0s_gu|4#9cH|E+(d_x^
es(;<x+96&W{-Nu)SE9SW2$X-0;$aqg^Sf+`kerQlhH65F&Jd7ootbw9iNu3b0VLyr$;jNYP+?xVYKjvRs71BS^KFrGel@&uVqPXjbD%eOw|f|rSZLl7nz0uMYx<tQg|T(8EWpmlyon<4sng|*<Yv|Vkp}Ea>snD
-Xn0j;jT!9^BMBrsp4_3zUALr3D4i24z|1VqM^T&8-5hWZHTG&B@O<a<Ij8}f!+IMmh%<@aA_={EA|;lWS^B={}8ArP#3=e->LBlxqp%OT0~;g=@e=*S7>aJ8|e|I!`w0W6VcrY-hoG0q+0IafjGd(RX=AkFz!y&
6jtZ<4q)L<cUv$LkwV^CmafOf1i;g6d(amkG4}P%ooA6ke*o9S9IdCMFw%_fV&uH*&p_xvzjgd0<EUR8T&TQ$&;uZ}%p6v!w3&)rn^p-1-Z!2N*fi>5cK)OC8Lp@%<79hg05|c^X^AiL&^K?+YS(S-jsaXm0np>O
EVIxCNKE}JDgWgo492{W>%%IWDF<a4Qnp>YGk%06*w8ps9O!2jxd@(|6m=n&o_PG?)H5Et2)F-IB*y0Ffcc_qyHKB#@uQ?NVD$7=%Wgv&3HiW-C<v#PW)qu|y&8>TXqjKil~_l$#b=$P+V_C&nAV9uUyMW>v%Fhn
7b~VRdQNF?i>I$@^XzuiFB)S~=U1G<Md};ae7i3DECol!{U1nu2S)gE0;PNSNz&+{bpu7N*H(gi2B?*x*;Fj!ul@648)<^?A<@4F{9q03f=p#OT3dLsSQ%9B$X0PVXtP3iOZWYPA(QRs-E3#e8}l0l9*F2dK-FKW
{T{AM`{5C5GOsG%KF>!XIwiB0s1PA}9gf71fLNk@fC)#qom0>Y0oS7-J)!Z%sIp;X5{^osjSB3Z5ou^gEsZ@5Q-1_l2{1h4CsYLvdckXdk8S2Je-l4L&Qw$?u!H$g@lHV*dnBO<J<j%~seau*;-Prx#^xDog;+Sp
MEyImp;4iJgXG%g@Qysg2HK1Rha^$X52z;iQb$sg)Z?=Whl*jbD`tGiX)?74UIM);`V~c&SMHDr5k&f`>U25=kwjIBZqv9vSng)YibHE<KRAq&&gjQ|`w24lsC;b(>%Jo~+wY>8y3~xX^E?xx!N!=c1y2<txvtyx
v?gF;<84NESSQGZ_d`8=*UG_yuZ>JGP-GpF-;nF$wE<Ma+L)K(%9WwX+T98*mA-5xDB-{ziD8X%2<?IOK@#BP1!hlU(N}>=t;`m((-96Xr0wQ$PmmzmC$61j`hOE|tA96dW)b;4(z|VI`86FJN8}BObHh>p3X5ve
Opg3+Vg3^}%bc36_+BLdbR?Q$u!H_b<QlsUe^7N<gz7l6jjwhn@-ge*1^qO}BQoQnS}qlgH{xWI1kZ5U*pi5juHOISSupFIjeW_|SP<c?<_x4N1yFjHz#0}>@VSgE9CJrNoE!$D6KOM?E3>(CvSUXP;e6nu?03w5
z@3I?0_~|I1UL*j&Cv%EjD}NqKj?EMG)(@8r-Nx9Fo!w9IAN3u1VW>41908!k=Dz4Cq((hu)ehzd0bLH+2*@hodN_}SZd2MetS%$DbdWkrQ_<YqN23~2~NL<+g$2$(PVP-M&XBeQm5?LIGv%Ot-YdBpFb8-OYZcP
KOU-}X>r`kMk04c8pTT>r?Q1T+gz&jwmtTC1t~NbC69dfRw<0TjLo)-+z<H6ItkVXGLri^-A|J+R7`=iLkf!`)s7eSyw9e?Bb-(v+ASHW6Kc}GInxt#d0*Na#Onb1p@@^|;#}=FoGu`*y;m@R05>UoN8!LiU>!5C
GjZ<co$|1*|BpT=m#xe+3LcTD%wE;l?@JAaYy@4?_mr4cM0I0BY~6X*@pATcY#B;*5PFhSUeK$&T!ju{-eh0}BYRD{gFmQsK{LV%y>Zq+CK_)O)(X)Nq(`lE5orWeD@A3ETUfeejE_;!P}xCl`WM|x+BlaU;JHPk
t1wrJ5&U<^5`~~iv!*NBe^)fEy^9+pi+dr~jF_WN)Gbtz(+zKX=-q<6zAqjUZSV=wi(+lVzywb^h!oiF(fSg$mm8p{wl*^*M-gVjo3I<b@+VZbEdiPuUocp|doeEwmi`TSBifEa>g)xH>iDngsfZ+xVl1)*`Wl(m
9A6w}n{teWZ+1Arc&2OKvCndwc{-`E_U9PVI$7;!TVy$0X?)BEeim^YuUp>oR2EC1Dc4bH61HFWB>a8~GaU=6N!#2GQUWsTIY9slR1PwCz0bEU0P<Iu7!}5`yjfr93A5v{hjMOQzfn`C-l2%e!r$88LP`MxH;lQ>
_Up+!Uh7pE&*TghpPcX&)JUVRU*LW&&l+3!n;zGZ?|$o;@!Qm_e!^Y1v!kmJ!xfOb3d4NpMw)LK=SPA5$*V1WvFy9}+VmP6%gq5SbkUG^k5z@Q=sAy2*?~0~`C8|v66TI;x=xKK1V5Z20+E==T>$uQwCdSX{)qIg
Juk7~WOfr)Q8@}`8<+duK-_DHv^~}I|ETuvYhBcJ1d+>(IKO&Y#x-6H0I(L>3Wl<`ooEpSmGf$iZhZb@1l2#^kloS0IplQ4svvdU0vDP=skGK9e=~<eI1>XrMvn4M!fQQ!2?8iFN;1Zb(M0m-a_vk5LluA3H%A*{
z-td;+fgiaxUq~>=(*iFOMC!aaY-i5LlR?>sr5~}1Nls}yVD!@dLK@bxR9u0kYxeWf15Au)*yI$T|q3D*L00B;ONf&_uTN!CP}^6Vzcz!Ze|;SUo8x?;uH9EAImBt3j{<(5}-#J0nmE?9IS2I$?f$?nIJN;>w7pv
u|G-9VB$(x23;!LOIsOdS6RmfV;xdt>Kg&++k_AAV0ce0pkPj~pGjRxBzx>fj2gpltkK1Ytg*+((vH8n6x1sD*_V&8UaA6N38Jv<35nVbYSu~TN9y79zf5fzGl$T&ZALL<g{+A24W}@a)2Lj`sxU)KN&cPq;~A%N
YVfi;Pmlr(D7FM42bBKBL}+64`uRImOO<{t6|SLB>z3h^WmA@e7ecSdjAeIp^fOkM_Y-h#F;;nJVSM4tY%9bT!$IV~Lntj`nop{2oj>9^#|LdL^zNrxCq@;w_ZUbE0HNDQ7RGE!(O`rDP9_EWKA=f8)Y)w@B`oFU
da*{b--axtGLeQC=e=Wd(!;y8uM*+s<>-=o-6Wz<)LBJ5I>I$Wl4sY}+`w|-IRf1Z=LI|QSTn2U3R@&BxQHR9MUHE>k4b)QFN04j&Yvwhv3*M2@bo&44xyMIcG~ya<FC|I_JLP)|EdrM|D5v1>L4XaU6!KE4s~1F
t`$_Z>yURwP%q;Y-uo!205Bgqou46+N;vBAGk&zpQ%<cLyt_%TD0Mj0(B|<<3v9-|c$#Gk){a`o@vQ3m0n(il#(v9;-JcPVbU1vzv)T83E!#eVm7)F9pb2MP=^YM{Wg9ZcZtOTaU7y}2eHq&7QI?t}?&yGG2u`*2
y7<wV5v#;e$<__z+xAxlOJ=ZnjAfj>%eXJ73IYpKips_0U+(b;ebRz`^F3H&sq=HH;w7kvaO*BwTW|e+c^fs(JijH}K_P)K1*7*>oxMMN@onv#pIN1qnMSN2OcLNRgNt-)K^@Of!!*qB(YpATHBS`ZD5H}3b)Ik?
!2pmEt?oJK6Jd`J<`4Q~<*CH#qSI09QF7rgHLi0(Sb>BnXUKXE6Ka4i(Ban-pPq6uuZjS)-A<4D!rlhFX(cbWJbnA~@fZbk2sLv3?8bFZOFHvO#$Ew^bo_ePKwXI8b9VnO!|z^aC3FN~q8{9G<=5Cjss~-LXH5gl
g`V2^^>kJA6|I7{fyAoLSJkARmGWja39rbjn~yFf?~!Z`H>n3kBVxKqwHSLEtZ(pZOo?-W)s&9@q>CPMep_sMgXDonw$6$$LbylchhnBE$&Znao16C31WEO2GDr(4wA8T}O$T%rLNTyK-n(A~?QqoL`*3Sbk1(IA
PALA9yC5A4J<W!`O(Sy!)#LTk6)_Ya#ob{vfFyn437QC;<6uf;hjX|P-*kH#F!LKnU-$JwYt&nxcnmf8hlsB`t?C;I$QOpa^(`e6$;?i^&Lg($i^WND3=BPSq)NWR7<KOxhr#jf)m<OncIrL`%d#|q*mmN5E_@Bh
M2I2UJ)&TZCpvqjg4J+D0pQkwd5UkYjnz#3+Wb-}3||x?NdkcA%=p8_r{kM7Q!L6ObLX9f#&+Bzzb?&T(a%w=ql4?%MxuWZ5;!iIdZPQ)dOdtgGL0`AO8P&S)$A(sbi+}1h8LiJj`s9e^yHx>7|GFDQ|?MdF4mji
4f$2OayzG3pp1ZOb7e9+0Cn2sG<5-Obxut7r_<94@6AG&)k8=@-3-PR^zp^jwu8*O;CAT1Io~bvcT(u#vC=ihFp$n=1%!z~NqBr*{SEd+sO}Y}DpNNMeW_>jU0uu$$~Uh~nsY9`xHm8uziq+k;sv}~a#K0C^fm%#
3e^I{)Z<0?RJ(+MJUb|sGSv)TT-XgR<IsLGP;}61VBjHxGsME;iAU0cD6M$%1X)US_$mX1y2zA9?r<ie^A%0kBy@T%WI-9zSW7M2)p3sEo)bhVZ{DpkYqg%pyvQ&j`V%aU&b<!dY=`<sRX8=pfhY+kW2Kg+|K$Ey
qetd`9l?7?Y|a8E;$az_U&)w*&X)pa`XLMwhY%`8i=NgEw_7+yBQCk3miUhb(j}}dRQCd7;E<RdA^@lT&ALrpfiIuN;3p=cC}wPO@MDIe6gDpfdHxh^HKO*s-OZcLM;(;1`UT^gJqn7dwUqxh(J<T3*5P^0Qd%s9
^^zQ_pVMZ}gN;^2swCNRKNJu9gpU_cE=9fFi0OA_G%}}y%D<C4?LZ&N_9#8CRI<HUP_YX>f=6;EVzy|5H(_x%1k-YSNB`^!ybr3)9=rSOV}i26l#cJ?h)i&dI5)rs_2Zmmlv3r>pAVR^Ie``_nUI|#KTU5fQ=E*J
Tqa7^ahf$9rMM6{+076d9ecLsY-6_2#9@m=Q<-R*UFzOfFXK&27bj-4m}u*~I9urY@jy8QGLcF<pbI*4;cvW5lDr9jnWWLnav=a2Z-o-n$C8jbDfl~@_cFu#tS}jukA6ihI;nbn2=^(S{a6I%2g@z_qW@s}q*wt6
)1Kt^n$h^T+s|>Me2ioy4*tfcST|(E%`jX`g9H89P<^ULkKPTOi~M81&@)CjwxrW)Q{zr={Gsf{?YU|TWwA|<w<L*o>3#E}?1GK0grlSZpA%E6C7T_vr85aO<jD4~xW57cQHH$Oql32W|H&&ZNLtNG4e1I$5NOK)
u&K*v4z-X$=GQZ}$cXM_w?sj>kxYZJc!=z-{23eAJqRx4Pvrr4KqoZZ5KjZ~D|rP#R-m0#HPS51F;VG*F7)Vy9omgOAb4i|7>bZaEgKOKxgBFhLpy|6Ku>uOC3-}X-121(abhvPL{SZiT>Gi4Up4(+4x56gmWPI@
KIce@7*n;MLBw>(Z-|PP*5JAy>E2(QhRtW)W}oAf`9b|Cj^fk+uP8JL>=|VWJ7Dm?+1iQ9jll`N4|<`QP_Mq~>v-r;FGm6UFly|fngI92)idl9^OJz$?1YF?^9Fxtc+nNHtgwf<{Q3v+nQ>D2pc;r7UB<GW%2Z${
VB`T5_IpIqldYJEK`H8u=COE=u6_3rE84c=FZV{=Eh@Lu_vx0jJ31dDl%RM6fEoM5H{_RDasz(8U^<*~Q@19hhG4kz=nm=mpzw$QU{O>j0n)Gj>PE9XS5anATxEirZ+}U<(ZK7#*&Iz2)rvCoL5vKID_8EPIcSA(
A^oLjqVCee6SDouHV^~icyEoIUOkA+TN%Xshqkr-lP76cX0+)M`g94+`NSng0MY)M<Qnjl5wo!2W5N;|<)x}}N76sAR9lv0CtESWmY;GmFrZ&FC`<p++P8X(cgCudVpTHtE!ZtM`lFTB4jj3>KRnB)8CU0mU*|8)
#C$10%sy7E<vWMfb{KhCZyKGVE7nUfz=M0*lhg~#$DrtQ(mE(P{H`+@L_z%$umwvbCvfEDeWpCl^LRX(&GiKRPx@)V4u6N^TN3bJI=iz~{W5F9I8#ac^{ZsEFNI_@?F_@&5Vo0_ENhZVq6!w$3w3DW^D3|$SvGZK
9I^2tJU8+w*5x==51`Yl(LNGS9|Y@y!Qa}Yx&VSEnXJh${=stW<^vpu5DNl{;v0hwv4hi41gbeWFe+;ZXdJTs5is10h;OcOQr#Z}6{ywGtII%Yq``#yd)1I3Gx8&}vxno1-xI$=9G+g(3hu~;Qyu(_;;upB!@<*)
tdrr+dk}Sk{@?Po0A%px^Jv^|XKn1fF*(KvCpX#h3`jD*eOQ0LGD<=`RbrBQwn*d7+Qw;t-v|n!SBL@>qfu%1TjKJN4NHt6C}Zl02`Zf%_x8pG(yXVnut00k=x&tUgA&R7_0lW?mW?{?6@@TkW;KDVNp>gQD?rIJ
#3v(10j&g&kadp^(O{@6xVx^gq+TmlwsGDG<x?9W`}as29ct6^9z~*3!YMi9BGB#M4s<g!XhXo}9o-vAq;^pGNL}Bl9O+lTiq2AeN0NX`N1tiK*8nfZ`i|lOAeaQG+4b;jKnV8TWKFnEz`5IrWvm&YN(sS%pc6RT
UZ56t8X7euCNI2LXeSZ|#3>T}KGxc(Fw{?o$lcI)WY)s(y0h)h$Y-IRdT93#T{f73O$7eGm?2usc$=OB1ZG3r%^UcreT#;&WknQ<&>cSOLXoZ(O|adn;M^k+jq|5~3mR>_Q~J6h#Lo5R36%;8QZZM<NxRW!=!e&b
Q1IlJB+xV8Vq-W~M6(1ihWn9}FIv(_)W?te*e=3KRMnYpbgX)x5S1cB2L_cQ>)P<NpqB`(zFsj&J$1>r_f?d!&&4{yD9($?urAw7eLukEVB>_VD~D~<Zm$TIV;F$?AUufoOzn)v{15^HDflDzqV*c1>hzOp%4zEM
qWYYohq)Q?4H3S@%U~}bJ@o4A!ROvaqtmUh@BUlNDhndHwK7vuM5yv!gsw{kZ-+(Wt-o*kGKm^VLR~1jmUEycZOHm_|Ma|5Qlq)8K_IlqV$TG`iY9AJr*>L*PZVz{3LMg{TvM|Kzs8~&*5N*{UVt%y>e(2wjQ&>1
IQIj6B)qiB@+$UcDY7kSgEx&E%eKWy_KPDk{2oW$!#<15I<Gwhp%B*3YAZ%<cokbbf>uSulO7O4h^O7Uw5FeJetIdsmM-#wDm@*g>Su<p-Z303c@C!Mo9ev_9GCAc8p0sb!*!uK$-7~Ok7&+#*u@VhR7)*>Cd-OF
w26SR{=FMJ%HT!kl_D%PZQ|rRlbE%mUT+{UD1^pyYaUzwj@b#`=h09ff})|WqLO03JI6<OB2&4VsYT_w%M~P|UErHB6UmC}#o2$Mq39;yAOSYpZLXk}eEzz+fKfKCHa;j9Kv_hd4BwVkZpN$A1xw`Es8Vds#}d}J
O5|+<huJb-+*LY;A1$4LOr*#+?n$h2QVuom<!>9!0)E37A<x0a5Hj809h3y4<xv6XZ>Cf~!w%$YGe9wE?#)!HSA79I-?W)}8i;58;aWh)58jk%t6y`^bZme*bS8J`kvu;qu9YlB1w}8yLGDek)YR|krkM_j)2Y3M
QOVoA`+lNZ)1ASwP)GLW1ysd4t8B>+VO;e;sbPql6{{N*wo7M_O<|jPRfmM1s$Q`XjA!sh@xa&0?Bk3(!gqs;-?RJ6(g5(V-;g|Tuj%p-3P%yLWh<x*0^L!pj5k$hB~o%5(_8TK*Mcz`QeB$+7SDZZVaDm=Qx3uI
UdqSfx3MiKWa4Mhk}HgR<!5o2-7z7To~!L^iLPSQ7n=m!-r}b$SVj3%ciWqoV(XD;fEHs!PtCov@M7qqopTZMBJtD3w{WL5TR<_|xK%Byz3!Mx@nBc8wiLAh0#UN?f4oNY0#+)fn4`;Vi8d{*bS$`nWxRlxzfW-t
r2bbUx|`*)*l^DXEjos`eJ;&_V5Z*>u<&B$N`lX4GN*k}HkkS^(%NNaD2Zw-n?!sUB#(R+?`tG_%NjuLc)=x|?{xB4yYOTTrq|yvnEkEv0w1w??T7$G;5nx^00u?JJ>+g6YlGME>kH@G2YT8Wwt5N_A(g_1O9-OF
9h0B+XmIyvJ~R2o#)Ic*_(p4f$4>5AXB^;e3YGBWWcBNS{vX>Z-3rh*cCgaO&eBNpOCT+e5}FJkZhQVy3V7NpcW=>sJq7LW!^YzI51TMr94{nl&XRn|Fc&pU=hNXnePAMGD)iPw0zh*cUsUTs8(q$Fn8%P4%pr_p
q{C3=o^KsI@l_Px`a0^|vxW(n-&|>LrMjGM>J8L1Kz=d4?gF<3nG#{<L9|Jn8gDO{9NeEx_L{=e#K{E**7iNRFHOvd+AhP3VeCt(7X04iP~$PFwd5dfkU%Qxhwu@e@MFvq#X?R-8y96J<qt;&CKBEN6`g%=oBro;
hcx8(lzVg8S~-+QyeB3Oh<K2HAn-DYpL5AcbCaY;w3uZ17g_Sp)nnvse3kBK{GuS${P<j|KGfg$i~!TuB#$BzzY6CMI|Vd=mKtn|$6Uih?p~B#ykuGq91e}@eA_+Fdtb#N!<T@#1QFhX-fyvDX8VSD4u~0UmOp7A
DH5vSZ$peY$;3%PkJK@F8|X1dn%}<R`^Fra9~w?wZlq7-`Nc#|R<fB}$Tz^?T!`e<(nCDeUX&km`fcz~kfo>368#f4oz+qWweeXf+bOn+Z7c1W17IV{tA^Lf?%@V!SCuoUgkk=nvecb_nVJ-D5u301v?#%x)qkfo
X=J~2yJ(fm@2&o0xGoQYUfWHZF>ani3&Eno@tAh-sxJHj2YrZTO#PCz*MSD$K9zJz%vh&M$6s_>-vVfKryn<Eu(2Bbdq}q3r8;B{@4{iilQ37&vzTVWUuj?F-=Cw4M16O?Nr}{|N9^@ST@j@n%FYW86AN)0F}lsi
-^2?xRb8U)x!Ys;4&bzzL2AYf4ZTGyEunD?`d!bC60F*e+hBFTOxf8n#F6ZSPyREJWU=@?YptuWKBt*W3i!>@kj+0=Mhv-1l=m|hS#HP|=!P$&Q%A$VY~lJeF`8OZ>TtnPbde~t<~z{7=kwC~>Y3GHIzRRsi1(qL
gW}n|LI!!}6kqQ8TM;rQmxTJ=AwrR{@84hd>u0!itCY<<i{)r_+8nHWha;p!6(OxR5(F3C!p(%^yolO)9?AEpCd$&Wy}3OiGHhvfLa71AVTclpRrxw9-9eGOY<ih~>cgj&x9ce+rNyeOM04^EH!Vj+tf1zWY+6PS
ED673M?{h<n%JmBLmc2C`m9c-p*nDfudPSXiaGRy`cd9bDkEHmW$KPN84FxfxFRbc)jGMO72z{~h{wPjv4d>dW_U)vea9g@OL=txa{?rUAdTfod$a3$c0O{|)g+|_Y{jarv2Da&43f|1))8D}h@C(h7Vb_KxY+wh
xHUe!LOr}p%`ZB=dN1&xdl_P2-8ZiIo0%<YrW-3#9``krdm(Xl#DB4sOzC8&@zb0@Fv#G*jtPCcZ_E5`K3tY5yj7YQrakZkeJGCJ*x%d_M?nxM2m5_#%G5VK3{*@pxUNHiw=J{vc_&~AXm}k+jW|bBHMVI+vB_bZ
>NPJ5ho6OUiA8?+`@z%yGaiFU1VwIzNrR<&^ZU<YbB`2XeC@2x52;<UIR0ntsc4PTiYe4Ph7i~*nPsOxjVnn5eQ9dFs=%j}KZrK=h(AmPlEH7Ylu=wHmP5?J&Rc)ORe%evfl{B)i#dFQ2`$F?*=jlrD4}mTYwLwi
P^;~T+WbOe>nBQo#63Fpzz4o`cWQXxd@I?&58~(6tpgIm*MXkPZ1=*>3pRIE6!;=(q9tE&+4tS}GdN3tR4{4U#Vp5DLmc$bl+zl0M;PoZpWjR&-V3OS$P>4}w?Z?lQTO;ARxE0l>X?48&U{STDWGC^57tVpT=6Q*
Hoe6VCscj8QMJvv`CP$i{vh?%)ECDxtCRaeERxicl%DQv0z5l^@(8#+X@Mb!TqrXWPQm=<w!<nF+A@QWqNWTU?J}|wz`$H{qqN0)e?q<_8dtvN%<*GRpYxA9E2;RY0%FCzG0m<)!V)?f6_F-E|IFk2(k)=h6vwTJ
YO<v%YsndvB&R+jB2sAJVm&9dWzGwbFWD9ewdTMou)1SSujCEDrw;7@Fx3^nh^!x28<Q8T(k0Vrq7CcTq`uU-wb6Ch?PK!zv-hOdcZP3$?p(<2&*PibHev(y6=dj&Nf)dt@A0hcra2`y-&<wy9$e5%W#W+dlO%Ei
$cLl&Hh!>Cr68G%4KT=NC)`Y$aTIXM8tRPmnU3Ur&2MK<jYSz>iqB)WD$Hlx0p;GU{R&7shjyu;@)3k75!y!HHEcs_!BYJgYz;z^WH*X>`7_)v6%Q|v<por{1h?VoFRDM)FIorpoVR@MZ1VC&62|M)&s3mq$R{%d
2XmWZ&+ENLt4GrblLL55VHKB)ycq>gi>FwqCt=@VvVLANa=~FgfcC@8`8FUTK0^e4)E+5f0e2+^uIaN)y~{~(s9^Xb1IJRdjXVKvm=HRl6<;45x;sjv=W^N)np{gU%VtxR0FIKRuv_riKL=fxgfjcRFjmv|dZiP2
@w^d#V9ID9;A$b;-=QY4T5W6<%-7=2MD57(RUra?g)Q!pn$pcLJS#xd?sN7C+!Y{d2QGqE;%B`N?rm{P0o~wnZjYHSNj|^c{sq#cPHFjE0LkHL!2^Lj(1U_P6M3@E&DC};S&NnT5@q^CW8aA0R4X;JfPueN&|hr9
5xh3v4>n~G0cmXqoHzp=3WT+XxRNte6a?MYK6>1kG5%gOxWYLd1y_Q%Da2CofFsD0fZRzb8F628Zq1OTAYE6zA{lF5(Re~gnrMU_`(+}6Fbu|dP5RVz+Z-3<IFe=X<IQY8@AvHqARRZtK;2lCE{wF?o<k%8=x&&n
`zu5uI`9Cy?+U7Y+QGa1%m3m7W~u*{v=prRA(lx3e*?!HU<Etd1Gfo;*T{{oq=XPSe~3Ohidsfh-Qj!fEjKuGmM$<^ycp#N0j_-M?4>AK?^Ey)AdT~f0jdc>twu<Ue$ox0deK6l1{iJof$@dvd`+QDlN}7WNnDFq
6kW3St2MGHXW!Ki<Wynsm{HG!s(B{0U6*vlMv97U;#Ep{SYgHRU4<%KAf(esnHHc-8gkc_<PU`0UVpP+Ar%4#Jvcm$MX_S=<I(>tg_Da)QK$zfM-`WUrf#vp_czUA45>C;gJWr@B;KlNqNXI_N7ko2BO+Z|Z8R{~
nUZ7a*_5B2<Z&=H#@6gL{7X!-Vg2_@HY7CSoEY}6F>ek#GF105H0Lk&HLHO-usJ_a{!S`6fV$b^X*Hw)s>{o38iCmH9(?$)=Xr(-P_$c2=VKUCg{Dnk>f!@5s1X22i4tpxml%BRm@^guk+xa<ph>?6Q*5Y!&1_5y
0a*MAGd2;$C;`Ly&}Vj-vNdO(iH0LyO60iJET5`WRwCfuC7Jw9y5%;mMwy*LiK7f@P<4`%6FFI$ac<${ogfs0<ug1zB>EuuY;L3fG89g~ImI*Sw3MyO{{EM?t)bZb^D#&H4a%A(Ax2wcv>1S=@q4hAOvTgmGZYHY
KqREo2dqJt&m2!j-f2$iwV=iU3T83D+~k{gYm)Ikf`x4zVL(3}*YCUT8<12_8p14;RvwyI^zB<Ie=ftWdw6_Mkw*$K&tu6b`kdzTA-;qI_i@X1I5RHXqk}5&_^GmY+bUw-98gV2^fQLgw1_UlvXfM+W|!riV6mzS
kWaFmys(T0;c&GFfVO>XwfHg;R+Q~x)Et8+V_clX1T(Ot03-I|70G5^p-tU;KvIcHZH8!wngkS^{NCVJ{lg!-<2erYwj@Bj*&*D8*kPXsaFz+J<vqg8#Iy=|EY$3GY>H~iXlbZ3-RTL>pUN*)QTa-1am3a2O=goB
pKOD{V6ZZGXz7eub=DxLlk1uD;OssOlSVHcnV_d`;P7{}t0G|8j9Gzsj%qtPKz&|A2GTV!=G?4&t{ad!TM5}N%CX;lu!}oloiu}mMQ<RNewV^KJkw<ypx=t*FOasWns6&1)c@D2?&9{xZgz74=BVpXSj<McKhuvA
B?M3(SeevuZfneE_|HT*b<{CUB!)C%4-rb6pgH<9yAK`|h_m?p45%-a>|xzmaSJkIt(eO7D;)ZS^#!(mCJ<<}OgoBqFWeh(y-h+zZ1KE^S~7)628N_U7BF81Uw8^7|1E#UvLoCg?-Fjm&#+>#{k_5?q4&ZkT%#qe
Ai_ggiwTlmjx^e4Vmz{sdB?L&FNrs<8ti>x|2>(ZmV)eZA%@UlzsvIx@f0!C?_E|`$JdWRRuCIudIleppvK5U-f(00Xt^_8-Qsg@(<8jq)I185+ehbt?EHFB(hBSwW7qzjcw-#e?cfq|dnv||lp<(q-c@&o>D+Ha
Bu3k*$J^g<h!WRZi3ez~6#P2vN8o)zqG5&y9dCO;2`etmX>Ov_aTPlcSDY3eX!*ZVmr9OQy_BRQ?>^gpel4f=)Y9`NiYU0$y~c<2$)y?S=IM*?dkB=Nqy7JU&~&lSn)`&<EAjlv-s#E)gXso;4}YQ^0a}1?K?;Ja
f+7=$qvUM?muU)AdRTU=8_ybL3XZ)Sk49aAx#p~MTDvL)1yz*CuJC2{G8^krY}vK1&jj&s)xn&=M5>!zt5b4Ab~-3Ivv;ORxeh1aASPNL-&n7375lq^KWF3$Jul^iv!E5e57x#+7Vn6W!4kq9%sp4*GR%Kn%7aW!
m!(B<3)oZUsIDvp7pTRoaqonToJ(sl4RS*Oi25zps2|}LW=l8K;jhJ(;2A(?P25hHLWS_LpPb)MxUMLc`G2ww7|9aNZ*V+j`q;&V((Uodb@);bQNVSlY5XgzQg5=C!lf}@a0|Kb4|{+lW74#1OkOQbB3!rP5*UBJ
7aW|cVuNek*=tMBN(4kRRUhv$J)A?6Di`@<@xDExE#Yy!vPvi5NB;;}u%KZkR$ntzVu%Ek!!cGT-#N5iJW#@C-0opBf`<;3`aofYcVo7;np{NhYENU_lIfKsO2SDJI^Z~`KpO*&JHuD(RF~>PE3UAA2<Km3dxe}e
vQ;llk8C@px`P>E`oHvc?@pQJq;Tjx=<0*@u)1eaxEe&TP+ym6{~EK-0{cyen8hg=%hfj8p4&nlSNWLC`)RShK-ygc@ED;X+ztlIZB-u7J4D@@KsW>~X6djcxExiiB`D9v<h>2^Zy1Yt1^w=);b9j65AqGsL@^8~
NWt7S@Z#`j<QGetijIsCk84dk9Aw^iMSOIz5T&;L9U4=pj2mKAgwwl;oqu%9+q6sy1w6ZCW`w^uM#G(1JA^4YSEdJ{(m0!i`5s15@W|vCcW}@mcR*VA`+b?+FAR3&#tBFV|3wMtAlyJPS04df@{r6+uCqTt1;q2I
t&7dPjE)|trok*mE@g)^f%#oXztTujV36O}ANqy`!U-ii{r*2Jo@NS5F2+Yo(mRC3>oNRyyhjJ63}40m3Hn^65-RcG|9aRqGHYoDz>X7Hvr;BsD|c=3Rp*ZRXaN~&B!nx^MpuxcC<>*^C$16dY(O`~-n3W!5iVnY
X<&N|seBh6v*nIKu;hc^tjj!?^hQj<WJm)o%Ov`ne+J}*ppp(#TL(7Z{GgTbCKw1GFNm|>5c4<99XlLem@T<hKX@IU@-;?+P4sbH&4-TW8sfzm{%mlq4p}+CbpwQ<haJ%B`*)P(Ra#VmHIo{ux2q{!*b?kp;~r#I
TaP4SZ1vt*_R%S<qS?GI-#p37)}|k1x1kZ;gqRmH^V`#0Y@J1S9B#GJ<3U}7?hP@x$PY{T%FMMI$gU=hNC)!Ja7|$o%<aWG{;8xZ*K}z9F;;q#4>P-eN2850JcM-eYwK*pjJz#H63c;qJo94XvayuRbG=^f2bqTn
{Mvvx+XC<?HSF{`4n7hQZ8Ix$G6A6l7PcF^FI6dq8h2aM!$kWB3vaCgh@Dv1#aH8|59}`MqO}9U*3Sa;#G=3xKJ*1UJeU9>o5qP)-m;0Bo(P+p!SMrHnTPv$NCM5YQ|hPbA~>{C-$}AR>>2YmU)kWZ=~`GrODlqx
@%eWkLY+xEi4rV;eIM_Ev}$KUq!{>SFk9Db4e;l5>xv+?y?8KWN>}e+Fh%S|q0N2Qg!1;}2icoo5Q8SQOY)3yzhzB?a%S-uF|-_z)|Dl&-E*asVJ^z^eVb0d;F0z=V)cQDd(e5)F3y9YiH2VGtv_s>`;I4N1)$Ha
)lh%klM`JWb#zh2w{%Cpzu_WSac&irYuCvZU|tDq0CZ&$W8Tfz+paiSti={O=5ms3UoK?voWf0X{SmZNa-%JL5ni`6>SlIA$hsz&$s($+le6Us9vOXa1(Gu`lJinXq#yP~!G%QwL@H>F$Fx^b>>NGC`QEF!JYi}(
2+v4}BQZC4vV0P1BfaUe$2<sLoy^C9Q*cystF9tq0_%xsR)TE56dZA`0&Iv*fm-Nw?X1G_y6IfaJc<u3^&qSay+JhhfYws+^8ZdmQ)l;2Qc(|}Z{+%-1R^k2aQWfs-6r&Idf9~(3{F=ym=-){{B!Fr<rp~RVKh-}
|Gl3Q7~k|s7M20Iq4c_HwZ$<Ai@$~DAwPtk$mQi7eiBs7s|_^v)7yLWfc0?h(}r0moFI8Rxbt%nRrmKDlI)8fz>|HSj%?%lYtTh$^j6w{M#basdzW^ECIVV#)*18*372mLV_D?!mhT?@;L%PQsz@KvhfsC|X23iB
zekOf%F+>@>NaKz9B}E{y_()`(KUd|_+VnClu4}>XUvZdx_;kZe`ab$rZuynTX>a>O|#*<H^CGujDePUe0hm!$7~hxX}j(_;nba>i??4QX*W4)Ch1yVV+B;vp6*XT`nGJBN%0dPWM?A`+z>*&MmslCJ($uwZH5$E
_bFr-V1_0=wj6ILZ-1m6TSq|Z<Fk{Buf8O<CYVh2whJ-d#x%?FTU1(}!}{fBJA%W$QtOEjS`*7zkAV9q+Ti4CVFC{2o*61Q0iJQ<V}HX1wEEmC_Bp_9KS(SWXG`eMrt&`h7&JH!%-QyBDe1uibe6-Bt2h3UFxVF6
mW1Np|K8i*1}*0yOyHE*bPWgjvKrOpY1QSyxkD`z`qE{2X8F|heMrKtr^?3z879c|HcZF_<{XRlk#VQf;xkb|`_JPX7a3s(SgJv(K7ZYUFega1+gS!62THe~(romEmcHgJxlKTEUac7x*Q+GY<;DJQYt-*_Jzehw
(nI^w8kbrzr@*D;aL7|!50L;a^3q{cy(G6lA}M;kdmri~YxfK88O#>ODf+d9r+j5Je^SVr#OaGNCz(cgS3QX!U+wbtO=6N0!;)5_JPaJ_YCur$t7HB2=f|+Gua1*{ZJr?<^<QOY5vY+g6Jlb34gX1jz;fh39cN}~
vN)US3xLoD!HJK?to_6la7S$F6W`HQB(ePyW<Tn_VuI`KxiPA-rB`EisGY*Sje3Jd{gBgm#&*gc4qAgIJ%F95_q+U((G)ihg97h46jj?#?Cl8G--|p>4;3;hiQqYlV>5mMvP5p&hGZXX!K6e(Ol=RMQ@h3R-@Q}O
L?sE>>$xwr3UBctvgvUyNRWeUOx>#KrjcI(jZX-L{6#@^o6-4sFmr#^0%l%%RKDLzyy8SAV=!cz7fEmx2}QNR=14?6onop0E8}P0nxU}=SSD=fbLp5MgP9tOw`&%`wKl%k1gqC|Hh|}fCqyHKbG__dI$s+;VB_yS
7<^O_c~=aVP)t8Mpo%mE$OQl(KJC1>e4dANId;p&B)RjzrcMJ^H>5VuVN$85@u-ko#&_1mIPI?n)=F}gNgqm*=&cH4>opkD>JY`KTbzwa-UnA#5KgtHS7nc*5HtRB2`Y2XExVl>i;c@n>rX@Tw{iM$gJuy}>uht(
GQAe!9sF|hFnAXzr$qw{w5VQ4^Ivd9Fma>VR?$s+s|{k6tl7tQs*6OJ1e8|jIlIsBHh$vuJ@S=@TRUuR*BP4#dRMpjuFFso!k)}P5&Z1AM1k5CPnJRWC8`}g*q=_!l!%pPmIs1VG#@b~(bB{Lm@?kZ@1&Hi276ex
Qx$QOlhsC3u_D}wrTHrqE2jqvij@>lcS@7}k=fjPn>}Z5vu&<AKZkZAq;Uk7ukfwYeEn&{q)s0=?4ItBwb-5^dTL$qN#d_sg@9iK{33(CSf&`nmq4(aGB2?85!Qck%(k4QrEE`blmltxpx(}f@M2d81#HN3$o6fj
d>=%Qc0REx3D~NV>NjT@%G_py-S^_}cmubW8>ctTsCiph?0YRnvwmrye>5{0_7CNp8t(|wmgFr4RtDPe#|rilbWF1=(o&&{1%q$Wp@nQ^3BEiwWW4O$ur{B0${>qj6~f#Mv(_;`^@`k25=g-sww@c53t*k-H-h+H
j72AE2wSmb^PuVWX=j~L>+gF#s}kRelZhACy9!Rk-^OcOM~5E<AIwd@av!Bo(!#KYAfGwMV@6@6dWCtoLA3}_l+HnQz#{T~iY1s)`35-%Z&tnZ%n!-hCSkX_Yo{JYBCHn&M7V2B*oJp-vZBm$kioj_8_vrXsG%G`
`2$4N;ZTABp&goPCN!eg7VE>o%pl4L+KZ;>(!(X{{sX%6j@$6!7`Y#M&PJN;Kz6zQRO5>u_4d4ojY3-eTmq;OQ;ktcBvwB*VK$m%rcAM4VpbuywBDL6^Jy2DC8=8<kpwPAYZe*q37zWs&Y-8sW-rR)3HfYdEJyjo
Ix^u-49`nedP0DbSkMx~OPp(9)Ptzuf-_7;;^Z8&G&t@unm&!Rk^a(W50JdBqnI05>}A>1r!7SBnZe{l+nW>S$Io<^t(<M$Xtz?-)YWHXs&HlVlA`zZgHjYH&O51V0O*v46cZ^1P)^V9Rdd#mCb-m950<aeLX~3H
BUdDi-Ow?Sw&9f}1}V2UGd^UzZDO7khCp^iqH$2-!%}Z)A>i_f%+Jjoa<)Z72ZO?Bv6CU~Jf_OfTe*#5{&yL=l$+a?L(p%>-}xkPixW;K$jQU5MT_U<L9jW~q%#3p=qIEbEs1!qP`~G5-T$eo*5<+KBJG+gMZk<l
{|P)Jgf;%l<Ef>sB?RAHve<&BS_Cffn{?Iz72ZTU4bi@My~u}%YxFN{u22;_MmrM<#w7O})&mViDPS&a9c}0WQ}$fobd*HE;;ikwWW?3POXAP9AJ4O3F}^*Ru{+|*<zeIw@)4Zd8d+$$=&XIe-*KViu0Qez!ypkf
-AD}|+9@%;cmdbIaDX6#M_7wih^mE_Vgauw6Kq(@X!rH7B)M-0k}Z#k0$0;MyoD>u9E>D2p0p%`mH!190TplaEzXcYgy1X(&r#DD=^aP+M3$PFyirf~wrnkjHw1AfGG-<L5-mU8V~3xZvKu^$c!}Bfm;FdgTINVE
@~WgB9)`#^eb^?z%|CTcUQj$;PkT_S<Av@`Q_Z%qjQFdI%>*sC-+S}bOdRo-YU-uZ+|o7%1$8a_-!3fOax8-U*-L|V1?CSJw;>Ypyb)a%-EX@O+t#~1JF0d3{&LV+q9HT!%w}ByWaXjH%L>V4k4ku@gnSKOW2!WL
*EpsLh>C7aV%1R;@Rd4phX>L1q59Z6??bzEm#hyoQ+B6LxZz`hpIf8l6wB7surW42u;&i_klqUzm*cO!APIboAMu58bwfTA)W<YoH&NC^UCk)bD$Ch+K^3h1SJ)SF*+u8mt20Z_(72UbmD0IGp~)12xcGW);;Cf!
Jv;_fe;TnEZL<`_U|`E+uv0#5j-l_%s;v^+Si$yXK}^~u=y>d`pCnM(mrl%IBzPMQNO|jfH9wFCRUmvLoNH)#ZL7C~Qc277i~V-#Ew(|)(CN=cjv&aj)F+CKw$GFStYkm#vms-=+YgEVIGTm2Jhw$6W(Uj`bVMNL
OpwX2JtHoxjP`v@G&u6`&<aIsS;Erx792zBHZb;XeB+CsZzHD;zBH)v3Gr`&H3mN3OTERZjg99>71KMPOY?f5ey%1t_l0$X>kWd5*8fX*!jzpJOnYy`K;jqKgu#$dBy2!lFZP<x)Ge1<IQdDnpB^<wRWVd(ILXuu
<+>A1-(`kl-?Zg{pZ4flD_Av^RfgCgj!c4~1)X+A9ar)Y)Nn0Rj!H_VE^JiuS@QyZHk(;XEv5_G@2qiGfmSWZgW(BrN*G&9gbFDL?*ad8W7Dd0Xvd+HPqnRcH&dy;|MbI+McasO!gjn+D}9t=npFd&8ERR^`;mC~
l9Epwhbi+nYy#9%ZX+td>{uD4DWypv24o8aOY#M{a$MVMC)6o5GYU$M|Ct?3;F-8F6TNh9PBNb-w35rw_>}H-Z`X^I4J-0?kqCjL=L=}USF_4oAE22d<Eal(&VZ>dc>?*Ec3l@rMd`Q1tZz}=*k!S%L`^`@&50qj
hEtR?Tq3&!@G0A#QKH^wSv4636vQTcpLQTIr<txQlAtRU{Cjgor-XjfQCro8zGs6U;f4}_=H}9QmUi5v{paN^binNfY~07R06eqTU3ky-4{k-R8M{J8Qs4%*j`-=_L<S9jI+GK5fhX{1iam3%GRII-wwYzeI3zm(
RTOaNql^p$AL7equI9K|b8J-z=zPVgWjNa{<biw%A`^~p7oG$OBS1(UmWv|sL%mhuXUTidm<PZ)bMQr;lamo9+Xr<^eHuq_O$?GR__ocM|K6{K-W3$BA7#L8ScBgLzCns`H3{gaAen*s`o1B_@IrLPS^1Jipl~p<
m@w#bu1v2tz1zc09CdNr(cnhf3DGAIrz9=$?0geS<c0YUg&)m*o=op*w5XVgD1Zvb)s8ho9s9Rgy7&Sk3Q%-Es9}1YjEiE>q1|~{jnE!PgKTm*gjLYUS*@Nfqg?rt;*le#$4%ylgk*P|jNf94$G_*CZ1x6{vt3Dz
gp`vEP}ZnGfbQ+JJgUX@>WCS!0Nn(OJ4L@R<#F{Ht>=A`Z-`H%U^92Wvo@gTKj+Rg6wjB>__G(=T9xzdXYPeVj3PZ~;;9OgG9I>qwsJ0Zd0j7nB$0Nr(G*q}|FMKUCWhXzDTiI|b&KA0pe#YNra*cKdme|M7JMWV
WdmWyRj2L#v{g*GQ9u_${KPMN&$X?Ljf~gHu336r6KAF;^q%?J_?Jiy2JKs>&Wl#W*s#J*nf<C>@~LgpD^R}Ytc5BwE5@ApSG|lMiMo;^NFaoq`<TV<*5k7IIt_-80&1>tj1^zM$yMQx4b$^(+h1+_j0XGQXoz_l
XUEfnu2Fh^e>9nfo<=#b97$E8xz@AHdh#jXXkTAn#{U*+?Hux2h=ZK@rDt-Me1W=5x_ZMEu^twbX?3|2n}Q6)FOu@}^9Xzq#%a;cxdpmRAqq@9iSw%+(dLQ-ri1MPzlW}cRridfSWq_-DZ_|-eL1q%IOz6e3(t|6
P?^Ol^49{fReQaLQkKP66&ViBy2xGHw^FPH1z+W~a;2E;Z%X>f<%EBYMOL{^Y>HnAz_d&gh!%_sVRe9!v2mQ?mmyJsu<Mo&VO?s~fp%1=<sDxPuXF-a=mQqB&SvlDV}QvBjn6sTA?mUuK{i@Ep*&CJ&aZMZmhoJx
(-}%X=<7{mR$j=Gk8t|N;rYuw`pyK#w`2KA1n#TQG+c;}!+*Q9%U?Do$~@1Pa1A)Vpv>(a)oCycJwC|JIzRynV5a_JyDG}#iB-aJC7a-SE;i<<^tZLlOPxWYE#Q_)YXPfP+Eee12Nb8Dt+aCfi*<S{jJr>P`t{=n
d%h6S?CrGB9-b^YFcjnq0GXnrehl9yK3Sap1OnL+$VZx9#Ajd7U|>-eEA9TkfEuGGBZmc{oCPCBR$Ez{^|#t_7-zccM;SIIF=;TVlZB~->qn|Tu+(_>4wsGy_4kb}uB>NEd1JGIXtIV^b;?*b@!tQeMX%M;3AkB^
PzfqpG2RC(x*&KHs1Ed%1KSL*>QkBavO1-E?@|9)xR;Xh`Bz_qfK`bXKb?NiuS>_tN&Oi+l5Z!nj#ZDVpv`XId-i3%pIYm5blNp%se)Ai5Xv_T!+5R`5REn}{<P_B&CIyKor0Ki_N{oI$5#N^!M8dD_!AWjl=tJ7
;mS{cf%ERZuD&^LaH__etBCx>h|E|ns`GF|4qhMr=&W{i)~(V?vxZG14P~|KSUSvRy>n7dz-DAORcxlLhf7n!@=VH{ftrKFbLd<cH{h5;H_)h<E_>)pe{_^Oug8%U4fq1XSTE@UsobV}MrMNG&=j97r)q&>x8BX%
h&^ff_X=;U^h?;5w8<X?ngAaA)#gTPa~y9G_k(B`0qoOL%AZ2JMQO2L4019&bGIksQ(sn64E%dRb8~f|s9~7|xGQYDZz_Pd9K>d$q}BvDH!tst-|5$|880%8ajN4Zhrd=})zpnDUcGIUMsXCaP>>m@t(Anfsk78-
_fhc}_R5J(x(_Y(F<fzRWj^z!nhf-PRniawr^wM5bK4p#1WuR$OwACsZONHGf2ROxW|#XxkhRgPgZRAuPo{*u@DV%<xp*RgsCrm14*ILP`?kw9=c&NLf@MV8RX`gnbJFsbBJJ2fQ}0@HtWZ)bNb>&3^}f{M5$k|$
gP?_kz?d^|U1}!8LyU@=QAe~T1E|WV?Z&HO2<Rokm8V8fKNGp(_Z3nsaz7=1Po@B&!tzx;0*Ud|>|3*sO{ya>wKA~dIp~}~<B;JfEn3;<tp$dbQX}4w4izC@8*G6ZjG(lKzC&@SmJ|A%Y4c^+l#cJgTzl$jbvTQ%
>CPF|9GVqn2aRQLYa)T7z{CcCLj)2&n^@wIY;mbt`YMq{ZOyzZ+WvRoODTmVXOoZ+ME7UgH5bau2ixNdnGO$|mFBai(VMc0?~1<fId!HuBP1VyAQLjMee{HO%VXvq#=UmVc&FzHgV^R=2053Hj>eAR*$Xi25>|z(
-TPi4a$yK)bUz5#N6PXj_>#Zq0kRol@}V*&IYo2a7@Zh@Y7>?dKS>z&jdURT4`TPai-XCp4Y{fxYnJ_l;iSIN|1wBj-OY1b!V_P+eJ4xPwin~I+8MYUZ<0oDin_nwR9my-^r);rR2KJZ{Y6@?H=tQa()S<g0#BN8
hN8zK=`2(gmg1?v={~u|SRwvVm98d}{EYJ&vrO+Hmu5R#O2#gHNUXSO9Kry<9w0Z*zqw!tpbWaW1(au(_Xw-cLe?%mFf*tXcUC2&!Isf;+#$T4&Z}++oDR+afUc0~l#?^x{?Gr5BZI2L%KWpoq(K)#g&`2&dgq83
mcr*=3)vynM#U$$6_HR@qFXaW!_gnolX^!j>_m5qU^|W@Ne9?%1x;^yI<x=PA>;SyJB8`iXF#7^mEya!wDH5G3-?M!vufjoU0ko$#BVRd1QOYty@YdKL<lXxuN}&2Mh+fy8+cc|bIeU0pr7E6AI|d>_o1sPc9o!N
pp+r<g(i}<OdB#H=y@$%H}75`T7W5Iz895_E6X}E5|`Xg(*y!y(Nyp1(DS-&H@3osESbETiW1pH=78yMXw#k%qeE(l`Mx$7P@F_6^?s<0vhrK6&$^0I!apV0b4K&S4lQ%5w|S+OLWsUBt7i<tSAd9!CM>rTNvm;|
{x$$ogDhc&>p?j~TiTyI_3OJp4kz`{zENI;p0n>+(Y^cFvLknl9tT&QemQNf!mY~_acK|ig`&geDy**{w%S|3;`Iw+B(w%`Y%b3^iW=uapIrjJ&=cOuA`_sOPHJoIgc_?Bw@8Nc%m6T_jl~;1Rr=L2%vA1Tkw;0H
O5FT=mU>a0X;9)Mp8fk7cTe8(hY#7T3|siy5P|KhHIRHnXqn=r!=O|{?yV*%Nz11g;le&vWg47G#iM-EBDUqo$~8fd$B8XzLJudNKk&CHA0H}e2M!zZ&^FNrpY!`cSH32n-$5?q_sU}_6rc!)!<G9~w5R~V{^S@U
`gm@!A5XDccJpu<JsTv+tlnt8nOqEL|2wEH-g1#0)U=yT>|#t-_PB>^Jqo#fYewlRW)tE!(L`>ay);o7subfUJQv<U)$1zn>eQhZ<lMCM%kYv8@I1bVTw^_6f5s0X`Z$8EMnxzDCwef!&V6f>WPb(P+Tb?7_aFDA
hW4|m1{|?NMy0XLx594k8PkHFTr2i<Pw0PIuyIAoTqr|CJXP7pk08?}W{FJGVGVP&qxu`fa$iSF0w;rLuZ(?s`<Fqpp+Klm;y!650ln-`*eEr;t{+^x%HA|j@v|BsP<g+FTkWrnUZe0uVwl%#(oz7s1~!D4g!eGE
YmL+6ynWBK`%9+3+uRAdn~3%#_b$fU$ruLjPvK1x+*_enQ!qar;`3~9+9&ocu(iCoG2agitI6{^0UK8pk5-s5%jAVDg2!8rN?PDgJc-$&(Q%LqQ-k%vnotIjQe1&JDD|SY67wUkFEO*M=MM(fV7k&A4G;HbO|J#r
BudU};Qn-WOY2XAndlJe;3{t!(|rvt2CsQR#8uWT!jDN7lO7930M+`G;5Cs4bB^UfkCJrLx-p{}-fpfd`B22Xi{|#!duRigd2LSyjy<@2kfV@-W^rT+xVT|~Z(JUb^_QwlYkXqhaw`w1d-#GSJHWUFlbe8UcyXxE
Om6k2)5uX(05AE;woBdB`gb39Lmzwk0n}h}gkbZzoJ3!3pq(9RV(c8d-81ppKT!QUb;<KIc8-@c!sSbH_wJ*{(<w|V;u{91$0ev|U_UckoSXh(yqOGkp|ROj;j~i=e}S=POyz%SwrPFLt7OO2SD)@0$@aTpSnuf(
8cTW9jhk*uOj_Q?3(>z1&7tuC!(^&j6z<Q>RI*n3g;6l7mD69z$Lv_NC0Z3Ldt$qK|4=}vNCfU3C0uWwt?5>0|A(=^LD<ijny_#B)V=Foq|M6d7EU7~wMv4DGYp=|`Zq-OoX~w!JuFNM)!qL}VMZ0rZ$iof+^(E`
3g6NE&2iWYWU=4oqao?}BN)eli0p{1PsWHZ8!l<(7%e6i&?Ys5(_!$Q!+MkywT%Ek_OPyvP6&F)b&8(G73!tlzs19t+d~DkDm3PGts!|ZdAnD`7|lgp5)k;Lmk0qclAMH_0IZO%z~>|{!p>AqoBq<-{?Z?Uj0CzL
%8Fgv)b%2;UVLPls~XnZv^AtB<Ss3!r4UeO>edZC_{_1CjgInQ$Ry552E+Q<D~zK@hv7;bU1`WxuSq$rba-eNj|<QY3bgn<q=(bu2hMj_7M{9dExn%T!(!wD#&M{C*^7{&LM-h?y0$iDO7`qpq5gS!ksToOw22el
a`>Er0x)Bp1dR32=_+FPrx6d5aYghN4lot-W5AOx^=c*rt^p_A2uhNcvR$?B^CkY|W_i_6y~zP1ub$83tgmPtC0f#K=)m#d0wfdawOlkl=x!!G3OqLZ9m8cEctz4fZPBBQXjTOE=BGGa@-I~%Loqq)!!{v+DA;MJ
hq&inocatDZBznFQ=mIkOQ!Tg5MkgMtp|QBy+C?PNHHEi-z;dMM@EGHFWCl<$B!J&7xMkRbZS8JU@hJGk?JPB?+7IVHoq26ak*`f_$xplKm9Pn34(8Sf?x1TS}l%*b`4??P(cs)vj_@}hi(!2PnYHm{1#~w9(J3<
%UELX=SJdeATsU89*S2%xL%L$t`3*oLSzcPNnuz^f76YLrMI3ALO{CeZhyE&pjtSEFLA!8jgAs<)f&ikgJ~uQ-NbgMVJ79~E}Nh=xzrsm)SUe9-|UjLY>ztn;If_uu0JTrb87+~g+bVVD;mTq`t5dLN8mDxBqYxS
KU!6;fDJu<W!<=P%HdEte-7*}hRozfMmunWoTaXA_5yJCAm`<#E+N=_OI&r`W%WPj%&1$aX3lA@mTIpyf_8}evMALR{L*Be%IJl`25Hj!?z52ul^f;GmDn_~ILW}d^w)VXx)}B@6T5NdR<%o7-LV-7T%-mh$-<Z9
T7#Ov#H~(}qEvjvM>RWnXjMtIT~hY~vK0?Qwg~ZK@k+I}6~wF@<K^@52??ub>huZSrZ*2Z`z+6=gv%k&-6W(2rgi@c@4A}7qzG&wcOX+kU*`So9b9IP)7mP?_dIY`D}#1UBEffZR~J8q;#W$l@9A-S^ddAS#4ivD
Q0XwxWSO{c4thS*^#oRaqxv7nw@hE>Hi&u|D{U*(Kr@fju+h=)<gnL4(xNYX5I=)bK7Krl98ds;InbbqJfbF`lHM(=&e8)pjurMz?i#&KX_0`ertqSI)-Q;t@=H;K+veX+qNV3Pv~ws<+iWw1QB?}IJZ8uM`rnsg
yoH5>9IuOyk=P${5-%NOZZ!kSA{i>hBpw&`vnozX?FttfYw@>}P3sM?N(j&Q7TT#Jau%^^S~W_6<%%>8I9>dwUVs4}rES2{81J->l4+5zaQ8Yy<9ujcChBm2?tSqSN0mL99MhXl!lJSi-fA|$1t~EX+HX9#$@=|}
@RcH_+yf-=9_L(om!xIY@(*j<@PNPiNGd|C8G59*3blf5=2XoV#4c?{=0D}2;_WqurGA`Qt9nN7hCGWHVtEMI5EL1WlXSjFz^+n_>AD^K@7X`%CW6e*`W%_iNkFj}{{Cj{l<q{1O&yZU)G0grlHEdjvWkANQi*Bp
)|6sFCZx(qaEN!T{doMgYKoFzw$(~+F@H))c5BD_P^LTCb>K?2?6Xj6X>nr|kbZC+WJQ_6Ulj~SXdPm*7wd&(f6OZw<+aqe?6i%y$12s3^K?OrsuCwFO$uHubBb|nlBF6QPG*QsqU=)vi$lm`Ets+3#wo*w6`*qK
YYi99jai>+3|94YD<N&(DTIcJTIZ@GjWw=#P@Q}|ZP&BTJ=2`o?u}(zUU9GDt?%-m73rYj)=q@cd4_30Qm4zteJFq+lMA6)bROTPKd;(}x)6B`uAWbg{OV9J_Jkm_V7G{9CfrB?Xi_0!(>U?Le}6k9O+0C6b!`9`
*K+oyfghT?297YP-F=Fq8AMt4wbl&~D&d*+p4Kr_YI<}>Kn4#ITuCgZFg$PW5*MXvt9MTX!}nK#Bk1ISS3Ni!_ky%Mkl0JJCW^8L>ypP!QzY{&CbY(~Og~G9Rc^P&?2JiG))Ox1;(d$#c=TfvCA<kUMNXB>0MxeT
2e0FWsye`-&ygoQTwr!q=wRak>}9=(If&l?DwpXRcd2_v(1`+jlpZ(shXI%k8-t?FxhwC2QHqGxyi$3Te_`AN91D5dWt26b@Mm-ipdUYR(Fm;`p18cJNh?QkD?8?4>$;{L&}Qw<srlY4N>mS1LN?%^JhGItrzugi
teHW$CAc0#W_COa??|znrSwriZlvelgmBoS28BK8o5x24Xw-m&?GWM*Q|RyrsK{HTX+_?%c#V{rEzYw1O=fwWS(USGz2^C6o3$X8$Zm_%p|pV34yh}7C8=}RKCAY0K@@>Pop`^X?vl)i5K&z)44#TR4k|VI^&{QT
plb213#^7n`>Pd<RJhm4)f>L1I8HCq%MJ`8;>69_IuNq@3ynEei?6P=Zq<#x2>s>!p_Rn_knVuUVRyc5%+!<<KugPg&H-$g57+sN-<-C?5-VbcmMapwFg&u9GXa@VyOy5)-{~p)lyf=k^Q8xR9@y|m`$_@*<2xE=
rxi2ZP0UDb3z=P`3H;m+SSFBVBOC#Bp~P41x8obAk@DdD*)BBXozH<fVu&%s<otq4iFhu|#Zz@jwT#!mei}j*SHVVTe?GzJLQpU`Cf22-oz1=EhH-aT2rQU+6G7l$%8#_8@%_PLEpq0`s6~`30x#7z%#zrT_<Ri0
Q_?0C?i=*(A7zUl*lAZS!^F$xNa=h9Llk?_<nV1_S%DQ|3iI#9!jyWw5|T=&FL`Pk`d7D}@g(BzCj4gOJSA*?BVBYx3=6uD8@<y*gnm30Wca<$$i@|UxAh1^C<)}<$0$}kQPlod($4pR@5d)ddeYg$DGj41f*L(P
t-i$MXYF)1mCj33#{9C%VhL8G(;DL7-PQhJGa(r=@PO1UGJ3`fzYm$BT&D`TIgV@6G@M0Mw?0!~z@T0XG)*-X1_4*3{Z>!S@VlGFxyRys=>MpSk<J;ldUdUy)p1A5_i}!NefjPAicI}hBmfo@Kmuq=(%U4@OBW7=
D@Y8FR^BBkz_`-83hMslWZ(?{ZP4)2f<Tromt;>8sR(b6^eIsu)Ga+bqLu0#r(@Foda&5*a>y>C=<aS)MUK*&b+ujTHpD5LE!k0)>T^|Ic!`u2xn53=kkXi-Fv0m+OX|m#16G8^)_VKc>hUo=*~YDf-DJ#czy|<a
m2VCWhT1r`tx$_$$G%@`DZoBC4&U-%=PV_U(L+pG(EGakcDJ%-C%wFu0AkVKAQz|~o(Y%Ok0LJa`Msq-X<b4wC{IoA&izY5%Eys*UHQoU$p7Hxj%w~?c?SYrUA4<TrSMWE6s&ScDimfXHh_KLT$qg<U1@YrVqE@F
Cb4yIyGIMx+C$o;ZB9>MW$>(JFj7z&axd|_pXsxmUYj3D6#Pe-6yVSDEL+aw8w{BC(&T3Dgl^z{%=96G{<3XkqXt&pA}>H<{{Mw+1-;=-(f?zF`(>dJO2W7~05}(PTDBebm<Zt6<7ji{di%$t0YwH5#Yc#1ACN6A
3Ue|5Vj)JG!pfkWo*zh))c4EA!;u4UWM>_x>2eMZiQingk}g(?0%jx}I8K=Rh1w6~DvRh7Pj3IXgu@t-Y8mj@1A=1f<i$!)l@^KBKe-O3-PCnfOgKD$j_WywmyCTQAftM+X#xQzVBge~!y~(~_E4_9eH(ZD_ATrs
C-;!y#*!7bB&c;x##VDIA>y8*$8WKYp0BH$w%Ho@qF$ps?dinzY093t@L$v9F$28n)K2i;mOCf11r<%ve|g87ian3(kE**Dtt-4M0#322jS{%7Gm-t$;qca<a*@ARoOqC|>T#w@ouEaz<3%R}Ip!@+`QIgDL~1gi
XWxF7I?Lp9)b0{E2h6!n@+6gp9ll;&Dv`r|zJrq4uvusiWaeu*kI!UrhHyx;1XGPsd5>DydY`1cBU(wZ8z(i5`)<3)@YI>ckmo`eE(V{+@wW*tR{xOL4E$*MdKEYG61sIjB&Z!a=u=2t2&!V^^i`3`Td2P;EA-n$
0a*n;u%^x>iN?9_5zzPjKC?&CF5^qP-9r5R?_kTn&{CsU8D%boMplTD#n>8w!2NfY&o7Lg9yhWsR$~<Rl`N{QMxmsX45iUOk<ofEqVlIZV?S4dRFN`>kPYkIm>ThiT{?CC6T9cAW<>y5-Zzw$Oz$zFQt@m>h*gzV
bC>PST7oY7en!UhVY(WAyIcb0NB_@>x=g?I7r=RPt6ZXtI}K>)in7QmWps4Pk|B&DYS1QRYM)~n`*aNzX18d{Tm@l1lgVm2k*ciRuSa1!m*|a#0}pT)_Qno6C_Ct6cJS0xLSA|-Cc6?y1-RD2AG<^xE|N>WJW-%3
lWt%z>{7sw-N^*<NS=!gLTA$uTBN?={4^*h8Au<_C7$j-Tm^MHmcr>6a!Ug0ql{>V4aGigR4&QkS8a4gsTT0~c?ZZ4-}{sHAj?yCS&t)ppsnCF#Cr1yJ{nN~o!2G9rk54m=#1+L)ZKhXjEk!PRr}m=^oNlA7Cihu
jkq<WF;#AZCVi+jc%op9Z=KoS6ck)B!%wF5NH2Bs^geRS-#DE?5e#rbxH8)Dcf?^|kT;+jz_+ulU6!8+F{h<C|H)w^YQ<(uYarzAws)kQ0`968K-(la6#?|y>h4uaNh!Q{!7mEDJEUD?SLI(^BX+mPfD;Wsk0IU5
xiM>sPe<axvocN%^Wv@g&`RC&DAq-@zhxWd<Z4^*pWf>S7VhRo8&AUI2(iKw7*+%M@lh-S@1oFUnu1=J^?lX71I?%6bVRGDtZCmF&4TWy><}C}JfAVAK6iF3)}9EI9s4(6dCgc9<*Uz+O$W)tJJB|YE1k;*fs|)&
%TMb}aW*|@Q}4V7gB*^G=Oq#>_K|c#Sy@5%^tHMYhW>JdHy?TFdcK+{^mGc?FMr}u!OTU-+qb(P?r6MsX0DwF6?hbO))2v?04EYtB~u{fIv50j)U3hA-*VQw87FvqWFbu9Q)K{1Fb~1NT~P`I+mi5vwzA1n3#jq{
hRD=rq4pyxK4grQrHeeKyhys`-AqfAGACDz743dW3OzG_y%70FET`AArG%4aUf20uM=!_nZBB1nC^nmp5SOL{SmYK5EM6;#ehB~ww(MvcoeMA`3d~N0lkdiz379ap!*K4ucX{COZ>;-3n;?Xz<jr(`k&3tcMH5}+
r#^JnoAy#yO4^leKVEWs4p)}>7oKWgbF9B~qr-AbK89WukLE@vCb!qxPJAFc$e5~7^0@#1_VBF=5KhwCRMSqAxW^k<72)k_-7lKQB)94%C4efBZKE6W%JwV3!(1FVubN^0THI#-G3F8_npTfjzpE+~GVu9QoWNjP
(JDCBl#C@1(oSONA}VgwV2<SonqcY0@FfIgk6nx=OvyBk(LtenI1<vZwh`T;zMW}3M2esz$Olfhk3Y!>$f@E?o;o{5Bv!+`keG~W-CkQKg${zCe<i9yNL<KbA~Fv+q*Qk-MlK)!0%ZMI&!WYFFsLTDNd;#Db)9C*
qS+U;-c?F|XVbE>IOg~pHtdsYt^r>bH>S7gvuH?PD2CURSW`Rpp&oR7&Dc%hv*_u5l1ypQNumZ)ifD}ivB*u<<XAyg(JIFi%fhZmi%9R@MWx0?dFQHok?NTskPSufx&u0R6{7WNtJ{~k4Plh{=-IYN#AB5vALxOF
ds^n$i<{lys&;!)PQrew(UpPINb<x<g%Yw~UVlUa!=R|{B(TtbK-TWALs7$=LozD#C0>vydQnIwq6=V>@5YpojFw)2em8~+X`|J-&os0Bk!2!9sqhXI)hjkXhblQ3jud_0AtcF?e~d`QO744(w7D0>xdF?4+fs6w
k{0pnKr7@0hJ!Kt=2X{QjachK2piR`sF6+%yGu;<KC5HrXfth73d0mN)YfM$Q}ru}3cDmBTd-EWYa!lsEcduSTBW8B5yd<j`4+zN5NY9G-S4qJeX;>&!t53?NTq;k4CTN`q%0LC<BsByIV1R>?Jz=X;-&Hrd<N5C
2yQ59lMA{(<X{;qrEAGK_L0ZivX~H}*aW>8_&=eFP|l9BJuJm?=U(cfEXkPgz@|9HMGL1N=J1Te6W-DkVFIBP9gKB&850AkK~hsxR%R-2H!B-PPD1)@jJj6BRgx$(>c0tLvDG0>e$>~Lbn+YeUYxzeX9c2lbLsW?
SqHmS^A+YOw#QuFJg=O%>Q)N4<E<IyYRN^p1d52Ekmp&-ViRS3!kpXO{KlWv9}&{1tfZMwhwd*dLL12y{)G~}b&G1G?G=I;DEByNwO*|b)mMyG6B6_&Ses>Li1fIdPaadP4G^zU-*qyZQ{NXC%W&WZ1F|<ErTB0O
HpD69*nF4n+owErqfOXi_9=JWwU6xl;<%>$rwu5D+%SL}fDWd4<x@t;=D%FhU69lZc-h+Hiyx+MC{S@dgjwTMkgtU#wxZRq!$)4tn&|+#3?wUClNytt>T%*9k~xW=@{NT%#-Y$4{B6DyfVwf)sP;Nik5!T{BU^1e
tf~a~(nUqwsU%hmUbIjQJi@|$K7v|kW6bDsVPc{N&$_omYF))^x*HCZMJKy;vw8#BzmyBdq?V`MR+FzAX)~}-oh`>M`d7_0cSS8b(T(p9!{%iE@B}yW%7g%5Qz&6G?wA6A=;BsDZjiz?s52pn!-V{`BO1#b8^X<R
!Ul$aZb2zzdFo1l`eqc7Esr}_eI8;<LneV<of1gplkgMU!0<Qdz_`57C6(oS01AeD2b9U3W6S?#!{`MULo~C~vI?wuv(h$+S7he60>>5F8t<I5BDtRwv;ox!Q;3BN`q0gMinFMy_m~oPH##nfkAtcrUIXF(EzV^M
$h{wYB{GAL(YAFPOyVVa@L$QEAqvM%y-X`cXviHB!z{Eih=D~vjaVT}?*eZt>xvlW#cO-LfcbzO53F=#tx$9t_w7~yergGOI^yqMS5bE1qC<urBzry&h3h7KRpov1f)*<5*1tIgE*_xqC7MEiy4T@`kQ)G>Y?In4
_L6%BoCSrnee_&#zpVZv6KLlE21$^h3z;wZv*>OVp%!Jnd)3~W82`ot5mF1Cuj@5Ja*;9MK2m#a)9DLaixH2Jx?Ng<kSybPj5wXU8{II-Rj%Ol$OrVf+7dvX#_-`!8F!^@X!)Xmz)KE7B&`Z}s%e>Q>z8I1ciazD
L3GEKiLci24+};-<XWk>Au#sl64#~yta|`7f%Nh|<!{M#Q0o_XVkX@$9on8F^aF>@H2pNfiJa{;MSU}4wO6dznR91O`NZl%-G7x1xy3tRm*6)KW;Na@kdqy7RDoLf_i(p1+$hiW>1o4=f#Jhw2M2^Pt~!<6-fu+8
O4X=DL0oA>kucE=TG!H$oh9<^Oj$I<r$jo7TfDfkZb%;aRGTc*I!Dka|DB-Y?KXoax3<|*SaDD$a*|bm$ehWOZxA?o9eb5(SU@g*J?CxfRKrqRbZ8gmdz`WxW1>nrx4q0BSw*%Z?@$3^Affac|K~2W`Oi`74?CI!
VOqL_5fN58ThOtjgku=Y-)D%$nF`uY>dpVD=F*{I)n(_ez+CmOt8GUXTfs$ylc3W@#S|+p9Ggv8KNZ}_#zcz!ODN5W;N)NEA7l~B@6$@H8$R$JZ{e_a0z&y1Ob2ULQQZb5g?8S&bv5n0-xYY!fS)id9H_J{29g4?
zl&NKX|AClDfHaW&7+aT^Ic54IJ993>swL;w802$GgT%EP4<~Hvf2xzUvnc0=oZ9Vk43#+J8P10p!-fKr3?fXDtpW`V-k&PXGpHG&+D3)uV7H5tr>N&^y3>WI{W65MnD*c?6&JxucNC6dj>Cps4q4XrY_ACOr`m-
#^99stzv@}a4LViH0LS|HCBi8?p>P9^N;#G+V49&c>(yexhW@?mDJ_ZImuC3tco%)(8~_#p<J*+hpaN)PF6_(e8v<2P#Wrcn<iMTw9U<b@>lY&WrElVpZ}Y+8wp$0(f~i0A@bxFKUGBU)b5>Y6N(V<JLG_ptrB3s
Yw|n_Ug-hQP@2YZ!v%z_%c9#T7Zr)5?c7-69TJT2u2lhFr;?G(OjfN4GEV%pyc`eW&*=mLG*+%l6!_0|r3L+GWKnvMA}nFEf2TyHi)Q!izwqVLe?N1$iE;xh*z5PnaCjor0Y8Y90~WEC(cMlO&y)mVpZHmspvW6(
a20tT`6`d1mpw||Qrhe({o@KHw?IiB5+q^k{+XExu%d*?^X^E0KU(FYDTD6L8BG3YP!;AYtIs_tj|MoE2g8ZSKD29-_4A?KeCGz8+m;K;u)x$31bjQA;a-GJ%$Wz>B`&wH_zN}a&kyZw_Dx&@C2r#w#QEgJY(p!f
0d9Qo$=pOygD>9!-@06dAgqj><6BtZKL8!g@U2Bn$BJ$cw5QopMc7wLhobaa%c>QOp1vjB`7bTXIr<3qomU`+8$ddEt`t<)`jn8_k7g^<ldI3CWsgR(C&x^0SHB4^faphtFJhW|Wm%&#6|U<SAsRC4M8dh{5}G4s
n|&ng1$H6Mm`1~sndYLQ`W_x#iM``E2VM6A9|s@5TfBJsDhRhS|ALK!ESJdOftgx;eKA9BlhmrY3Bj;hD>%%AmF0Dn6VW!$XVk2er{D9$%BLFd%?0`od?|Yu=}#vCNQ(`J^J1jZ?iF*cxJ7pmX>^~8pk5L*OT|8a
&r+Q@KuWWGp*D*(bG^;D1hA#dSgY<jZ_g9C27%>Kiu9`YmOrVbnx(K-O)C9IUIx-o&-33NBddEADeANcT|{bTuXM#cbqEC83f^mPM|5CjtLPmV#_3woX8Flq)z@6P=Gs<BJSfy8d2G&sFwj1F;SkHXMab`E`yw9y
3u~6_YFP%2NL^Gz&_cP;dL149fNYi)3V{8hQqBvjL<G1Xs$!SV{WC66+ELA$?sACmiu_N45;&u{Uldan7wKD<g7y0ck;c^*6h}6_4z-1%py{}L;}6Y&%_t`oXQ*KAG|QJhLO}1KWbB#LaI8PoCI3dhAjBdC*PGuM
8rC4(dvJ>b6~MUQe<<Q67Tc<*C<}3V;-^a#>c<Ay7lgXPo_gnyx`?HMwj*Q}`GvTMi;}$ZsrZUFKUkYLO@%EHj6Ea84h+c1xTf0Q1p?_8mUt~Nh^>o=^;8Gc&PU^;@t6U1IiN-!V7+IHhVhuN8U=VIYR`rNd2SC5
Nm3FqU|bRb9Y7V=RfY|AWk(exZkTT8+u!}zX`NI-WXaDCnb$Zzdc$S=DigQ%KKJ$<=lwcjD4iEGMluq7fPXEouIM<SQBIAIspBUg%0O%ET-mD6h88xP5T>WDP?pz8e^Et0C6P_V!RrrAy8`#C01ti;%P82$%}>xU
r#x#3g(C@{v2`ulFGa2JxmYTAG~LCKX)*ECt`>*yboVN4q|!!weY!5Y9~AR*2D&S3^pGfA*&_2^>|<034FNi1xKo(b058*aBK&vR@%y%`q^-;4RUipX^o9kX9Nw?>>>qb$6;OD(Nf$<xjv=#CG!f_}&}E!`d5*X*
uwkeenozpkYxP`TF9K=nn=QFc@=NG!xKJOpHH3$sm-7LrYTBO;8g*Y~#Qx}uj{x`xxD<`9_$`L_rj&o`aMKrWXs`+AP?5b|Qb;3Ijba-Wp??+^i2V>d*htU0|Cyh-K!UH-e~K#g#JV{t``9&@u1z&UDf9~qY-4Oa
=>vQed2ReXde)*N6{IsZSH?2Cq1)Kd@~m{iIw$_2HK@KuMI!~zIh`=&Tq<%hN^|ejI9Me~r8W_f6O668iRw-6=*@o+y(ivbJ(b*S`CPmoQBUP6UiQpW<a5h|Y*~N$fBINxN%;3agzL^PS4KQt<$Jm<*acUWaCJw#
h*ZtLii#MTowzmu+fcU@gITxJ!Unq^JLh)!wRYmI$pXmKD{GUCMK|l7&yH;$3w6VAI4AGy*IbhBy<}x7MT562B;b_;fkF8tL_{pas#WIanKSf+g(0;X*O%V?O;Qwk=b8o=d#ii~5zBc2DOeeE^xWynisTRl_Aur$
j^#G(P1QdeEtBuFE+80PF09E2LIEdF5tcJ!#_o3@LjtlM=#d0&byHY=v9WT^)UFvKM`!~HOPw<^GI@muVmf0onp~;yXzG@q0=E^FrXVftti7MI=gJ-Z%yu-(Ad=8h3d7<ud9y{(cRD5G#4*#h%IsK}D?1tBG5+7b
1nNG+;18@3z!OpGb%m3>krVy^9mHS7Za5P=QR$dLqp;uct$B?n9>zuSp#<5Kn#$Ak;k}F?Hm|{v9fJFn=-cUxikY_g!r0X$P+=12mk$T}Y&^nC)d)9CxS9#)PCE3NTP6wURy};Fa%!WnI|&x4i!6ROx%(v$gHG8v
QUhd!X_-Xze4oV9ja4r*ewII78_oa{(oo|Hk$nJ9uX>#kbtsuy#RS$UacsS2MvEM)gJJiR(5hS-6e~y&hQTosRA@QoV0ks9Yu%rr1jJc`bfESf<>WSq=XTn$snqg*z&&u5$T1i(kdVGclNYtz6dxf9a1(iNMvQZ+
!l;cK4qs}&KCPEw{-~pLSFnR6ff+d{R@tzDK4uUVd5m&;!7-^<;o;g}W!PsoMFq#FuPHKbxqhuhBb^_qGCuw+o(q!9kUf+zkxbk%NbFpOfd^lx)9Pi=xrZZVFIhV*G=Lmbyp1GzsG**{5$uFJ!)45V6YQzq2H4{;
8Y3&8s~-UmK02m!3H2|-(Smi>PfxFhP70bPc!m{{je{RSvL9WB#yU5>kGjV)AvJQ5Y0;sb-JB3JCRFB=%wIPkHu`giSKs?ETH?wv7aH@|xG@$f55;~9)-6X>3aT2BRj8LYDA66$6z@Rxg2M(?_&l54TCL7jb5J3v
y@}_Qa!u``x1_z2hbkke&~~FS<uIJ3S$C#3%9N+p6mt#cbm|rlSzbd2r6U^TmFsS_(Y(3<{>^qEg<{k6k#-t&JaRn&>XAd1+T0AOUBR17FtXN^#5W5QVNBnF;1<&$=AFEpKElog=O&vIRpM(33`@r6(C+k2;%Ve2
Al~1m>syh|ll)L^snPd|r^oAo%JBvPh53Ft0x}J0b6$Zqyn)E}T!Fyn!TZQ5TW{e|cD3S<KX<04|1xxZaWafDEM$R+e0|TQ1!YOD;{RliF*_H*Q_5{kkO;ZHGXuto{$?S9zRi#*7i;Nt3>e(uHYC7tKU#d<Jzn<m
Kn`H0&zg7Fo;mKaVE9Db5W#4c4ini!0DCL`>;QnVX($T-R(W5^c?j$J+;ma+`QcBJ7T8~M(HCT>F^j#6TLo}iuEJa*cX=bveQ;m2lVuTro`bTkZz7%<9p)I9l8)W~v$-qcPb;k+QsAq~U0^Z5gu`SI_F<*lqFT%3
>kIFQAFf7fGmz|$?1t5VtFnLDn^PGsb`&sga7$x{Cvk==5)-orIe>r$As^wbaHUl+dWL+^;ALzfOfGjmYU)6#j}XcDO=Z!mslo9nD~f_ZiC8^xpmSfIkk!9GyDZ}8;i-qQ$~P`&PeG5EI1ot|jc%mRlOqvc^V7Xy
EX${*3@rRBXKjQ@%rz(G2ut%Mli{0*Ea~K6o`y*v^WStu@_egP0Kz32zs;mAV!;S3bCle2t9vU3u;{wk`QZTustg3x#C%sb&OrithCgPL0dLTo39XE>U5dj#$A=AGk4eNe=5?>II^PpMtl4HkY2pYaL=C5p3kN*A
U}BsKEJ2x-PVsb%E2ER1M+jadK~iw{^jNy5)#TXJg%X{0K<`$_;rYD1!|1u5+QN4N-^&i1|44^ONNH9YF1>NPa5Q`VmsJG1f6tEv%Hu2#G4vcQ&|BDnFCmfe41<U3$_V<U3LT@EV{`$7edFB5d6r`Q5`&l&kWyO2
RBK@kXPk#_bfr_z*2F`1#*RuJMMVI>wcz7W{bbpLt-j;T%<-c#DM>71{>-*&D*+ZU0v+%VV4SrS-T`v4=z(I5n$30<P33`Hnhu`tJa8%YWx{_gz*jcm479nG5bTu39<=JiNZz8{M<;FIkQhC%c{YUS_G&eaejtw~
5O$F9puAbq^^|G*OoJMEA9A_OeJ6O{yE!||S=6Z=>r<nPmq^_g_!-#$<j#G%Jt#5qd1*T?1B{ddDriFOn49ZU-o!r3Dm9xjG8mJ79Hx$yYuJUx`uN6JnhRUJTQ=>X9d&)C)x>ih&=dQFzLb2YhdJmeAL&Xy%F@_k
^%moJ)bQ<Oj%ad;5jG^sewNrvMHBZ^flsWHY+W<|HkN6gs*&-{4(00G@I4<ee?<WCjtD>2_Xkdp<?L#b{Mti^X0DiY&Z0S5>0D>%-VRp8l`eM6*CLz_tC%||#nnH`G;f?<h0*yCi$h529A&Yoa)Q+WHNHpcA)8={
C;`=JBwsGwq(>tTF-W(KNUrBw+(>=jvTo|jc1{C%s*@RJE&vAR&5qA%LZ)a9`kU$jlaD+0{d$xl_8w_E(3va8>|P^VqbUS5QOCZXjS4K+rpWXVsbLqK0p?@$wCJRhp3JTz6NCvvE)5d2fBu&nbj^Usqm(~!U`l2K
v%rXuK91UXNogtGCk?~sY?nHRh_v9d5?siS5h5rrKAl+=!!>A=wf~%72S6^}pz{R>zvnZ5U!LFNZWM%ze*LGHTo46Qn^@_n`ZJfRm@h%g9c<(EhurL~r=A|#mF(Q_)sXJK`jHYFrKamX3v@21kjcV{h7tnY&QU?m
yyH+!(Zb{BMQRLK7rz#NG-7ffD>pM8rjtDk7pBcIZSp}J)?pvMn1!2t&`sH+b=vMKm2`NQ;eF9P%!4pTT=tr>d;7`q{D}JP^xJr6y~&uJRpuHIr8JQ*=V8y<HvUtwWr*|M+26=1<zNuXSqPYSnb_J$n^g8|-Il%J
YrA>Ls29hkf@8X-(iBWvIp>>jId>*kjS26t4&<@gJPJbKuO6rQMJqd@*eVfZ{8V}4@-j>Rv!`}&<%r4X7F4eP8G#+r12(R|7i_}1Of3!-%Bzju-1wnQ3gGsh81>ciI4E2EhjEH3oc&Lu>REL_!;aIc!@fWeLD@=Z
rPT8x$JVc_YDsc0MJf_#p;o;}fL6*s^yUp@f9D8mek^k<LQ2)e@snOv%EbjZI7+LbG95m<O%m+D8&5NZhEVJ6ZpqkAt$IJNTVyx9SQxm2Q=|teoc!rsJj$y<?iAGEED*HxYFTyTH&xTJ!gf!7$hLqHS!DvJ6+(}c
r#RbReBE>_hzvWgV!X!zfd(Yi*oTri<?n)y!CSNef3K%3GWZ$Yc=XwO9Lg#bIt$la_PUDVtIhU6LLpIDUhx%P$)kEg&;<vzu|tNOwv<P})^t7dEv$oGz9)oiz9N){_ZBBK%fZCaqQNA0A&#FZbzrVinW?#Jc)Sq?
&Z?OSN{_yBXZb39(aWWjuzy@RxL!kf%gA`9#NI??sS}qwrIcqSf1YI+r?$l|3B^R9Zq-LGJd%Z;Z-FMo{tURIsi&OAu<x$q*nkPV&VQY2pJY&8Cs1yzWaC?$6~?cb+tW3NuvS!M*Q6tk0xuwHV(pKbq>x$Yod_P~
ffeRyVyHvt9@CtS;ie>Zc>)?maJ}%C_R<f^VcV@#AJzpaC+)_|L@y8ZDqY8$!wubFmlovF7`{=KG7^#Z7thy=^%KqT$PvbP2-!ssR8-|J#fjc!s$tuj>(NjQq(ZgPKE%UY%5IQvyF*$QHtd^Fq~Hon$ez=4{kl{;
JLnbmu6?!#-;*{UE?55*^T#|k)C2j=HvN2#(kMdh`|$a^5^ur%1U%QFbnsuy-;>={UtoY~kU*TAA__2`pFY@P!#im$k_Lz<UmIcg+6=YbQ|ay91`U0+Q3@q5HQBAFPt1!M^sPag0~3D=LIeh^PMS`FY@MtOu(R|Z
LoCMxt=K5D=v-^u#Rmpj#^Of%W0SS+Vn)xNs+6$iQfOPOb3aYjoavvyaE)$~SH=p9Nnx~$vr@O|5z-Y_vRZ@<G;xR<kJMl!sa;=lorOLf24n=?b;?({CQ1}yS+JJT=5V)%UNY<U-t#)5QM^6*!2FMh=wkJPATWjb
*sFCTe}f=8T8q_Gy(@8Cs;RyU((!YE!^q*tzQ4k@A!idtOWv^su0RFywHM5nd*0BVO+Vu8IfGoY+?2Kl5M7jQ67u<CFi2}jjhw9O$r?&{!_|QE`EZ}$3AtVNy<7U8r%S@2L^=J5q6jXLn8W6yh~%O9*@N+OrjGpf
iZlbR$ouxM^5>SVN1WVYRy6QOPeG%hY^X_V0}7~UG|tcA5<MGH6}~!6+hLP!Lgir5b_QNM;tMg@!n%KhJht~@Z;`Xc3D{*d7D>%)V}7~WeySeVTeR)#dkLkFTINpa@UZe6aWL4B>NT?`()&+IDU*Pr%0EGCa!HXg
2-cD1FBMOwC6vVgr6Y!ci;j+qIr=j5fL~r~cdZh@{$Kat836qQj>e*k>u_H+D`yp}z50iSn;Lf7&d18te}X3l3ctB<9emk@D5`KM7pa7XlQ|JDk7aK&@`dz7sB8MuwV1VjR=XuTL!s3W)nu^ZBAsYjyCEfMZ3{Mk
^$gu95RU`$@Iqa2nzY4)Dy!B}f|R!X*0)vp+-xm3V3M`P%r<x_aQA8D;f&jGQ*o{uxRRbfa&_=jcRY4ddEaw1q4=LhE?ns+;ubRM{~8W^SiSfZCzQd+NOy(=yUT8cUiVYAG>di<xp!abxanD{$pMO4wwGU=#{-?p
!I#z&6lrhB3g7#+poXhT_BzIekjPrtXK#${<?z-F6|%oWS0St+$Iakn1`?S^glpw4x&%>m%?B$Mj>vUThY1K>95=pA5n7=33b?KBAT#a8Y3Md6zw>Ur@=L>O-w;<xcPvzNHCSd_pvR*LbsYQ|7GJf(&Jrjm4;-hV
@!Wa8i?FT**?%e>eQvOw8lms$`gjEw59pQ7rcezdyX-O9K^i9kL!+B2u(SAdu`UZpL5G-;4>7=%xtXV=_r7n6YJC+~;`y({*czdnFv)&&%3JC_T~%r_p=ugs(HCE(piZu2%F}~?-qNe2nLWm<OE9FbAM4Eq(}d2{
$`Mxy&$E-sT}HQ11{@50a48YbSKny@Occ)A$sGIbMzf%<7XoQImN}S0yp^I%xmyXo%i%w5O?9iBS&l?r-kU6Qbx?TEEbY!!PBtl$=}>nIBC5P*Rt=R9O})pag#=I9G1MH$&oS^c=-P}6s<ZCPbwMY_lck1Buob<l
iw~+FX!JbL@;&M$Y>+&|ER2E~FIHtV>|jC$PL9(7EXbAEfWC!gw3MpBQ?igt#J>akwG!|O05)*w1{JkwDs&<EH#B&0M@^^a&o_!Rh=9Q;_H6aj!0HL{-{{%9FI*wwkUzicxh}FM0&+wXmc&jK>ozP=1-)z1CEUlG
44|Vr{h%)Ps?+QqB1ENqIqpRU-Lsv5!OfbUS>%r&-YXeti~MpWd(C651nUoSn0mVVC(SZgY5QI&&WlxSwNB$%y!kZ^9j78`FJ)~yf&%G@;0v@$6~^6yTCDnbu9Z;w`!EQ%3ALWSDguXtt>GeUIHpt8z0l$uV6kvI
34qvwjCr9s7l+uzEjrcO1FmCz$Ta<7U;5HSVV44}S8gJk!1^e##iT{`NdxXYSBlWKq1ensvuX1%0vij%)UsT(^9YuUg`Bb95{HCppUebYS5bK{=mp9$q?$aEZ|co)Gdly9>3Caj2PM>|+)$mb(`*o}0jm65Bushh
g0Ti?v?h?&9dT(r&yxljeI;3QS8CK+qCe7qIe_pD3d>rUd{&GReEidv2HZ$UrZS(=sq0ks=u^WvMWi&rB_LI~7t6~s-W)}0lJXcy64O7x_l(jdp=Und00CrnK$q))1v0O(^rvb9S==!rupgjXP%uJDCHOxW8d%G4
hE_|P$BQ#we&%~&=)twiS;f*aV4#yAMIrj=LkoG9C2MWcEmCgr;Xr!?_d^I}L!5|X-#dP?4?yr37O?Owzs>%aO{W9y536(~;l^Vx^?L^xL&G9udxJXGcHH@?C7Hjg60z9p;$|I1`3u48mS?RJG^I*f+Frr~)x1fU
gruM-xM87^qsaEc_l97_p7ts6$!ZY>3r6LZebD+MKEvLA2^dKe#dPegto7g72(X;a@~6w)m}rxA;Ee#5qY!egYdyPb1LjvCq?4iv+3r~OqH>RH>q@1OryZyYTL*l!nL>nE)fpv_hhs@X`tQ;Zp_D>Wa=B%Bo!{mu
@uj9XH=Hy{K(_&&vtlRr&>EhD;cIR9>W$XtzlX<Wd8D}ez#4*oTJXkP=b=H8>uOpBq8Os7>nas6@9@fO`7q>0q*_+QpMj{m^Odnxg3qBZ+A#-$T&nicWJ~<8H01eYA$BX|4C<{hI|I1|0rRU`HT2cd)wz0ku|&R)
vktpf*~Eb)12$vL&ja);;K~E?PSNzhKGXfK68=~du_>-n5D7~vK>}O7x~v7dSmYzfMlgtq!taM0!+-o&333T5(Qf}$fgIlWwQ0J|i-d#sDDIwjudy3Bx8@4{%r#y4j9nYX5Y}zFo3^^QHl34cw@F6$F#x!bsK1sh
4K*~APFN$9>cT$YM5l9n4s{`(ifJ3^Lqr^a$6ZZp^Z~_^F@r@0hJ8~aw3iX4N(Q|A9z1m4BTPCW0Zw?;Y|8kiJM$DK>ZX%2S-(ogcPzgn`II;Wl$A^t8r0Ao4@n6Y%H@Efbs*CH&yAln<QTiY&F;TII%Z+r%e#QW
e)rl@ddv?b<mY_!lE_pka<K26JAf$m`6P5Y?^OH}5>Nc^;4><EjJg!Mw7EXerNeO7C$}iOru9mDfCYLSK*bAzVoQs{M%_QTX#o2XUI#GfSn^ffS+q@}M>*~c3t6YLCXIy@zHZLoV^k<jvOtt@M!zRTpxwvw0gKk)
2A|&5DJbrzeF=>iD>?+gLsw?^D$rH9mE}zuV{gMNO)9GFO7KR%>rXv|qm)F0ctY1Zre4cU=L67z{BHrwN8@4$E!(wZLRilNNJeSPwh!vueVw)V7Arb6KWxbCveK~|2S3>B@^BR#ex%QNkDHt#>6vU(SB^W=iLkKX
XS#YFx3p4-*AK8GRkIZS`<*VkS_juktPqUu&OLYDVS2*~SuNxDsO6aW0g6||FxLIFQ7vn;nA~YrBp`wXwIDZ8tU^F~82``09BZ<`Plu+MWQm@11-#<sK_|HQ!t(Pc{|Svzq_fhJ{;o|9KL}h`h!Fw31oD)ox1v1y
7w~FL+yT_&c<FLQ)Cq&Ynxe~ot6;v3t^l-_)NJ6AkRN7M5!oZ^lzBk7hesHPZvJIO_B_$fUs4c06>!0uXyAul=*s5(+4n^D+==p+)Kza$f*3VMkxwSJFFnnTgq$SY>ff`n?oE0CHNyO+p(DY>X1aOt3J-0kq!V$e
KA?j@SJt#>S(vbgD$_B6O|*(=0#QC7;<AW2QHgke>lU?JU{QV0yyAQ6=cy@0mmYP<KuVk}%+Wxn+hq|-$V<luCqQ5H9gq$!iDGzAk#q{isRZk5az=BTWXeC8zqndF5bV<<t{((}ZT-0Xp{njG-`1?+a#WaLpN^oz
XyuqX#%OjeMwqr==h+UiT%01AII5pkESq<o8nCwAF<^y2Q8sz_k;blyjZRU}uB`Kmqq$N3D*Y!kmT;?gk2L4>9)pn4r$+EP9z=BuNamIUw`@>|o-o?dD|QUbw2rd_rH_SqTPO<NfC9;*(qZ1*EjG#-)1O{LfLNeE
jSwf0_+NxQ>Jn_Bk(T|X>IZp}d_w889(F)H2gFuM0MKD=HQLhoGQ0K|Q<J7aoz54R?UNjJ|Fhfqhi&dkgdQ&jKxB1%LjBJ}A*5-5QSK#B8_?M9t0S=Y82z3>>jfVtk!eKCMew={Ocg8jA7L@T_iAi>ECftNuiKLa
tdACWI(w(bYg|v;vi_F)9J)Yvea+y`*T$jd70~v&L=ncF92#=!SjnO=iw4}2tL3Y+DY$xMQWi>gP~r4Qn(pSk3OK3_XBX+Qw}_~qRi%8O2RtOasL2%B8Gn7F`PZbI5ob2mK!*UB<EY=dzh-QPbAMF*_siPN3hEN>
Fv&b7oCNXt$|Hq4!kM5EAZDII?;(O}|G^-nX&UO*<ATGF2SuFX;?&VqV?NnrKnNzA%iXQq7nFG-sB9nt>-2CGF7K%wa0${`5jfPzg3dp{J;d!@t}8Lh*nKZ6OzSk74bIWj7sjR(ek*~c$cdLflCyKGZx{$o{e=lH
B2`KQFFM&Fw*s2@wjnucFkonB>5TpHp+9YHt9$QjRv}dpsOdXk)=I@m6)hTMS|S^X3=|o&PL}EW(<g35t}>T)_BNuy5TT{ixX@Bz0<_c3d$fpabE-;WLGXB^avIlRwbVhl%l_X*EYRJ=R~@V3$6*z>{>1dFN!!{{
tC0JXCCAdN6OZj~(7Q~mc=vms>2iTl#9$SzOD!mAQrWY4q)rp-K7oduzFac1?o>XUNCTGf)C`9P%k{#d>C__}9HFvsNT3UltVftQD{h%TSSKaaO<F61<*FK;_uZ*`X{G4fp5Qm7g%#v_n;8)f7hmeHnOO~@R5XVv
bt&dD{B`ZWq-1l`(eft8eLpP>n4=d)6o6WV^*9DPe6NT{=jen8jbZ~s|1huH)?!oo-hN@^M2|DY5{(gGhO=g|?Hs>*?(;!~eZWIXe@?VBhV~r-<Q4-ME0N_nFYojb%|VQGlU$Wz-HC-7C@qwPV3$tQDR{X$u@m#`
zxSvsVn#m9l#gvq(Mln6Lv~3`)%L`dK$J9&<NYmtzs!4b!o&X6=$_gM&OC<8OD~F@3GPwzkh*AtL1%R<r^RD>oAuj3tR)3ds?_nV`?QMaz7J@OZYdh$%SsMm0V2q&0OD9%fUZU4aIzx$<Gw%FIxAS<x=PS7x5c^y
BNjVg6_e>$v690{tUve6)h^hcD06DQsGPHA!X3U*O;av_OPH_3`<NJxDd$+apxPec_046@dZ5X{EFQc;FR38*oo*^M5G=JJ+)SaBrQ;~$fv^)jLT`58$|OiUYCT%boc8^at{%=VDU$v9*w2%;8w7Bo4ALS~Jxswi
z#llFNk;3lE+oV}6i80EU&Lgrw0&AUYpR0yCk5;t)=jF=C;Y)}ft3dd>emks#=@v2PrD0CO~lhhgKYOl!3W@zJlOAwGyQgQ!yoCoCep<cv*Cg|OU<R+P~61OMI<3r*)?-Na-J`*u=?PqVgrHU_dk_m#u|)OVN(Cv
FTwbbxG4@);&vKEm+(#x`{gMTWf^6269;0rHdLgPSN1OLHDfiXw=u7$31lV4lJ7~zwdG#Iy3QfOexY=sRL7$acjv1_>o_G$ymGaRh_6L<%F2b0Cvq+%^B+jGM@HTlT)7)5JH5VZV)HVpT_S2f{Py@D>0!A!yA)&S
g-#v*)__FBy|ssaR$`Vn1afjl4~3bZK*N8w*=<7eEC-v-qFx1N7!x(m55QlMG-K9|_!SkX$bq3D#!QSa0couDB0L;<^~tpOjW-Cu0K2Oi9ROu^)D%7KE}4qj5{YHKw4wFD&=lCKeZxufhU$Qkey7>E%J14WrP;W5
#k4`H{Q;$MSyZx{WDJc^x72(D%>Y}RaZfQL>NeSkqc&m*J1t;;{bSJrwb{91i=Y%$)j4{Tw(~?J^!aQ=O>4qA-@=yCi#TRhpGc9lpZYlsO-it+DCLiX6Nwuu<uP%E8nFFN_6O@xX>%7>gG9?;`fVtC(NfODMF*id
n`t3B!u-Cty^t$d<L{`IS7~yENW-yMEcZ&k-*Jn;ybpSTA&UejvrpEH(c(wzU1hRH@}!~fIJg?LSy6f#(6>@DHER{A#>5PJo<A4!hj89(Z$A3h)m&&R6K#FT0iK$KDO$WeTdwm*42c4(2@v`8i^vSk<kzEY6VxJS
n^)2;Ah|N?y(G9rT|iZ{Os5*!jIRe;=p?w68P82F>?Hb09!tnMOb>K*MvSG+RHu&MufMIJgF^Yqfgb@BB4Er0N>T)%5jygZ#w^g@{Jgc6EB^aK^vna$WmMwwXKHh0mjn3}nZH-OFfB)!x_(R<VE{FglHK>Y53B);
&xer*#C`@$D}9<5g6m}Y1<|6^VJ<e$>@8#N&@{fJAZD*mP)3plR8qI}-nkY0f(^8-mmNq9hZeF$&y(0@-awg~u3LaAsIn+VSqH&kWYh=ysZfZU=eL?|r#Cvxbaf9zIAQDIf`spm@MjsnmhT5tGr2!xrFyV4d_M|C
R*=%{e27V(!@oy=aCBDe-rWTszzvJt<7T|@TlQ7>lfdgnM)gX$P>dedX<Z-y*IrE`LZsQPN#QTSAugjTR8e2w6u<HR9V?B<X}~3rL}5e^S#srNR<K9sh`7eQ9U6Ni7>&Sq82I_`_4X)fwnCRqdRotBzQ6;)qcXE2
Bl8DKTZdh>UAsmmTW>Z5L$9Dp*y0+`e{g)ovS346oucBU1x7(Wd_@sfNW$Jb=0gt40~B|OVpYejE#FGCBEZQ~2tW=QjFQX!!+NCqudYfdj_wt4>Rao0h;)`<<CV$Zz9}^80KAbdyd)Eq7;GkwsYc*t-j7VtkO58O
Fh6h;K{n9wON%#<cYhgaX{Z)znp)Vmfo8jL&aURB^_TA|ddas5(^#zJ{#hG7j$%)CNnxO;W?e-+risoQ9b1S44tq`ZOPyNFg%mHFr_QyZTwKp*3|FyWU#<>D;YH1s^0!TGGBCB9X{L%s0^6Gdd^~e>;n8GedK$XH
$sW$=3fiex`1!*7S#71t{ut%p={u#$kC(coR*Nhccy@by+tiZ;#8l`f^PYlp^a4bEr_u_3_)QmrBjI?6Vq6tFkUMShCSj38VQU*h`m`QfPe+rAE=q%RhN2f>fGIAKZE@@wym?uanXdg`bP^@i+aV<MsQHBeq&dnx
IQ|Aflq}OWu}7dm>Ju?0U5rlLOH%01h4`r?7(CsMHuyz5;MIm8*4U6TO98}N`>k!gUl&=(0aL_LKuRsF%Y|qag=Dj>(au8~a-^)YzjnQZ5Pgxa*pK`*M!WZD{PSp>F-_G$Ww<}9Kmq#C?aL=-(N<4ycqi$Mu+yv~
Xl5;1qHRbTTAFam40dLWI!w8Xk6cqcTgjTzkoi;Q@1%_5_Vbh%vgLRPWX%QJ32b0RocP*ij<Vg<HpZ_X?`_497`!H{JANYqOGe0c5Rb%snK}Ue&Whq4(hXFT?;a>PR>`ZWzzFskM<DF%@PB2LCYJT7ra6pC@2*JE
;h`W!frR!5$wXCD;9;x|47~@-4K9K5pmcV<D+R8Qltf#qnG47zIHB`HKyA>C%I}5m*_WAIh)c+S|Hpbu3m((XXTCc!{)5}@iE_uZ_Ht;qS8`KkYd|?U?0>-N{=<;%J|eU2^|9BO^g<`OGmm0yfE3laab!s(iJbZo
Xdq;VXwz{)7zZY?mbhH6%?R<>Df{ai|G2gE@C;q%wDBg>nw|JMNbmf<6v_;wq^beDcdd8Yu3_ym11YD<dnkf=+Zetdt%^W8R(<lGfAT0I<|2%L9ydce$<*sOrF#C(&)P|p-}#VYeRJAahiWWWmaIp3S*I7XBzEv3
B6ycXNi!$c`gX=amvFv=S;gvnVWSvqln%-enKee4KZ%;iNC2mkXA`nt_~|>FiV$2vYkkax_&uRupi^q$!4PT7OD)VD3#=^_B))-6jx?fVcZ`Pa?e&Cau*tg5bZ~;Y_l&GGe*K3xf#qs!dY=uJ_}|3-6ouwP6sl|}
qT-TxSlBDIC-y-wmc$pRjU5WjAPUvwRYuC_6AZvvNiP+Cgyju8$_=1&RBZ!s%k~NJSz$=KPo4J<o-^WpJoi}b7v?8z5!lW3V%U-6cSHTE|E2OOC%;|TyvEY{$gfs!xypD~#xuapiI3s_mB;5_n1kV?q94O!QZq-L
BF3Rh5k4J--t$JBQi?P}DEjxtbWFfazh^ddB_1+dnj-Gh6RmL!=P}4tY@f6>RHQ7<YqgJ=6c?Gbi3DWGqubrPj2@6YZ>OJTOd;7I2~f|#i45HyprO)+)_^_Cm;g2|#JKBAwosQf24SBs%+=t2{M}v~<EB_gPBE=q
m!glq-sE$T5HX>iUKN-)NCn>+Zl{ACiNMH5U<JKj@D;Z+aSWdg6Blqw{rt3juwZQ}^JUyg89s3?#o6$?yS^c1%2W=_^Ru=vXA<6K(4b-P$=wNhO0S<!caOUV6Ri;yp#{>vkVcLq?FOb#YhKln%J_bSD7PMq_oSf|
<QN}l+UgpcPf<e?0l=XuIO0Ly>xk*O_xI{ru8f+A>tYDb#v(FHR}9@RR~<X3+fPwnkM6m)`1{lkZz)A)YJx^VjE;@r`Aw=NbjrvWe;deIS4d?vH*4qJIqEVQkymR13R{gwH~%Z!v;Q1Zc%p9xt_t8_^t)v)W(NzC
)=LV;-{D0+NdOO(MXo9nGb-b20i?o<{zej{2#93_>`uuQTUHiZ<94ikMd6L>DomPbu&t7=(QLg0F~vII*^oghl`*VnKH;YDDYPN|Obd?puB{=!3Dc~SBG*PJp(}q4gfn|EinL~S8*9Vi?9#|FPK>VyX9I|=Ow>g<
w!E}n<W@(g?Q!dIqi+aV1D}3Xs+&D|jUNxVP4WlOw}mJ>q1=8{dy33&))cy%3DjuK1S{C$Q=zy}7)omYH|ntxmmOcOsqo>n{d%{M$#+WXf*~#L;d}oN>|o`AS93v!ycA-ZLl^B0VMxcpNyKFjdWSihHr@SF*If7{
pAK>yqX8h#Kp%?s8RF{!gv!c1Bf&0=wz3>3Z4HVX+lw&#*YjZ5UPZOPqm66Oq*7ig_#7i)u9c939J+KM9sHo#F2g;nINxD@xsv7uQWYRA8TbN_7%Q2NDtoTnIY|$+M>u0PJnmI4PO=Q7dr(vOC55Zyf2T!rDjRtm
Aw-0N`4!<SiKZ#(Ir|3rd-%v_V=I<CsI~}cO|nbV<GnP6i3$41KD{FdMg}Ss^_n~caXgkZ#d8Vr?2*r>m-jr<3@@OVea9yIbh5g~d$=}~XzS<NJz!ouix-l=7J7-dyH^zG9>K;x{X?=*xx^|yPo=GP8K7DNe~ZOq
vO$DvEBLT&7i-&VPqmYM1mjcM!X0C!Ex<SEXGWRLXQObFih0MkPDP^59QN=Uq*IATErvps+B*RopaLumgNGaL^TQr&gywTG;>{k;rT6Y%@>GRR)`;eI{ZhcXfQ8QiF6W>{DS{V{?-Ik4#GA;n`JXlUEXGMw)+)(L
PgKV?jX?#t-uUsh&?c{j()5|O#~9|$`Q2M>8}pLKbOpI~;pK!^R!9<qygz)zU?u|(g%^zAiZTjY<ypySWdE@8-@K=G$=?Sywc!|)?3BKiN{{z329Jws<@10D=2dQArQ7RHHphcX6BJNPfFv>DPy=AVCl4~AG4->o
aPZ7EAw^dX%CuUrnDFq&c}z<576M!KkmW!8GOM9s8+G{4$w>D{I6x0r7McoAPm>N5dGYOvx<@M%rVOn-%Av(O(l>5!9oWxE#2~FiLrW=a9kd#YV?j^OmU9$pqtJuyVEs<pSx<iO&DP`&nV}`BV~qoLVqhhHpnYS?
Tp?gLZJ%B=l7ivUbh*N^oR3#(B@Qqx8$l8?CR)%7F-Ii&&Grym0$Ityi-kea>{wDD%;0?sj$g89hgQ~2b~ftO=_QKwpuX>d<>sELJ$Fhd0Yfw-7XSEs2Nu#;!BwC3-bSn*Jf7;eJvnCR`PP*k)3i#dXdMO<b$$r{
#U|KyfkIH(M%zDG1UEGf$HPi+xn+{*&VK_Trg@z4rVLzo7%1S!37JrS<^oh(C#cD0C*;j6HfP&3ip`+T|2z}E{|n$okiEV2@LqZ8aw7<vE}lyH*<(G93Bw*1%Qg2%B`jnlT%8DfiBUDk58f*D`d$Kg)yi4{nfdaC
jH-PiQ}quhgLSfVG##IU^3<@6KqWdk^;LLds<}P=HP&5$k5S2Ru$PciAzy4$wW!IxTbblo`1uZUc(4iI{h`kGM7!Gz73azJ8}RRksK;c=G#G>xA#iT#Wd3;SJ-8Ee@RV;9m4`gfTmWZ$Hi1cs;m_7A$$p|6s+mxS
BYI*o#RU=NHh1sk>;7U9CzYd|i2OO@f@_~a?r*T(cKOzY#rH>SoclRkT32YUT9v8+<g<L0J76_(G}PtcWQYOp2=TtsHUH}H+473CqLr$D!ttS_Wpmg-sqV&|c$2FBpu-(lpm5N!gq++4l~H0jIDS+EHFDd4%GnK`
>?lK$OmnAuw;SYwZ$6%U1_A^2gE%4-A_PUaH~zbt_9xJsfnxcD)D2D3IW6xo#Vmoup=2dJNL;ZQb!-J>wPxL7riU=R1i(9|r1o@6_B)?cV6UVVQMHQ@4j8_k#*WJD4J-trWm%2a5B5bHYRYRX)ImFqONMpUB#le|
!KIX|n~gM!ICO6gUDwlp*dLP$HmnFdz!hC|o14+OoJEx#U9fgU7xmZccy#;`v%(ml0%m?qAdQvT1U8fDKHMo(t~=dN^!Jyzwcg0v#_Z$oR$DzPkKm)D$F{ZJ0qGAU!9q;F;@>Rf8y0A+H$Qtf1dsSg|Hj?gl`Ra3
bzYsI7hc4nEq=B+8AQy2p5^irV{v)hWCAm$-h=aIdYR<bJQ>7nlbjR7x0Wmb(9`^-u^UIF00FG91fi)CwA<)rvBYQl0ssI200dcD
"""

chunks = list(certificates())
if len(chunks) != 57 or {i for i,x in enumerate(chunks) if x} != {
    2,3,9,10,27,*range(12,21),*range(23,26),*range(32,57)}:
  raise ArithmeticError("missing numerical records")

def diameter_nine():
  """Exclude height <= 4 or undirected diameter <= 8, for any number of labels."""
  from functools import cache
  from math import isqrt

  U = 15*2**18

  def ceildiv(a, b):
    return-((-a)//b)

  def check(ok):
    if not ok:
      raise ArithmeticError("diameter bound failed")

  def upper4(r, f):
    """Upper bound for r T_4(f/r)."""
    check(r >= abs(f))
    return ceildiv(3*r+f+2*(isqrt(2*r*(r+f))+1),8)

  def upper3(r, f):
    a,b = 4096,8192
    while a < b:
      y = (a+b)//2
      if y*(4*y*y-3*8192**2)*r >= f*8192**3:
        b = y
      else:
        a = y+1
    return ceildiv(b**3*r,8192**3)

  @cache
  def upper(k, c):
    """Upper bound for U T_k(c/U), using Chebyshev polynomials."""
    check(abs(c) <= U)
    start = {5:809017,6:866026,7:900969,8:923880}
    a,b = ceildiv(start[k]*U,10**6),U
    while a < b:
      y = (a+b)//2
      x,w = 1,y
      for _ in range(1, k):
        x,w = w,2*y*w-x*U**2
      if w >= c*U**(k-1):
        b = y
      else:
        a = y+1
    return ceildiv(b**k, U**(k-1))

  @cache
  def fan(n, k=5):
    """Integer rays, upper length and upper support from the younger label."""
    rows = []
    for sign in (-1,1):
      for i in range(-n,n):
        z,x = -sign*i,sign*(n-abs(i))
        t = isqrt((z*z+x*x)*U**2)
        r = t+1
        c = ceildiv(z*U**2, r if z < 0 else t)
        rows.append((z,x,r,ceildiv(r*upper(k,c),U)))
    return rows

  def fan_sum(rows, n):
    """Lower bound for 12 U times the negative second moment."""
    total = 0
    a,u = rows[-1]
    for b,v in rows:
      if u >= 0 and v >= 0:
        s,t = u*b,v*a
        total += (s*s+s*t+t*t)*U**3*n//(a*b)**3
      a,u = b,v
    return total

  @cache
  def cs(t):
    norm = U*U+t*t
    return U*(U*U-t*t)//norm,2*t*U*U//norm

  def angles(lo, hi):
    c0,s0 = cs(lo)
    c1,s1 = cs(hi)
    return c1,c0+1,min(s0,s1),U if lo <= U <= hi else max(s0,s1)+1

  def paircheck(k, n):
    """k = 1,2,3,4 for (B,C), (A,B), (A,C), (v,E) respectively."""
    m = 8 if k == 1 else 6 if k == 4 else 7
    rays = fan(n,m)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl, U+lo*lo//U)
      if k != 3:
        if cH <= 0:
          return 0
        rl = max(rl, U*U//cH)
      rh = min(rh,3*upper(m,-cL))
      if rl > rh:
        return 0
      if k == 4 and 2*rh*sH <= U**2: return 0
      if k == 1 and rh*sH <= U**2:
        return 0
      if k == 2 and rh*sH*25 <= 18*U**2:
        return 0
      if (k == 3 and rh*sH*5 <= 4*U**2
          and rh*cH*5 <= 8*U**2 and rl*cL*25 >= 21*U**2):
        return 0
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r, max(z*cL,z*cH)+max(x*sL,x*sH))
        if k >= 3:
          cap = upper3(r,f)
        elif k == 2:
          g = max(abs(x*c-z*s) for c in (cL,cH) for s in (sL,sH))
          cap = max(f+g,ceildiv(8*f,5)+g,ceildiv(r+f,2))
        else:
          cap = max(f,0)
        bound = ceildiv(rh*cap,U)
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U//2,U,3*U)

  def outer(D, F):
    """Bound for the last three groups, with any common scale."""
    g = D if F >= 0 else isqrt(D*D-F*F)+1
    return max(ceildiv(max(84*F,160*F)+80*g,100),
           ceildiv(max(1250*D+1000*F,1620*D+1450*F)+720*g,2000))

  def controls():
    check(1000*upper3((isqrt(5*U*U)+2)//2,-U)<277*U)
    check(1000*upper(6,-U)<422*U and 1000*upper(5,-U)<347*U)
    check(3*upper(8,-U)*5 < 8*U)
    check(3*upper(7,-U)*20 < 29*U)
    check(3*upper(5,-U)*25 < 26*U)
    # Tilt by 2/25 relative to -A/|A|.  Bound the W group by cos(alpha).
    D = ceildiv(251*U,250)
    check(3*outer(D,-U) < U)
    for i in range(2048):
      x,y = i*U//2048,(i+1)*U//2048
      f = -x-2*isqrt(U*U-y*y)//25
      check(3*y*upper4(D,f) < U**2)
    # Nearly axial bounds relative to -v.
    check(3*outer(ceildiv(1040*U,1000),-U) < U)
    check(3*upper4(ceildiv(1037*U,1000),-U) < U)
    for j in (1,2):
      check(3*(25-2*j*j)*(5+j)**2 < 4*5**4)

  def near_axis():
    """First-child test on the plane spanned by v and the child."""
    n = 80
    R = ceildiv(26*U,25)
    lines = []
    for o in (-1,1):
      for k in (-1,1):
        rows = []
        for z,x,r,h in fan(n):
          if z > 0:
            continue
          F = R*z+ceildiv(R*abs(x)*282*(o*x >= 0),1000)
          D = ceildiv(R*1040*r,1000*U)
          G = R*z+ceildiv(R*abs(x)*274*(k*x >= 0),1000)
          W = ceildiv(R*1037*r,1000*U)
          rows.append((z,x,max(h,outer(D,F),upper4(W,G))))
        lines.append(rows)

    def visit(a, b, data):
      rL = 4*U**3//(3*(U+b)**2)
      cL = U-ceildiv(2*b*b,U)
      rH = U-2*a*a//U
      if rL > rH:
        return 0
      sL = 2*a*isqrt(U*U-a*a)//U
      sH = ceildiv(2*b*(isqrt(U*U-b*b)+1),U)
      qL,qH = rL*sL//U,ceildiv(rH*sH,U)
      pL = rL*cL//U
      for j in (35,32,40,30,44,37,42):
        rows = [(bound,-ceildiv(z*((100-j)*U+j*pL)+j*x*(qH if x >= 0 else qL),100))
            for z,x,bound in data]
        if fan_sum(rows,n)*qL*j*(100-j) > 8*100**2*U**2:
          return 1
      check(b-a > 1)
      m = (a+b)//2
      return visit(a,m,data)+visit(m,b,data)

    return tuple(visit(U//5,2*U//5,data) for data in lines)

  @cache
  def radius_bound(cL, sH):
    t = min(U,-cL+ceildiv(2*sH,25))
    if t < 0:
      t = ceildiv(t*250,251)
    return ceildiv(753*upper(5,t),250)

  def main_boxes():
    n = 12
    rays = fan(n)
    tally = [0]*4
    u5 = upper(5,-U)

    def visit(lo, hi, rl, rh, ul, uh, bl, bh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl,U+lo*lo//U)
      rh = min(rh,radius_bound(cL,sH))
      if rl > rh:
        return
      pl = min(rl*cL,rh*cL)//U
      ph = ceildiv(max(rl*cH,rh*cH),U)
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)

      # (2u-p)^2 + (2b-q)^2 <= R^2.
      uh = min(uh,(rh+ph)//2+1)
      e = max(0,2*ul-ph,pl-2*uh)
      if ul > uh or e > rh:
        return
      d = isqrt(rh*rh-e*e)+1
      bl = max(bl,(ql-d)//2)
      bh = min(bh,(qh+d)//2+1)
      f = max(0,2*bl-qh,ql-2*bh)
      if bl > bh or f > rh:
        return
      uh = min(uh,(ph+isqrt(rh*rh-f*f))//2+1)
      if ul > uh:
        return
      if sH*1000 <= cL*282 and bh*1000 <= ul*274:
        tally[0] += 1
        return

      # Lower bound for |W|^2-pu, then signed transverse projections.
      m = max(ul,min(uh,ph//2))
      H = m*m-ph*m-1+bl*bl
      if H > bh*qh:
        return
      wr = min(rh,isqrt(uh*uh+bh*bh)+1)
      if ul > wr or pl > rh:
        return
      mW = isqrt(U*U+(bh*U//ul+1)**2)+1
      if 3*max(ceildiv(uh*upper4(mW,-U),U),ceildiv(rh*outer(U,-cL),U),u5) < max(ul,pl):
        tally[1] += 1
        return

      # Try the two planes, starting with the larger determinant bound.
      small = min(hi-lo,rh-rl,uh-ul,bh-bl) < U//64
      for mode in ((1,0) if bl > ql else (0,1)):
        low = ql if mode == 0 else bl
        if low < U//5 or (not small and 4*low < 3*max(ql,bl)):
          continue
        if mode == 0:
          L = max(-bh,H//(qh if H >= 0 else ql))
          a = min(24,max(16,(13*U+11*((lo+hi)//2)+U//2)//U))
        else:
          K = max(-qh,H//(bh if H >= 0 else bl))
          kL = max(-sH,K*U//(rh if K > 0 else rl))
          a = min(23,16+7*bl//(2*ul))
        rows = []
        for z,x,r,h in rays:
          if mode == 0:
            f = (cH if z >= 0 else cL)*z+(sH if x >= 0 else sL)*x
            F = ceildiv(f*(rh if f >= 0 else rl),U)
            height = -ceildiv((32-a)*z*U+a*F,32)
            if height < 0:
              rows.append((1,-1))
              continue
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else L)*x
            g = max((cH if x >= 0 else cL)*x-(sL if z >= 0 else sH)*z,
                -(cL if x >= 0 else cH)*x+(sH if z >= 0 else sL)*z)
            C = max((84 if f < 0 else 160)*f+80*g,0)
            B = max(1250*r+1000*f,1620*r+1450*f)+720*g
            o = ceildiv(max(20*C,B)*rh,2000*U)
          else:
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else bl)*x
            height = -ceildiv((32-a)*z*U+a*G,32)
            if height < 0:
              rows.append((1,-1))
              continue
            F = (cH if z >= 0 else cL)*z+(sH if x >= 0 else kL)*x
            if F < -r:
              return
            o = ceildiv(rh*outer(r,F),U)
          W = ceildiv(wr*r,U)
          if G < -W:
            return
          rows.append((max(h,o,upper4(W,min(W,G))),height))

        # Cut a smaller triangle off the positive moment bound using W.
        reduced = U
        if mode == 0 and L > 0 and ph < U:
          alpha = uh-(pl*L//qh if pl > 0 else pl*bh//ql)
          excess = ul-U+L*(U-ph)//qh
          X = min(U,excess*(32-a)*U//(32*alpha)) if alpha > 0 else U
          Y = min(U,excess*a*ql//(32*bh))
          reduced -= X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        if fan_sum(rows,n)*a*(32-a)*low > 8*32**2*U*reduced:
          tally[2+mode] += 1
          return

      lengths = [3*(hi-lo),rh-rl,uh-ul,bh-bl]
      i = lengths.index(max(lengths))
      args = [lo,hi,rl,rh,ul,uh,bl,bh]
      check(args[2*i+1]-args[2*i] > 1)
      m = (args[2*i]+args[2*i+1])//2
      left,right = args.copy(),args.copy()
      left[2*i+1] = right[2*i] = m
      visit(*left)
      visit(*right)

    visit(0,3*U//2,U,4*U,U,4*U,0,4*U)
    return tuple(tally)

  def stem5(second=False):
    """Original root at most three steps above a height-five subtree."""
    n = 32
    rays = fan(n,6)
    check(3*upper3(U,-4*U//5) < U)
    check(3*upper(6,-U)*100 < 127*U)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      if second:
        if cH <= 0:
          return 0
        rl = max(rl,U**2//cH)
        rh = min(rh,ceildiv(139*U,100))
      else:
        rl = max(rl,U**2//upper3(U,min(U,cH)))
        rh = min(rh,3*upper(6,-cL))
      if rl > rh:
        return 0
      if rh*sH*100 <= 55*U**2 and (second or (
          rl*cL*100 >= 85*U**2 and rh*cH*100 <= 155*U**2)):
        return 0
      ph = ceildiv(max(rh*cH,rl*cH),U)
      qh = ceildiv(rh*sH,U)
      dL = -rh
      if second:
        pass
      elif ph*100 < 84*U:
        disc = 10000*qh**2-4*84*U*(84*U-100*ph)
        if disc < 0:
          return 0
        dL = (100*qh-isqrt(disc)-1)//168
      else:
        ql = rl*sL//U
        j = 100*ph
        phi = U*(j-84*U) if j < 168*U else ceildiv(j*j,336)
        dL = (100*ql-isqrt(10000*ql**2+4*84*phi)-1)//168
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r,max(z*cL,z*cH)+max(x*sL,x*sH))
        wt = max(U*z,rh*z)+abs(x)*(isqrt(rh*rh-U*U)+1)
        if x < 0:
          wt = min(wt,max(U*z,rh*z)+x*dL)
        if second:
          side = ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200)
        else:
          side = ceildiv(rh*r+wt*U,2*U)
        bound = max(side,ceildiv(rh*(r+f),2*U))
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U,U,3*U)

  def single5(extra=False,n=20, pieces=512):
    """At height five the deepest vertices need two depth-two ancestors."""
    # D=(-1, .7) controls the clipped support at rays close to -e.
    r = isqrt(149*U**2)+1
    check(1000*ceildiv(r*upper(6,ceildiv(-10*U**2,r)),U) <= 7042*U)

    def from_child(k,z,x,r):
      # For P, -L in the first projection, P+(11/5)L <= 6/5.
      value = 0
      for i in range(pieces):
        a,b = i*U//pieces,ceildiv((i+1)*U,pieces)
        j = max(a,min(U//2,b))
        L = min(isqrt(j*(U-j))+1,ceildiv(6*U-5*a,11))
        F = max(z*a,z*b)-x*L
        D = ceildiv(r*(isqrt(b*U)+1),U)
        F = min(D,F)
        if k == 4:
          h = upper4(D,F)
        else:
          h = ceildiv(D*upper(5,ceildiv(F*U,D)),U)
        value = max(value,h)
      return value

    @cache
    def lines(depth,high):
      data = []
      for z,x,r,h in fan(n):
        if not high and x < 0:
          h = min(h,from_child(4,z,x,r))
        if depth == 4:
          a = ceildiv(r*upper(6,ceildiv(z*U**2,r if z<0 else r-1)),U)
          if 10*abs(x) <= -7*z:
            a = min(a,ceildiv(U*(546*abs(x)-322*z),1000))
          if not high and x < 0:
            a = min(a,from_child(5,z,x,r))
          h = max(h,a)
        h = max(h,ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200),
             ceildiv(max(100*z,139*z)*U+97*abs(x)*U,100))
        Q=50 if (x>0 and extra) or (x<0 and high and not extra) else 10
        for p in range(100,114):
          R=ceildiv(isqrt(((p+1)**2+2500)*r*r)+1,100)
          F=ceildiv((max(z*p,z*(p+1))+Q*abs(x))*U,100)
          h=max(h,upper3(R,min(R,F)))
        data.append((z,x,r,h))
      return data

    def visit(depth,high,lo,hi,rl,rh):
      cL,cH,sL,sH = angles(lo,hi)
      cH = min(U,cH)
      cap = upper4(U,-cL) if depth == 5 else upper3(U,-cL)
      rl = max(rl,161*U**2//(500*cap) if depth == 5 else U**2//(3*cap))
      rh = min(rh,(U+cH)//2)
      if rl > rh:
        return 0
      pl = min(rl*cL,rh*cL)//U
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)
      rows = []
      for z,x,r,h in lines(depth,high):
        f = (cH if z>=0 else cL)*z+(sH if x>=0 else sL)*x
        F = ceildiv(f*(rh if f>=0 else rl),U)
        if depth == 5:
          h = max(h,ceildiv(rh*upper4(r,min(r,f)),U))
        rows.append((z,F,h))

      # Lower estimates for the parent corner intercepts divided by
      # 1-lambda and lambda respectively.
      A = B = 0
      if rl > cH:
        eta = 2*rl-cH
        top = min(U,2*rh-cL)
        H = isqrt(U**2-eta**2)+1
        J = isqrt(U**2-top**2)
        if H < sL:
          den = sH*top+max(cH*H,cH*J)
          A = U-ceildiv(cH*U,rl if cH>=0 else rh)
          B = U*(rl-cH)*(sL-H)//den
      choices = (4,6,3,7,5,8,2,9) if high else (10,9,11,12,8,13,14,15,16)
      for a in choices:
        def cut(A,B):
          X=min(U,(32-a)*A//32)
          Y=min(U,a*B//32)
          return U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        red=cut(A,B)
        if extra:
          ph=ceildiv(max(rh*cH,rl*cH),U)
          red=min(red,cut(min(U,U*(U-ph)//max(1,10*qh-pl)),U-ph))
        if high:
          d = max(0,((32-a)*5*U+a*(5*pl-11*qh))//160)
          red -= (32-a)*2000*d**3//(32*2187*U**2)
        score = fan_sum([(h,-ceildiv((32-a)*z*U+a*F,32)) for z,F,h in rows],n)
        if score*a*(32-a)*ql > 8*32**2*U*red:
          return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo<=1:
        m = (rl+rh)//2
        return visit(depth,high,lo,hi,rl,m)+visit(depth,high,lo,hi,m,rh)
      m = (lo+hi)//2
      return visit(depth,high,lo,m,rl,rh)+visit(depth,high,m,hi,rl,rh)

    return tuple(visit(d,h,0,3*U//2,U//4,U) for d in (4,5) for h in (False,True))

  def two5(n=26,pieces=512):
    # Lower and upper M times 1000, hundredths of opposite and same-side
    # height slopes, hundredths of the B budget.
    cases=[(322,335,14,18,900),(335,350,14,20,900),(350,362,14,22,900),
         (362,375,16,22,875),(375,390,16,24,835),(390,403,18,28,791),
         (403,410,18,28,776),(410,415,18,28,763),(415,418,18,28,751),
         (418,420,18,30,744),(420,422,18,30,737)]
    rays,base=[],[]
    for i in range(-n,n+1):
      z,x=i,n-abs(i)
      r=isqrt((z*z+x*x)*U**2)+1
      g=139*r+U*max(100*z,127*z)
      base.append(max(upper4(r,z*U),ceildiv(U*(max(85*z,127*z)+55*x),100),
              ceildiv(g+20*x*U,200)))
      rays.append((z,x,r,max(base[-1],ceildiv(g+55*x*U,200))))
    def case(low,high,D,E,C):
      l=low*U//1000
      m=ceildiv(high*U,1000)
      def smax(p):
        return min((U+isqrt(U*(U+8*p))+1)//4,24*m-p-isqrt(512*m*m-64*m*p))
      weak=base.copy()
      strong=[h for z,x,r,h in rays]
      for i in range(pieces):
        a=9*U*i//(8*pieces)-U//8
        b=ceildiv(9*U*(i+1),8*pieces)-U//8
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if t<0:
          continue
        q=isqrt(t)+1
        for j,(z,x,r,h) in enumerate(rays):
          if z>=1:
            break
          r0=ceildiv(s*r,U)
          p=a*z if z<0 else b*z
          weak[j]=max(weak[j],upper4(r0,min(r0,p)))
          strong[j]=max(strong[j],upper4(r0,min(r0,p+q*x)))
      weak[0]=strong[0]=n*m
      def negative(h,d):
        return fan_sum([(a,-ceildiv(U*(100*z+d*x),100))
                for a,(z,x,r,_) in zip(h,rays)],n)//8
      full=[max(a,h) for a,(_,_,_,h) in zip(weak,rays)]
      side=negative(strong,E)+negative(full,-E)
      allB=[a if z<=0 else max(a,r) for a,(z,x,r,h) in zip(strong,rays)]
      check(negative(allB,-D)+2000*U//(D*(D+20))>ceildiv(C*U,100))
      countA=countB=0
      def testB(a,b,u,v):
        nonlocal countB
        countB+=1
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if u*u>t:
          return
        v=min(v,isqrt(t)+1)
        cap=[]
        for j,(z,x,r,h) in enumerate(rays):
          y=ceildiv(s*r,U)
          f=(a if z<0 else b)*z+v*x
          cap.append(max(weak[j],upper4(y,min(y,f))))
        cap[0]=n*m
        val=negative(cap,-D)
        K=D*a+100*u
        if K>D*U:
          val+=U*(K-D*U)**4//(10000*D*K*u**3)
        if 100*val>C*U:
          return
        if max(b-a,v-u)<2:
          raise ArithmeticError(('B',high,a,u,val))
        if b-a>v-u:
          w=(a+b)//2
          testB(a,w,u,v)
          testB(w,b,u,v)
        else:
          w=(u+v)//2
          testB(a,b,u,w)
          testB(a,b,w,v)
      def testA(a,b,i,j):
        nonlocal countA
        countA+=1
        cl,ch,sl,sh=angles(a,b)
        ch=min(U,ch)
        rl=max((cl+U-j)//2,l*U//upper4(U,-cl))
        rh=min((ch+U-i+1)//2,ceildiv(m*U,upper4(U,-ch)-2))
        if rl>rh:
          return
        pl=min(rl*cl,rh*cl)//U
        ph=ceildiv(max(rl*ch,rh*ch),U)
        ql=rl*sl//U
        qh=ceildiv(rh*sh,U)
        A=B=0
        if rl>ch and j<U:
          H=isqrt(j*(2*U-j))+1
          J=isqrt(i*(2*U-i))
          den=sh*(U-i)+max(ch*H,ch*J)
          if H<sl and den>0:
            A=U-ceildiv(ch*U,rl if ch>=0 else rh)
            B=U*(rl-ch)*(sl-H)//den
        def pos(d):
          if ql<=0 or 100*ql<=d*ph:
            return 1000000*U
          X=min(U,A*(100*ql-d*ph)//(100*ql+d*(U-ph)))
          Y=d*min(B,U,U-ph)*U//(100*qh+d*(U-pl))
          red=U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
          return max(ceildiv(red*(100*ql+d*(U-p))**4,10000*d*ql**3*(100*ql-d*p)) for p in (pl,ph))
        if pos(E)<side:
          cap=[]
          for k,(z,x,r,h) in enumerate(rays):
            w=(ch if z>=0 else cl)*z+sh*x
            cap.append(max(full[k],ceildiv(rh*upper4(r,min(r,w)),U)))
          cap[0]=n*m
          if pos(D)<negative(cap,D)+C*U//100:
            return
        if max(b-a,j-i)<2:
          raise ArithmeticError(('A',high,a,i))
        if 2*(b-a)>j-i and b-a>=2:
          w=(a+b)//2
          testA(a,w,i,j)
          testA(w,b,i,j)
        else:
          w=(i+j)//2
          testA(a,b,i,w)
          testA(a,b,w,j)
      testB(-U//8,U,0,U)
      testA(0,3*U//2,0,2*U)
      return countA,countB
    return tuple(case(*q) for q in cases)

  controls()
  pairs = paircheck(1,32),paircheck(2,64),paircheck(3,48),paircheck(4,32)
  return pairs,near_axis(),main_boxes(),(stem5(),stem5(True))+single5()+single5(True),two5()

def common(parent, siblings=False):
  """Apply the diameter theorem and the verified arm descriptors of PR #273321."""
  if len(parent) not in (12,13) or parent[0] != -1:
    raise ArithmeticError("expected twelve or thirteen labels")
  paths = [()]
  for i, p in enumerate(parent[1:],1):
    if not 0 <= p < i:
      raise ArithmeticError("parents must precede children")
    paths.append(paths[p]+(i,))
  h = max(map(len, paths))

  def branch(a, ps):
    return [()]+[p[p.index(a)+1:] for p in ps if a in p and p[-1] != a]

  def distance(p, q):
    common = 0
    for a,b in zip(p,q):
      if a != b:
        break
      common += 1
    return len(p)+len(q)-2*common

  if h > 8:
    return False
  if all(distance(p,q) <= 8 for j,p in enumerate(paths) for q in paths[:j]):
    return True

  # Height five after changing coordinates by at most three edges.
  # Off this stem and its terminal subtree allow children of the root
  # and direct children of the last ancestor.
  deep = [p for p in paths if len(p)==h]
  stem = deep[0][:h-5]
  if len({p[:h-3] for p in deep})==1 and all(
      len(p)<=1+(siblings and h==6 and len(deep)==1) or
      p[:h-5]==stem or p==stem[:len(p)] or
      (len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    return True
  if h<=7 and all(p[:h-5]==stem or p==stem[:len(p)] or
        (siblings and len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    if len({p[:h-3] for p in paths if len(p)>=h-1})<=2:
      return True

  def fits(lengths, bound):
    return (max(lengths)<=bound and lengths.count(bound)<=1 and
        sum(v>=bound-1 for v in lengths)<=2)

  def paired(ps,j,k):
    if max(map(len,ps))>6:
      return False
    for a in ps:
      if len(a)!=2:
        continue
      A=[p for p in ps if a[-1] in p]
      if k==1 and sum(len(p)==6 for p in A)>1:
        continue
      if k==3 and len({p[2] for p in A if len(p)>(3 if siblings else 2)})!=1:
        continue
      if not k and not fits(list(map(len,A)),6):
        continue
      # Record 20 with the extra depth-three group validated.
      if j==3 and len({p[2] for p in A if len(p)>3})!=1:
        continue
      for b in ps:
        if len(b)!=2 or a==b:
          continue
        B=[len(p) for p in ps if b[-1] in p]
        if max(B)>j or (not k and not fits(B,j)):
          continue
        if all(len(p)<=(2 if k else 0) or p==a[:-1] or p==b[:-1]
             or a[-1] in p or b[-1] in p for p in ps):
          return True
    return False

  # Records 2,3.
  ps=paths
  for shifts in range(3):
    if max(map(len,ps))<=6 and len({p[2] for p in ps if len(p)>3})==1:
      return True
    first=[p[-1] for p in ps if len(p)==1]
    if len(first)!=1 or shifts==2:
      break
    ps=branch(first[0],ps)

  # PATH8 entries 36 through 43 with one first child.
  if h==8:
    if sum(len(p)==1 for p in paths)!=1:
      return False
    ps=branch(next(p[0] for p in paths if p),paths)
    for t in ps:
      if len(t)==7:
        x,y,z=([len(p) for p in ps if a not in p] for a in t[1:4])
        if max(x)<=2 and max(y)<=3 and max(z)<=4:
          return True
        if fits(list(map(len,ps)),7) and max(y)<=3 and y.count(3)<=1 and max(z)<=3:
          return True
    return False

  # Records 23-25 and 12-20,27.
  if paired(paths,4,1) or paired(paths,4,3):
    return True
  d=list(map(len,paths))
  for t in paths:
    if len(t)==7:
      x,y,z=([len(p) for p in paths if a not in p] for a in t[1:4])
      if max(z)>5:
        continue
      if max(x)<=3 and x.count(3)<=1 and max(y)<=3:
        return True
      if fits(d,7):
        if max(y)<=3 and y.count(3)<=2:
          return True
        if max(x)<=2 and max(y)<=4 and y.count(4)<=2:
          return True
    elif len(t)==1:
      r=max(len(p) for p in paths if t[-1] not in p)
      if r<=1:
        ps=branch(t[-1],paths)
        if (r==0 and paired(ps,4,0)) or paired(ps,3,0):
          return True
  return False

"""Centroid and area verification. No floating-point predicates."""
from fractions import Fraction as Q
from itertools import combinations as choose

def require_geom(condition):
  if not condition:
    raise ArithmeticError("invalid solid")

def scalar3(u, v):
  return sum(a*b for a,b in zip(u,v))

def wedge3(u, v):
  return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

def determinant3(u,v,w):
  return scalar3(u,wedge3(v,w))

def polygon(vertices, n):
  # Drop a coordinate with nonzero normal component. The planar projection
  # is injective on the facet, including its boundary.
  axis = max(range(3),key=lambda j: abs(n[j]))
  x,y = (axis+1)%3,(axis+2)%3
  pts = sorted(vertices,key=lambda p:(p[x],p[y]))
  def chain(iterator):
    out = []
    for u in iterator:
      while len(out)>1:
        a,b = out[-2:]
        if (b[x]-a[x])*(u[y]-a[y]) > (b[y]-a[y])*(u[x]-a[x]):
          break
        out.pop()
      out.append(u)
    return out[:-1]
  loop = chain(pts)+chain(reversed(pts))
  require_geom(len(loop)>=3 and len(loop)==len(set(loop))==len(vertices))
  return loop if n[axis]>0 else loop[::-1]

RESHETOV = (
  (19,70,-410), (0,289,-186), (-26,-389,-2), (-6,207,-331), (13,-329,101),
  (1,-167,233), (-5,-263,181), (0,-73,253), (-27,-85,-443), (0,107,201),
  (0,181,103), (0,287,-27), (32,-394,-134), (0,18,244)
)
def check_reshetov():
  from math import lcm
  H = lcm(*(scalar3(v,v) for v in RESHETOV))
  normals = [tuple(x*(H//scalar3(v,v)) for x in v) for v in RESHETOV]
  require_geom(len(set(normals)) == len(normals) == 14)
  # Four normals with a positive linear dependence spanning 3-space.
  for T in choose(normals,4):
    w = [(-1)**i*determinant3(*(T[:i]+T[i+1:])) for i in range(4)]
    if min(w)>0 or max(w)<0:
      break
  else:
    raise ArithmeticError("boundedness")
  volume = 0
  moment = [0]*3
  points = set()
  for a in normals:
    u,*rest = section_vertices(a,normals,H,2**20)
    points.update([u]+rest)
    for v,w in zip(rest,rest[1:]):
      t = determinant3(u,v,w)
      require_geom(t>0)
      volume += t
      for i in range(3):
        moment[i] += t*(u[i]+v[i]+w[i])
  G = tuple(s/(4*volume) for s in moment)
  require_geom(len(points)==24)
  h = [H-scalar3(a,G) for a in normals]
  require_geom(min(h)>0)
  for i,a in enumerate(normals):
    slack = min(h[j]*scalar3(a,a)-h[i]*scalar3(a,b)
                for j,b in enumerate(normals) if i!=j)
    require_geom(slack>0 if i==10 else slack<0)
  print("2014 witness confirmed, 14 faces, 24 vertices")
  return G,points


# New. A key is (mode, m, k, second cutoff in units of 2**-22).
# Values list (maximum mark depth, off-spine tags).
ADDED = b"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j;0((Ivt0lH0#$yk+cKKt_hjIh4ABvYOGZ?-CPa){kLn?d=8w9jq$me`w%k|pAzyp*+D3H1SM{HZKtzdmj0}X3-JiEo!j7}F4%|17S0I=NuV}tQ%1!kcmM?EUevXXKL6kLu
EdNV%emGV9`!4gj3RW`IBPjfEv%ou?)c=cjO^+ohq|9B-w!Du_d&88bBeBIfAYKBp@okJrmHn}=G>GuuUh~pAzZKIig)-Nip>ylgFi_|`U(<Rmx^%U<iV?U!F(((%P7FdK;YltYKt)BUt)!1^vyNk@pRdokcgth}
Yg|xG(@l>+3ll7nb6O?Qs!!VL@Rgv9jo;l+o%aXa`uJV)xcK`@2=mIy(u3ShZw4+fR7H7z@$Zetb4+-8*DHWqh@tN9G#49wo2Sd^j|)v#sNz<24LyMfiqSI_ej{e_sUMjuDErSj11NxxnH*``dp>S#GQYEBZ~!-`
bOlc=P!dsb!mHzENhPkOmz_W7GEZ4fjSNd3$*~kEwR<A#U`gM6Vg1kfFpPrPe`%>|FTZ;mANSYIr=t4;(k=>+WOb<LUc+4u$J-mx;sKbpwsc%n@_%r9Q3vH?;)Gsl2I?QYS&DD2dSfDu<83!_iYj~~NY&*mIK1yH
h8B|&014;*tFU@Tt6YlZ>(X;{cA&>}F}O`5uo!9ix-6SF)Y#EHmuMLrk_L0<GiQU5aF_s5H*N7Rjvn-J7siaOT88cgg*(GG%;&oLP!7;dTzkPmNUd<nJ-5C56mq3BH*Ee#d}!4}N4h3E-{E~KYA?5w_OTLJ*&<u&
Q@F~mn*@BZ1vRl2i7Ve5VQSB;oEu}qr0UXy@`U}W$nj9STAO3^`}`DignPvHSxDhNYVxHtO(}X<EI-x0gJ7~ljlssqrw>PL_eF_goS-)S^3dJ-6a;h_3|poq6?&$)9Vo~yVR|X?($v)SI2c@)IXE>*&Kkr!J(XXC
O?n%GAoXpWiF2BlNo&dcJ5jj4vy(@DP#bu85d<&fDC-Auc{~CiCUtlNpmhEFz&Hz}mvXwY8)sA(d?xEl@gQ9~%GS!%oDL*H3qv9DN{rlCmirE8;AHBCBQUY&M2}F*bcr=;&?qLEia8T8$8bPz({oY#MA-n92jSm|
nI(qPM-a^tKz!6Bv0s}e%Idp2=v9t%1D$Wm3>(a!yb;aQi80@zxKI0V`N|Axq?;jJ^xWbMW7Y_J&k2M=#wflt3tjih)s=&}8xpp=@UrBb`{U@mP|axw=&J27ekl%A+!K|MR<*TG^rT@5#}*cbp`2c*?lH5sXCQU{
rd~-gxV^CM^|{-;kC^TVm9H)Kqw7Zh+#1_rRj`bzjO*OkQo~)X9=#@;9AxiMC>z4|BB3a66OlDEwN7ctvD6Yrq*>*oVG)I&UBKqKm`b)q<?KKqG!pN~r8w_o&JHb&^8`kxhcku9p#h`sC8r==RQ`66rL#RUHKyK#
_*hfdtB{k$=3GR?3f1Nem_)NotV{#;!$U%0{qLY41Tp-9V)vy>b+LcpD#e;3m`j$Q$yxC=8>B<csMj_My7MA&>OjlPMVc=z0OBGZ_y7O^*@#S9(sm-200GYl%ozXxjMJ9^vBYQl0ssI200dcD
"""

def section_vertices(a, normals, H, box=4):
  """Clip the plane a.X = H in the two free coordinates."""
  k = max(range(3), key=lambda i: abs(a[i]))
  i, j = (k+1) % 3, (k+2) % 3
  t = abs(a[k])
  sign = 1 if a[k] > 0 else -1
  # Homogeneous coordinates (x,y,w) represent (x/w,y/w) with w positive.
  ring = [(s*box, r*box, 1) for s, r in ((1,1), (-1,1), (-1,-1), (1,-1))]
  for b in normals:
    A = b[i]*t - sign*b[k]*a[i]
    B = b[j]*t - sign*b[k]*a[j]
    C = H*(t - sign*b[k])
    slack = [C*w-A*x-B*y for x, y, w in ring]
    if min(slack) >= 0:
      continue
    clipped = []
    for h, v in enumerate(ring):
      u = ring[h-1]
      s, r = slack[h-1], slack[h]
      if (s < 0 < r) or (s > 0 > r):
        z = tuple(abs(r)*x + abs(s)*y for x, y in zip(u, v))
        g = gcd(*z)
        clipped.append(tuple(x//g for x in z))
      if r >= 0:
        clipped.append(v)
    require_geom(len(clipped) >= 3)
    ring = clipped
  points = set()
  for x, y, w in ring:
    require_geom(w > 0 and max(abs(x),abs(y)) < box*w)
    v = [0]*3
    v[i], v[j] = Q(x,w), Q(y,w)
    v[k] = Q(H*w-a[i]*x-a[j]*y, a[k]*w)
    require_geom(scalar3(a,v) == H)
    points.add(tuple(v))
  return polygon(points, a)




from math import gcd
"""Independent integer path proof. See README for the analytic inequalities."""
def cap_paths_proof():
    from functools import lru_cache
    import math
    import numpy as np
    Q0=1<<17
    P0=1<<12
    D0=1<<12
    F0=1<<15
    R0=1<<14

    def need(ok):
        if not ok:raise ArithmeticError("invalid spherical bound")
    def upper_sqrt(t):
        # A proposal only. The comparison validates every result using integers.
        a=np.sqrt(t).astype(np.int64)+1
        need(np.all((a>=0)&(a<=2*Q0)))
        need(np.all(a*a>=t) and np.all((a-1)*(a-1)<=t))
        return a
    def ceildiv0(a,b):
        return -((-a)//b)
    @lru_cache(None)
    def tables0():
        # Table of upper bounds on cos(angle/k)^k and lower bounds on angle-cost inverses.
        # Sample the half-angle tangent on [0,1] and multiply exact Gaussian integers.
        Q=Q0;F=F0;R=R0
        v=[[]for j in range(14)]
        for p in range(R+1):
            a,b,c=R*R-p*p,2*R*p,R*R+p*p
            x,y,h,r=1,0,1,1
            for j in range(1,14):
                x,y=x*a-y*b,x*b+y*a;h*=c;r*=a
                if y<=0 and p:
                    v[j].append((0,-Q-1));break
                v[j].append((ceildiv0(Q*r,h),ceildiv0(Q*x,h)))
        C=np.empty((14,F+1),np.int64);G=np.empty((14,2*F+1),np.int64)
        C[0]=Q;G[0]=Q
        for d in range(1,14):
            T=np.asarray(v[d],np.int64)
            # Fill the missing rows for larger d after the first passage through pi.
            if T[-1,0]>0:T=np.vstack((T,np.array([[0,-Q-1]])))
            need(np.all(np.diff(T,axis=0)<=0))
            c=np.minimum(len(T)-1,np.searchsorted(-T[:,0],-np.arange(F+1,dtype=np.int64)*(Q//F)))
            C[d]=np.maximum(-Q,T[c,1]-1)
            if d==1:G[d]=np.arange(-F,F+1)*(Q//F)
            else:
                # ceil(cos*Q)>target certifies cos >= target/Q. A tie need not.
                c=np.maximum(0,np.searchsorted(-T[:,1],-np.arange(-F,F+1,dtype=np.int64)*(Q//F),side='left')-1)
                need(c.min()>=0 and c.max()<len(T)-1)
                G[d]=T[c,0]
        return C,G
    def point0(p):
        u=np.minimum(p,2*P0-p)
        return np.where(p>P0,-1,1)*(P0*P0-u*u),2*P0*u,P0*P0+u*u
    @lru_cache(None)
    def rays0(n):
        need(6<=n<=128 and n%2==0)
        # The float proposals only select integer directions. Their fan is checked below.
        A=[(round(D0*math.cos(j*math.pi/n)),round(D0*math.sin(j*math.pi/n))) for j in range(n)]
        B=A+[(-z,-x)for z,x in A]
        need(all(0<=x<=D0 and abs(z)<=D0 for z,x in A) and A[0]==(D0,0))
        need(all(z*d-x*c>0 for (z,x),(c,d)in zip(B,B[1:]+B[:1])))
        D=np.array(B,np.int64)
        z,x=D.T
        h=upper_sqrt(z*z+x*x)
        need(h.min()>=D0-1 and h.max()<=D0+2)
        return D,z,x,h
    def shape0(par,last):
        path=[last]
        while path[-1]:path.append(par[path[-1]])
        path.reverse()
        ext=[0]*len(path)
        for i in range(len(par)):
            j=i;d=0
            while j not in path:j=par[j];d+=1
            k=path.index(j)
            ext[k]=max(ext[k],d)
        return tuple(ext)
    def labels0(par,last):
        p=[last]
        while p[-1]:p.append(par[p[-1]])
        p.reverse()
        tags=[]
        for i in range(len(par)):
            j=i;d=0
            while j not in p:j=par[j];d+=1
            if d:tags.append((p.index(j),d))
        return tuple(sorted(tags))

    def cover_caps0(row,k,ext,cut,n,bins,detail=0,tags=None,picks=None):
        """row = [lower and upper angle index, radius interval, maximum interval].
        Output supports in units 1/Q for the actual integer rays divided by D.
        """
        Q,F=Q0,F0
        C,G=tables0()
        D,z,x,h=rays0(n)
        a,b,r,s,m,M=row.T
        d=len(ext)-1
        l,_,w=point0(a);u,_,v=point0(b)
        def forward(k,z):return G[k,np.clip(F+ceildiv0(z,Q//F),0,2*F)]
        def inv(k,r,s):return C[k,np.clip(r*F//s,0,F)]
        s=np.minimum(s,forward(k,ceildiv0(l*Q,w)))
        upper=forward(d-k+1,ceildiv0(-u*Q,v))
        M=np.minimum(M,ceildiv0(s*upper,Q))
        r=np.maximum(r,m*Q//np.maximum(1,upper))
        ok=(r<=s)&(m<=M)
        leftwidth=np.max(Q-r[ok],initial=0)
        rightwidth=np.max(s[ok]-m[ok],initial=0)
        if picks is not None:ok&=picks
        live=np.flatnonzero(ok)
        if not len(live):return live,None,None
        a,b,r,s,m,M=[t[ok] for t in (a,b,r,s,m,M)]
        B=len(a);L=2*n
        # Rational centre of the angular interval and lower bound on dot product with it.
        c,j,w=point0((a+b)//2)
        need(np.all(j>0))
        def dotw(y):
            z0,x0,w0=point0(y)
            # Form a safe cosine bound in two stages to keep products in signed int64.
            return ((z0*c+x0*j)//w0-1)*Q//w
        cr=np.maximum(-Q,np.minimum(dotw(a),dotw(b)))
        sr=upper_sqrt(Q*Q-cr*cr)
        def relax(u):
            a=cr[:,None];b=sr[:,None]
            return np.maximum(-Q,np.where(a+u<=0,-Q,(a*u-b*upper_sqrt(Q*Q-u*u))//Q))
        uv=c[:,None]*z+j[:,None]*x
        tv=np.abs(j[:,None]*z-c[:,None]*x)
        ang=(h-1)*Q
        vals=[];side=[]
        vals.append(np.broadcast_to(z*(Q//D0),(B,L)))
        if tags is None:
            rowside=[[v] if v else []for v in ext]
        else:
            rowside=[[v for i,v in tags if i==u]for u in range(len(ext))]
            need(all(max(q,default=0)==v for q,v in zip(rowside,ext)))
        for delta in rowside[0]:
            side.append(np.broadcast_to(ceildiv0(forward(delta+1,ceildiv0(z*Q,np.where(z>=0,h-1,h)))*h,D0),(B,L)))
        def bound(u):
            return u[...,None]*np.where(u[...,None]>=0,h-1,h)
        for i in range(1,d+1):
            if i<k:bl,bh=r,np.full_like(r,Q)
            elif i==k:bl,bh=r,s
            else:bl,bh=m,s
            nb=1 if i==k else max(1,int((int(leftwidth if i<k else rightwidth)*bins+Q-1)//Q))
            scale=np.arange(nb+1,dtype=np.int64)
            e=bl[:,None]+(bh-bl)[:,None]*scale//nb
            low=e[:,:nb];high=e[:,1:]
            Z=np.maximum(cut[i],np.maximum(inv(i,low,Q),-ceildiv0(M[:,None]*Q,low)))
            Y=-inv(d-i+1,m[:,None],high)
            if i==k:t=cr[:,None]
            elif i<k:t=relax(inv(k-i,r[:,None],high))
            else:t=relax(inv(i-k,low,s[:,None]))
            A=upper_sqrt(Q*Q-Z*Z);E=upper_sqrt(Q*Q-Y*Y);J=upper_sqrt(Q*Q-t*t)
            good=(Z<=Y)
            p0=c[:,None]*Q;s0=w[:,None]
            good&=(p0>=Z*s0)|((c[:,None]*Z+j[:,None]*A)>=t*s0)
            good&=(p0<=Y*s0)|((c[:,None]*Y+j[:,None]*E)>=t*s0)
            if not np.any(good):return live[:0],None,None
            # The maximum on a spherical cap is either at the aligned point or on its rim.
            # Solve separately for the two axial bounds and for the intermediate normal.
            flat=np.nonzero(good)
            t1=flat[0];flatneed=good.any(axis=1);begin=np.cumsum(good.sum(1))-good.sum(1)
            Z,Y,A,E,J,t,low,high=[col[flat][:,None] for col in (Z,Y,A,E,J,t,low,high)]
            val=np.where(z*Q<bound(Z[:,0]),Z*z+A*abs(x),h*Q)
            val=np.where(-z*Q<bound(-Y[:,0]),np.minimum(val,Y*z+E*abs(x)),val)
            U=uv[t1];V=tv[t1];den=w[t1,None]
            cap=ceildiv0(U*t+V*J,den)
            val=np.where(U*Q<bound(t[:,0])*den,np.minimum(val,cap),val)
            # Two simultaneous plane bounds in directions pointing away from the anchor.
            jj=j[t1,None];cc=c[t1,None]
            Fz=jj*z-cc*x
            val=np.where(x<0,np.minimum(val,ceildiv0(np.maximum(Fz*Z,Fz*Y)+x*den*t,jj)),val)
            def reduce(v0):
                out=np.full((B,L),-3*Q,np.int64)
                out[flatneed]=np.maximum.reduceat(v0,begin[flatneed],axis=0)
                return out
            v0=ceildiv0(val*np.where(val<0,low,high),Q*D0)
            vals.append(reduce(v0))
            if ext[i]:
                # Reachable projection from each admissible parent radius bin.
                cs=ceildiv0(val,np.where(val>=0,h-1,h))
                for delta in rowside[i]:
                    out=forward(delta+1,cs)
                    side.append(reduce(ceildiv0(out*h*high,Q*D0)))
        V=np.stack(vals,axis=1)
        if tags is not None and side:
            V=np.concatenate((V,np.stack(side,axis=1)),axis=1)
        H=np.max(np.stack(vals+side,axis=1),axis=1)
        # A common maximum M of the negative axial coordinate bounds each label
        # simultaneously. Use all supporting rays to propagate the same bound.
        H[:,n]=np.minimum(H[:,n],M)
        if tags is not None:V[:,:,n]=np.minimum(V[:,:,n],M[:,None])
        for cols in (np.arange(1,n),np.arange(2*n-1,n,-1)):
            absx=np.abs(x[cols])
            a=ceildiv0(H[:,cols]*D0+M[:,None]*z[cols],absx)
            a=np.minimum.accumulate(a,axis=1)
            H[:,cols]=np.minimum(H[:,cols],ceildiv0(a*absx-M[:,None]*z[cols],D0))
            if tags is not None:
                a=ceildiv0(V[:,:,cols]*D0+M[:,None,None]*z[cols],absx)
                a=np.minimum.accumulate(a,axis=2)
                V[:,:,cols]=np.minimum(V[:,:,cols],ceildiv0(a*absx-M[:,None,None]*z[cols],D0))
        if not detail:H=np.minimum(H,3*np.roll(H,n,axis=1))
        alive=np.min(np.max(V,axis=2),axis=1)>-2*Q
        O=np.maximum.reduce(side) if side and tags is None else np.zeros_like(H)
        return live[alive],(V[alive],O[alive]),H[alive]

    def cover_sharp(row,k,ext,cut,n,bins,detail=0,tags=None,picks=None):
        """row = [lower and upper angle index, radius interval, maximum interval].
        Output supports in units 1/Q for the actual integer rays divided by D.
        """
        Q,F=Q0,F0
        C,G=tables0()
        D,z,x,h=rays0(n)
        a,b,r,s,m,M=row.T
        d=len(ext)-1
        l,_,w=point0(a);u,_,v=point0(b)
        def forward(k,z):return G[k,np.clip(F+ceildiv0(z,Q//F),0,2*F)]
        def inv(k,r,s):return C[k,np.clip(r*F//s,0,F)]
        s=np.minimum(s,forward(k,ceildiv0(l*Q,w)))
        upper=forward(d-k+1,ceildiv0(-u*Q,v))
        M=np.minimum(M,ceildiv0(s*upper,Q))
        r=np.maximum(r,m*Q//np.maximum(1,upper))
        ok=(r<=s)&(m<=M)
        leftwidth=np.max(Q-r[ok],initial=0)
        rightwidth=np.max(s[ok]-m[ok],initial=0)
        if picks is not None:ok&=picks
        live=np.flatnonzero(ok)
        if not len(live):return live,None,None
        a,b,r,s,m,M=[t[ok] for t in (a,b,r,s,m,M)]
        B=len(a);L=2*n
        # Rational centre of the angular interval and lower bound on dot product with it.
        c,j,w=point0((a+b)//2)
        need(np.all(j>0))
        def dotw(y):
            z0,x0,w0=point0(y)
            # Form a safe cosine bound in two stages to keep products in signed int64.
            return ((z0*c+x0*j)//w0-1)*Q//w
        cr=np.maximum(-Q,np.minimum(dotw(a),dotw(b)))
        sr=upper_sqrt(Q*Q-cr*cr)
        def relax(u):
            a=cr[:,None];b=sr[:,None]
            return np.maximum(-Q,np.where(a+u<=0,-Q,(a*u-b*upper_sqrt(Q*Q-u*u))//Q))
        uv=c[:,None]*z+j[:,None]*x
        tv=np.abs(j[:,None]*z-c[:,None]*x)
        ang=(h-1)*Q
        vals=[];side=[]
        vals.append(np.broadcast_to(z*(Q//D0),(B,L)))
        if tags is None:
            rowside=[[v] if v else []for v in ext]
        else:
            rowside=[[v for i,v in tags if i==u]for u in range(len(ext))]
            need(all(max(q,default=0)==v for q,v in zip(rowside,ext)))
        for delta in rowside[0]:
            side.append(np.broadcast_to(ceildiv0(forward(delta+1,ceildiv0(z*Q,np.where(z>=0,h-1,h)))*h,D0),(B,L)))
        def bound(u):
            return u[...,None]*np.where(u[...,None]>=0,h-1,h)
        next_upper=None
        for i in range(1,d+1):
            if i<k:bl,bh=r,np.full_like(r,Q)
            elif i==k:bl,bh=r,s
            else:bl,bh=m,s
            nb=1 if i==k else max(1,int((int(leftwidth if i<k else rightwidth)*bins+Q-1)//Q))
            scale=np.arange(nb+1,dtype=np.int64)
            e=bl[:,None]+(bh-bl)[:,None]*scale//nb
            low=e[:,:nb];high=e[:,1:]
            Z=np.maximum(cut[i],np.maximum(inv(i,low,Q),-ceildiv0(M[:,None]*Q,low)))
            Y=-inv(d-i+1,m[:,None],high)
            if i==k:t=cr[:,None]
            elif i<k:t=relax(inv(k-i,r[:,None],high))
            else:t=relax(inv(i-k,low,s[:,None]))
            # Exact projection of the anchor cap on the axial coordinate.
            # When a pole is feasible it gives the endpoint; otherwise use the rim.
            J=upper_sqrt(Q*Q-t*t)
            cc=c[:,None];jj=j[:,None];ww=w[:,None]
            Z=np.maximum(Z,np.where(-cc*Q>=t*ww,-Q,(cc*t-jj*J)//ww))
            Y=np.minimum(Y,np.where(cc*Q>=t*ww,Q,ceildiv0(cc*t+jj*J,ww)))
            need(np.all((-Q<=Z)&(Z<=Q)&(-Q<=Y)&(Y<=Q)))
            A=upper_sqrt(Q*Q-Z*Z);E=upper_sqrt(Q*Q-Y*Y)
            good=(Z<=Y)
            if not np.any(good):return live[:0],None,None
            # The maximum on a spherical cap is either at the aligned point or on its rim.
            # Solve separately for the two axial bounds and for the intermediate normal.
            flat=np.nonzero(good)
            t1=flat[0];flatneed=good.any(axis=1);begin=np.cumsum(good.sum(1))-good.sum(1)
            Z,Y,A,E,J,t,low,high=[col[flat][:,None] for col in (Z,Y,A,E,J,t,low,high)]
            val=np.where(z*Q<bound(Z[:,0]),Z*z+A*abs(x),h*Q)
            val=np.where(-z*Q<bound(-Y[:,0]),np.minimum(val,Y*z+E*abs(x)),val)
            U=uv[t1];V=tv[t1];den=w[t1,None]
            cap=ceildiv0(U*t+V*J,den)
            val=np.where(U*Q<bound(t[:,0])*den,np.minimum(val,cap),val)
            # Two simultaneous plane bounds in directions pointing away from the anchor.
            jj=j[t1,None];cc=c[t1,None]
            Fz=jj*z-cc*x
            val=np.where(x<0,np.minimum(val,ceildiv0(np.maximum(Fz*Z,Fz*Y)+x*den*t,jj)),val)
            def reduce(v0):
                out=np.full((B,L),-3*Q,np.int64)
                out[flatneed]=np.maximum.reduceat(v0,begin[flatneed],axis=0)
                return out
            v0=ceildiv0(val*np.where(val<0,low,high),Q*D0)
            cur=reduce(v0)
            if next_upper is not None:cur=np.minimum(cur,next_upper)
            vals.append(cur)
            # One more step lies in the ball on the previous position as diameter.
            # Compute the support using the same parent radius bin.
            if i<d or ext[i]:
                next_upper=reduce(ceildiv0(high*np.maximum(0,val+Q*h),2*Q*D0))
                if ext[i]:
                    cs=ceildiv0(val,np.where(val>=0,h-1,h))
                    for delta in rowside[i]:
                        if delta==1:side.append(next_upper)
                        else:
                            out=forward(delta+1,cs)
                            side.append(reduce(ceildiv0(out*h*high,Q*D0)))
        V=np.stack(vals,axis=1)
        if tags is not None and side:
            V=np.concatenate((V,np.stack(side,axis=1)),axis=1)
        H=np.max(np.stack(vals+side,axis=1),axis=1)
        # A common maximum M of the negative axial coordinate bounds each label
        # simultaneously. Use all supporting rays to propagate the same bound.
        H[:,n]=np.minimum(H[:,n],M)
        if tags is not None:V[:,:,n]=np.minimum(V[:,:,n],M[:,None])
        for cols in (np.arange(1,n),np.arange(2*n-1,n,-1)):
            absx=np.abs(x[cols])
            a=ceildiv0(H[:,cols]*D0+M[:,None]*z[cols],absx)
            a=np.minimum.accumulate(a,axis=1)
            H[:,cols]=np.minimum(H[:,cols],ceildiv0(a*absx-M[:,None]*z[cols],D0))
            if tags is not None:
                a=ceildiv0(V[:,:,cols]*D0+M[:,None,None]*z[cols],absx)
                a=np.minimum.accumulate(a,axis=2)
                V[:,:,cols]=np.minimum(V[:,:,cols],ceildiv0(a*absx-M[:,None,None]*z[cols],D0))
        if not detail:H=np.minimum(H,3*np.roll(H,n,axis=1))
        alive=np.min(np.max(V,axis=2),axis=1)>-2*Q
        if not detail and tags is not None:
            need(V.shape[1]==13)
            V=np.minimum(V,H[:,None,:])
            for spacing in (n//4,n//8):
                # The square-slack bound forces individual supports if the other
                # twelve labels cannot supply three sufficiently large projections.
                Y=np.maximum(0,V)
                y4,a,b,c1=np.partition(Y,[9,10,11,12],axis=1)[:,-4:,:].transpose(1,0,2)
                s3=a+b+c1
                L0=-np.roll(V.min(axis=1),n,axis=1)
                H=np.minimum(H,np.roll(s3,n,axis=1))
                need3=L0[:,None,:]>s3[:,None,:]-np.maximum(0,Y-y4[:,None,:])
                # Removing a largest pair member lets the third largest take its place.
                W=(L0-b-c1)[:,None,:]+np.maximum(0,Y-a[:,None,:])
                V=np.minimum(V,np.roll(np.where(need3,-W,2*Q),n,axis=2))
                V=np.maximum(-2*Q,np.minimum(V,H[:,None,:]))
                # Interpolate arbitrary rationally spaced directions by their neighbours.
                lo=np.roll(D,spacing,axis=0);hi=np.roll(D,-spacing,axis=0)
                det0=lo[:,0]*hi[:,1]-lo[:,1]*hi[:,0]
                alpha=z*hi[:,1]-x*hi[:,0];beta=lo[:,0]*x-lo[:,1]*z
                need(np.all((det0>0)&(alpha>0)&(beta>0)))
                V=np.minimum(V,ceildiv0(alpha*np.roll(V,spacing,axis=2)+beta*np.roll(V,-spacing,axis=2),det0))
                H=np.minimum(H,V.max(axis=1))
        # Each support must dominate its opposite lower bound.
        # This includes the upper bounds after the forced-three update.
        if tags is not None:
            alive &= np.all(V+np.roll(V,n,axis=2)>=0,axis=(1,2))
        O=np.maximum.reduce(side) if side and tags is None else np.zeros_like(H)
        return live[alive],(V[alive],O[alive]),H[alive]

    @lru_cache(None)
    def kernel0(n):
        D,*_=rays0(n)
        z,x=D.T
        J=np.roll(x,-1)*z-np.roll(z,-1)*x
        A=z[:,None]*x-x[:,None]*z
        return J,A

    def joint0(H,V,O,n,t,neg,pos,N):
        # All quantities here are Python integers. The tilt was merely a proposal.
        D,_,_,_=rays0(n)
        rays=D.tolist();A=kernel0(n)[1][t].tolist();J=kernel0(n)[0].tolist()
        a=np.concatenate((V,O[None,:]),axis=0)
        own=np.argmax(a,axis=0)
        runner=np.partition(a,-2,axis=0)[-2,:]
        weights=[0]*(2*n)
        for i in range(t,t+n):
            x=i%(2*n);y=(i+1)%(2*n);u=(x+n)%(2*n);v=(y+n)%(2*n)
            p=int(H[u]);q=int(H[v]);z=A[x]*q;w=A[y]*p
            den=4*(p*q)**3
            m=J[x]<<45
            weights[u]+=m*(3*z*z+2*z*w+w*w)//(den*p)
            weights[v]+=m*(z*z+2*z*w+3*w*w)//(den*q)
        groups={}
        for i in range(t+n,t+2*n):
            u=i%(2*n);q=int(own[u])
            if q<len(V) and runner[u]<H[u] and weights[u]>0:
                groups.setdefault(q,[]).append(u)
        loss=0
        for j,cells in groups.items():
            if len(cells)<=1:continue
            force=sum((int(H[t])-int(runner[t]))*weights[t] for t in cells)
            if force*10**5<neg:continue
            U=np.minimum(V[j],H).tolist()
            gain=0
            for u,i in enumerate(cells):
                z=x=b=0;r=i
                for l in cells[u:]:
                    a=weights[l];z+=a*rays[l][0];x+=a*rays[l][1];b+=a*int(runner[l])
                    # Positive combinations of consecutive rays never move backwards.
                    for _ in range(2*n):
                        h=(r+1)%(2*n)
                        alpha=z*rays[h][1]-x*rays[h][0]
                        if alpha>=0:break
                        r=h
                    beta=x*rays[r][0]-z*rays[r][1]
                    need(alpha>=0 and beta>=0)
                    gain=max(gain,ceildiv0(alpha*U[r]+beta*U[h],J[r])-b)
            loss+=max(0,force-gain)
        return loss>=neg+N or neg*(neg+N)**4>8*pos*(neg+N-loss)**4

    def reject0(H,facets,n,t):
        if H is None or not len(H):return np.array([],bool)
        V,O=facets
        # Opposite support dominates one third of every forced value.
        L=np.concatenate((-np.roll(V,n,axis=2),(-V)//3),axis=1)
        L=np.maximum(L,0)
        B=np.roll(L,-1,axis=2)
        I=np.argmax(L*B,axis=1)[:,None,:]
        U=np.take_along_axis(L,I,axis=1)[:,0,:]
        W=np.take_along_axis(B,I,axis=1)[:,0,:]
        raw=np.concatenate((-np.roll(V,n,axis=2),(-V)//3),axis=1)
        next_raw=np.roll(raw,-1,axis=2)
        pick=raw.argmax(axis=1)[:,None,:]
        A1=np.max(raw,axis=1)
        B1=np.take_along_axis(next_raw,pick,axis=1)[:,0,:]
        A2=np.take_along_axis(raw,np.roll(pick,-1,axis=2),axis=1)[:,0,:]
        B2=np.roll(A1,-1,axis=1)
        v=A1-A2;u=B2-B1
        cross=A1*B2-A2*B1
        pair=(u>0)&(v>0)&(A1>0)&(B2>0)&(cross>0)
        bad=np.any((H<=0)|(A1>H),axis=1)
        check=(~bad)&np.all((U*W>0)|pair,axis=1)
        J,A=kernel0(n)
        for k in np.flatnonzero(check):
            neg=pos=0;a0=int(t[k])
            for i in range(a0,a0+n):
                b=i%(2*n);c=(i+1)%(2*n)
                m=(b+n)%(2*n);q=(c+n)%(2*n)
                f=int(A[a0,b]);g=int(A[a0,c]);factor=int(J[b])<<45
                def eval0(a,e,f=f,g=g,det=factor):
                    a=int(a);e=int(e)
                    u=f*e;v=g*a
                    return det*(u*u+u*v+v*v)//(a*e)**3
                if pair[k,b]:
                    s1=int(u[k,b]);s2=int(v[k,b]);y=int(cross[k,b])
                    w=s1*f+s2*g
                    val=2+eval0(A1[k,b],y,f,w,s2*factor)+eval0(y,B2[k,b],w,g,s1*factor)
                else:val=1+eval0(U[k,b],W[k,b])
                neg+=eval0(H[k,m],H[k,q]);pos+=val
            if neg>8*pos or joint0(H[k],V[k],O[k],n,a0,neg,pos,n):bad[k]=True
        return bad

    def frame0(lo):
        # Return an inclusive right end of the range where cosine >= lo.
        l,u=0,2*P0
        while l+1<u:
            m=(l+u)//2
            a,_,b=point0(np.int64(m))
            if a*Q0>=b*lo:l=m
            else:u=m
        return int(l)


    """Tree-profile matching, chain implications, and selection of proofs."""
    def id_ext0(ext):
        return ''.join('0123456789ABC'[q]for q in ext)
    def id_label0(tags,d):
        return str(d)+'_'+''.join('%X%X'%ij for ij in tags)
    def parts0(name):
        if '_' not in name:
            ext=tuple(int(x,16)for x in name)
            return len(ext)-1,ext,None
        d,z=name.split('_');d=int(d)
        need(4<=d<=12 and len(z)%2==0)
        tags=tuple((int(a,16),int(b,16))for a,b in zip(z[::2],z[1::2]))
        need(all(0<=i<=d and 1<=j<=12 for i,j in tags))
        return d,tuple(max((v for a,v in tags if a==i),default=0)for i in range(d+1)),tags
    @lru_cache(None)
    def dominates0(a,b):
        # A proof for type a applies to type b. For the unlabelled envelope
        # a chain may be prolonged by copies of its last point.
        d,U,T=parts0(a);h,V,P=parts0(b)
        if d<h:return False
        if T is None:
            return all(not x or max(U[i]+i for i in range(t+1))>=t+x for t,x in enumerate(V))
        if P is None or len(P)>len(T):return False
        opts=[[k for k,(i,j)in enumerate(T)if i<=l and i+j>=l+r]for l,r in P]
        opts.sort(key=len)
        def fit(i,mask):
            if i==len(opts):return True
            return any(fit(i+1,mask|(1<<a))for a in opts[i]if not (mask>>a)&1)
        return fit(0,0)
    @lru_cache(None)
    def rooted0(n):
        z=[]
        def f(t,l,s):
            if not s:z.append(t);return
            for j in range(l,s+1):
                for q in rooted0(j):
                    if t and j==l and q<t[-1]:continue
                    f(t+(q,),j,s-j)
        f((),1,n-1)
        return tuple(sorted(z))
    def parents0(index):
        tree=rooted0(13)[index];p=[-1]
        def f(q,i):
            for v in q:
                j=len(p);p.append(i);f(v,j)
        f(tree,0)
        return p
    def marks0(index):
        p=parents0(index)
        near=[]
        for i in range(1,13):
            d=len(shape0(p,i))-1
            if d>=4:near.append(id_label0(labels0(p,i),d))
        return tuple(near)
    def plans0(t):
        plans=[
            [(12,13,0)]*6+[(18,21,0)]*4+[(26,40,0)]*3,
            [(12,13,0)]*6+[(18,21,0)]*4+[(28,40,0)]*3+[(42,77,0)]*4,
            [(12,12,0)]*6+[(18,20,0)]*4+[(28,42,1)]*3+[(40,72,2)]*4+[(64,125,2)]*3,
            [(12,13,0)]*4+[(16,22,0)]*4+[(24,36,0)]*4+[(32,52,0)]*2,
            [(12,13,0)]*4+[(18,25,0)]*4+[(26,42,0)]*3+[(38,66,0)]*3+[(52,90,0)]*3,
            [(12,13,0)]*4+[(18,25,0)]*4+[(26,42,1)]*3+[(38,66,2)]*3+[(52,90,3)]*3+[(70,136,3)]*3]
        return plans[t]


    @lru_cache(None)
    def common0(n,sign):
        # The common vertex 4 has depth three. Its children are 5,6.
        Q=Q0
        _,z,x,h=rays0(n)
        t=np.arange(385,dtype=np.int64)[:,None]*Q//384
        a,b=t[:-1],t[1:]
        c=tables0()[0][3,a//(Q//F0)]
        p=z*np.where(z<0,c,Q)
        A=ceildiv0(p*np.where(p<0,a,b),Q*D0)
        B=ceildiv0(b*(p+Q*h),2*Q*D0)
        A,B=(np.where(sign*x<=0,w.max(0),2*Q)for w in (A,B))
        return np.stack((A,B,B))
    def together0(H,V,n,idx):
        for s,t in ((-1,(idx-256)//256),(1,idx%256)):
            need(np.all((t>=0)&(t<2*n)))
            W=V.copy()
            W[:,10:]=np.minimum(W[:,10:],common0(n,s))
            U=np.minimum(H,W.max(1))
            keep=np.all(W+np.roll(W,n,axis=2)>=0,axis=(1,2))
            need(np.all(reject0(U[keep],(W[keep],np.zeros_like(U[keep])),n,t[keep])))
    def extra0(encoded,term):
        import base64,zlib,struct
        buf=zlib.decompress(base64.b85decode(encoded))
        i=count=nodes=paired=0
        done=set()
        plan=[(12,15,0)]*5+[(22,30,1)]*4+[(32,50,1)]*4+[(48,84,2)]*4+[(66,110,2)]*2+[(82,160,2)]*3
        while i<len(buf):
            j,m,rows=struct.unpack_from('>HBB',buf,i);i+=4
            p=parents0(j)
            need(1<=m<=12)
            ext=shape0(p,m);d=len(ext)-1
            tags=labels0(p,m)
            need(4<=d<=12 and len(tags)+d==12)
            pair=j==4349 and m==12
            if pair:
                need(p==[-1,0,0,2,3,4,4,2,7,8,9,10,11] and d==7)
                need(tags==((0,1),(1,1),(1,2),(1,3),(1,3)))
            cut=[Q0,Q0//3]+[-Q0]*(d-1)
            for _ in range(rows):
                k,w,size=struct.unpack_from('>BHH',buf,i);i+=5
                target=w*Q0//1000
                need(2<=k<=d and w<=1001 and cut[k]<target and max(cut)<=Q0)
                tape=[];end=i+size
                while i<end:
                    t=buf[i];i+=1
                    if t==255:
                        need(pair)
                        t=256+256*buf[i]+buf[i+1];i+=2;paired+=1
                    tape.append(t)
                need(i==end)
                nodes+=fast_row0(ext,cut,k,target,plan,tags,tape,cover_sharp,pair)
                cut[k]=target
            need(max(cut)>Q0)
            count+=1
            if pair:done.add(m)
            else:term.add(id_label0(tags,d))
        p=parents0(4349)
        for t in range(1,13):
            d=len(shape0(p,t))-1
            if d>=4 and t not in done:need(any(dominates0(f,id_label0(labels0(p,t),d)) for f in term))
        print("Extra marked proofs, boxes, signed pairs:",count,nodes,paired,flush=True)
        return nodes
    def fast_row0(ext,cut,k,want,plan,tags,stream,oracle=cover_caps0,paired=False):
        """Check all terminal rectangles; the tape only chooses splits and rational test lines."""
        Q,F=Q0,F0
        d=len(ext)-1
        G=tables0()[1]
        aa=frame0(want) if want<=Q else 0
        bb=min(2*P0,frame0(cut[k])+1)
        work=[(aa,bb,Q//3,Q,Q//3,int(G[d+1,0]))]
        pos=0
        for level,(n,bins,mode) in enumerate(plan):
            left=[]
            need(pos+len(work)<=len(stream))
            size=max(1,min(250,300000//(n*2*bins)))
            for q in range(0,len(work),size):
                part=work[q:q+size]
                idx=np.array(list(stream[pos+q:pos+q+len(part)]),np.int64)
                if not np.any(idx):continue
                live,V,H=oracle(np.array(part,np.int64),k,ext,cut,n,bins,tags=tags,picks=(idx!=0))
                if len(live):
                    z=idx[live]
                    if paired:
                        a=z>=256
                        if a.any():together0(H[a],V[0][a],n,z[a])
                        H,V,z=H[~a],(V[0][~a],V[1][~a]),z[~a]
                    need(np.all((z>=1)&(z<=2*n)))
                    need(np.all(reject0(H,V,n,z-1)))
            for row in work:
                t=stream[pos];pos+=1
                if t:
                    need(t==254 or 1<=t<=2*n or paired and t>=256)
                    continue
                a,b,r,s,m,h=row
                def abscissa(j):
                    g=min(j,2*P0-j)
                    return (P0**2-g*g)*(1 if j<=P0 else -1),P0**2+g*g
                z,g=abscissa(a)
                s=min(s,int(G[k,F+min(F,ceildiv0(z*F,g))]))
                z,g=abscissa(b)
                f=int(G[d-k+1,F+min(F,ceildiv0(-z*F,g))])
                need(f>0)
                h=min(h,ceildiv0(s*f,Q))
                r=max(r,m*Q//f)
                need(h>=m and s>=r)
                da=(b-a)*Q*3//(P0*2) if b-a>1 else 0
                dr=(s-r)*3;dm=(h-m)*mode
                if da>=max(dr,dm) and da>0:
                    u=(a+b)//2
                    left.extend([(a,u,r,s,m,h),(u,b,r,s,m,h)])
                elif dr>=dm and s-r>=2:
                    u=(s+r)//2
                    left.extend([(a,b,r,u,m,h),(a,b,u,s,m,h)])
                else:
                    need(h-m>=2)
                    u=(m+h)//2
                    left.extend([(a,b,r,s,m,u),(a,b,r,s,u,h)])
            work=left
            if not work:break
        need(not work and pos==len(stream))
        return pos

    def depth4():
        from fractions import Fraction as R
        from math import isqrt
        Q,F=Q0,F0
        cd=ceildiv0
        def cap(j,x):
            return np.maximum(0,tables()[1][j,np.clip(F+cd(x,Q//F),0,2*F)])
        tables=tables0
        def invcap(j,x):
            return tables()[0][j,np.clip(x,0,F)]
        def root(t):
            x=np.sqrt(t).astype(np.int64)
            need(np.all((x>=0)&(x*x<=t)&((x+1)*(x+1)>t)))
            return x
        def proj(j,a,n):
            return cd(n*cap(j,cd(a*Q,np.where(a>=0,n-1,n))),Q)
        def square(l,h):
            return np.where(l*h<=0,0,np.minimum(l*l,h*h))
        def arcs(N=1024):
            p=np.arange(-N,N+1,dtype=np.int64)*Q//N
            l,h=p[:-1],p[1:];x=1+root(Q*Q-square(l,h))
            return l,h,x
        def exact(z):return R(int(z),Q)
        def primaryband(low,lam,sig,norm,X):
            l,h,x=arcs(2048); best=[];west=[]
            for j in (1,2,3,4):
                r=cap(j,h); mask=r*cap(5-j,-l)>=low*Q
                if not np.any(mask):return None,None
                P=x[mask]-lam*l[mask]//Q
                Y=proj(X[j-1]+1,P,norm[0])
                best.append(int(cd(r[mask]*Y,Q).max()))
                west.append(cd(norm*int(r[mask].max()),Q))
            return best,west
        def primary(c,d,lam,sig,norm,X,west):
            q=isqrt(Q*Q-d*d)
            p=-q+np.maximum((lam-sig)*c,(lam-sig)*d)//Q+1
            v=lam-sig
            for j in range(4):
                v=np.maximum(v,np.minimum(west[j],cd(d*proj(X[j]+j+1,p,norm),Q)))
            return v
        def fan(group,lam,sig,grid,N=1024):
            H,D,cat=group
            need(lam>0 and max(sig)<=3*Q and sig[0]==0 and max(grid)<=Q)
            norm=1+root(Q*Q+(lam-sig)**2)
            S=int(norm[0])
            if H==0:return norm,[0,0],np.zeros((1,len(sig)),np.int64)
            east=int(proj(H+1,-np.int64(lam),S))
            p=grid[(grid>Q*9//16)&(grid<east)]
            P=np.r_[0,p,east]
            # The first column needs only an unconditional upper bound.
            A=np.zeros((len(P)-1,len(sig)),np.int64)
            A[0]=proj(H+1,lam-sig,norm)
            L,Z,X=arcs(N)
            for k,r,s in cat:
                if k==0:
                    val=proj(r+1,lam-sig,norm)
                    A[1:]=np.maximum(A[1:],(p[:,None]<=proj(s+1,-np.int64(lam),S))*val)
                    continue
                t=cap(k,Z)
                u=X-lam*L//Q
                maxeast=cd(t*proj(s+1,u,S),Q)
                a,b=np.nonzero(p[:,None]<=maxeast)
                if not len(a):continue
                need(np.all(t[b]>0))
                c=invcap(s+1,p[a]*F*Q//(t[b]*S))
                wp=np.maximum(-X[b]-cd(lam*Z[b],Q),c*np.where(c>=0,S-1,S)//Q)
                for j in range(len(sig)):
                    v=cd(t[b]*proj(r+1,-wp-sig[j]*L[b]//Q,norm[j]),Q)
                    np.maximum.at(A[:,j],1+a,v)
            # A monotone majorant simplifies adaptive branch selection.
            return norm,P,np.maximum.accumulate(A[::-1],axis=0)[::-1]
        def quad(a,b,c,l,r):
            if min((a*l+b)*l+c,(a*r+b)*r+c)<=0:return False
            return a<=0 or not 2*a*l < -b < 2*a*r or 4*a*c>b*b
        def proof(A,B,C,D,X,Y,low,high,sig,V,stats):
            L=-R(Q,int(X));U=R(Q,int(Y));h=U-L
            if not 0<A*D-C*B:return False
            s=(C-A)/(A*D-C*B)
            if not 0<s<U:return False
            if 1+B*s<=0:return False
            l=s-L;r=U-s
            if not B<0<D:return False
            fl=A/(1+B*L);fr=C/(1+D*U)
            if not (1<=fl<R(4,3) and 1<=fr<R(4,3)):return False
            y=A/(1+B*s)
            u=-B*l/(1+B*s);v=D*r/(1+D*s)
            p=y**3*(R(3,2)*y-2);q=y**3*(y-2)
            g=l*l*(p+q*u)/(1+u)**2;h1=r*r*(p+q*v)/(1+v)**2
            z=(r*g+l*h1)/h
            sides=[(l,u,(g-z)*u*u-l*l*q*u,-g-2*z*u),(r,v,(h1-z)*v*v-r*r*q*v,-h1-2*z*v)]
            if all(quad(a,b,-z,0,1) for _,_,a,b in sides):
                stats[0]+=1
                return True
            eta=fl**3*(4-3*fl)
            for j in range(1,len(sig)):
                t=int(sig[j])
                w=max(int(V[j]),cd(t*high,Q))
                pa=R(t*low,w*Q)
                b0=R(Q,w)+(1-pa)*L
                if b0<=0:continue
                b1=b0/(b0+h)
                factor=eta*pa**2*b1
                def good(side,left,a,b,c,d,lo,hi,depth):
                    # A rational lower bound on the positive correction over this cell.
                    x=a*(1-lo) if left else l+a*hi
                    w0=b0/(b0+x)
                    gain=factor*w0*(3-w0-b1)/2
                    # Remaining coefficient a*(h-a+a*t)*(1+b*t)^2 is increasing.
                    bump=gain*a*(h-a+a*lo)*(1+b*lo)**2
                    if quad(c,d,bump-z,lo,hi):return True
                    if not depth:return False
                    mid=(lo+hi)/2
                    return good(side,left,a,b,c,d,lo,mid,depth-1) and good(side,left,a,b,c,d,mid,hi,depth-1)
                if all(good(i,not i,*s,R(0),R(1),5)for i,s in enumerate(sides)):
                    stats[j]+=1
                    return True
            return False

        def verifygroup(group,lam=11264,N=1024,nu=256,nc=8192):
            sig=np.array([0,Q,3*Q//2,2*Q,5*Q//4,3*Q//4,7*Q//4,9*Q//4,Q//2,5*Q//2,3*Q],np.int64)
            norm,P,A=fan(group,lam,sig,np.arange(nu)*Q//nu,N)
            need(0<lam<Q//4 and Q%nc==0)
            stats=[0]*len(sig)
            calls=0
            grid=[Q//3]+[Q*i//1000 for i in (337,341,344)]+[Q]
            @lru_cache(None)
            def bands(low):return primaryband(low,lam,sig,norm,group[1])
            for low,high in zip(grid,grid[1:]):
                def walk(c,d,i,j,blo,bhi):
                    low,high=blo,bhi
                    nonlocal calls
                    f=int(cap(4,-np.int64(c)))
                    top=min(high,cd(d*f,Q))
                    if top<low:return True
                    U,U4=bands(low)
                    if U is None:return True
                    calls+=1
                    need(f>=0)
                    can=False
                    if d<Q and c>Q//3:
                        u=primary(c,d,lam,sig,norm,group[1],U4)
                        V=np.maximum(A[i],u)
                        V[0]=max(V[0],lam)
                        upx=1+isqrt(Q*Q-c*c)-lam*c//Q
                        bound=[min(u0,cd(d*int(proj(k+1+group[1][k],np.int64(upx),norm[0])),Q))for k,u0 in enumerate(U)]
                        Y=max(int(P[j]),max(bound))
                        m=exact(top)
                        a=1+m;b=-m*exact(lam)
                        a1=1+R(f,c);b1=exact(low)*(R(isqrt(Q*Q-d*d),d)-exact(lam))
                        can=proof(a,b,a1,b1,V[0],Y,low,top,sig,V,stats)
                    if can:return True
                    if top-low>max(12,(d-c)//4,(P[j]-P[i])//5 if i else 0) and d-c<Q//36:
                        q=(low+top)//2
                        return walk(c,d,i,j,low,q) and walk(c,d,i,j,q,top)
                    if d-c>max(Q//nc,(int(P[j]-P[i]))//3):
                        x=(c+d)//2
                        return walk(c,x,i,j,low,top) and walk(x,d,i,j,low,top)
                    if j-i>1:
                        x=(i+j)//2
                        return walk(c,d,i,x,low,top) and walk(c,d,x,j,low,top)
                    if d-c>Q//nc:
                        x=(c+d)//2
                        return walk(c,x,i,j,low,top) and walk(x,d,i,j,low,top)
                    raise ArithmeticError(("open tilted box",c,d,i,j,low,top))
                need(walk(Q//3,Q,0,len(P)-1,low,high))
            return sum(stats),sum(stats[1:])

        groups=[[(4185,5),(4532,5),(4532,10),(8445,10),(10575,10),(10853,4),(10888,4),(10909,4),(10916,4),(10919,4),(10920,4),(10921,4),(11582,10),(11826,4),(11842,4),(11849,4),(11852,4),(11852,9),(11853,4),(11853,9),(11854,4),(11854,9),(12028,4),(12028,10),(12232,4),(12232,10),(11055,4)],[(10864,4)],[(9435,6),(9435,7),(9521,6),(9522,6),(9523,6),(10805,5),(11055,7),(11806,4),(11806,5)],[(8113,5),(8445,5),(11299,4),(11299,5),(11582,4),(11582,5),(11826,10),(11849,9),(11849,10)],[(10271,5),(10575,5),(11842,10)],[(9313,6)]]
        # (tilt numerator, primary arm lengths, shared first vertex admitted)
        plans=[(12288,(0,0,0,3)),(10240,(0,0,0,0)),(12288,(3,1,8,7)),
               (12800,(1,0,3,2)),(8520,(0,1,0,2)),(8520,(2,0,0,0))]
        closed=set()
        for g,((lam,X),marks) in enumerate(zip(plans,groups)):
            H=0;triples=set()
            for i,m in marks:
                a=parents0(i);stem=[m]
                while stem[-1]:stem.append(a[stem[-1]])
                need(len(stem)==5)
                branches=[]
                for b in range(1,len(a)):
                    w=[b]
                    while w[-1]:w.append(a[w[-1]])
                    j=len(set(w).intersection(stem))-1
                    r=len(w)-1-j
                    if not r:continue
                    if not j or (i==11055 and m==4 and j==1):
                        branches.append(w)
                        H=max(H,len(w)-1)
                    else:need(r<=X[j-1])
                for w in branches:
                    for v in branches:
                        k=len(set(w).intersection(v))-1
                        triples.add((k,len(w)-1-k,len(v)-1-k))
                closed.add((i,m))
            forks=[u for u in triples if not any(all(a<=b for a,b in zip(u,v)) and u!=v for v in triples)]
            n,s=verifygroup((H,X,forks),lam,512)
            print("Tilt family",g+1,"marks",len(marks),"cells",n,"extra apex",s,flush=True)
        need(len(closed)==50)
        return closed

    def capsproof0(data,verbose=False):
        import base64,zlib
        saved={};total=0
        want=data['trees']
        need(len(rooted0(13))==12486 and len(set(want))==len(want))
        G=tables0()[1]
        need(all(3*int(G[i+1,0])<Q0 for i in range(4)))
        for name,k,t,p,code in data['proof']:
            Q=Q0
            d,e,tags=parts0(name)
            need(4<=d<=12 and max(e)<=12 and (tags is None or len(tags)+d==12))
            need(2<=k<=d and -1000<t<=1001)
            cut=[Q,Q//3]+[-Q]*(d-1)
            for h,v in saved.items():
                if dominates0(h,name):
                    for j,w in v.items():
                        if j<=d:cut[j]=max(cut[j],w*Q//1000)
            need(cut[k]<t*Q//1000 and max(cut)<=Q)
            tape=zlib.decompress(base64.b85decode(code))
            total+=fast_row0(e,cut,k,t*Q//1000,plans0(p),tags,tape)
            saved.setdefault(name,{})[k]=t

        # Further implications use only explicitly requested earlier bounds.
        # Check each of these prerequisites before passing it to the verifier.
        for name,k,t,p,prior,code in data['aux']:
            d,e,tags=parts0(name)
            need(4<=d<=12 and max(e)<=12 and (tags is None or len(tags)+d==12))
            need(2<=k<=d and -1000<t<=1001 and len(prior)==d-1)
            cut=[Q,Q//3]
            for j,w in enumerate(prior,2):
                need(-1000<=w<=1000)
                need(w==-1000 or any(dominates0(h,name) and v.get(j,-1000)>=w for h,v in saved.items()))
                cut.append(w*Q//1000)
            need(cut[k]<t*Q//1000)
            tape=zlib.decompress(base64.b85decode(code))
            total+=fast_row0(e,cut,k,t*Q//1000,plans0(p),tags,tape)
            m=saved.setdefault(name,{})
            m[k]=max(t,m.get(k,-1000))
        # Tighter simultaneous constraints on thirteen individual positions.
        sharp_plans=[[(12, 15, 0), (12, 15, 0), (12, 15, 0), (12, 15, 0), (12, 15, 0), (22, 30, 1), (22, 30, 1), (22, 30, 1), (22, 30, 1), (32, 50, 1), (32, 50, 1), (32, 50, 1), (32, 50, 1), (48, 84, 2), (48, 84, 2), (48, 84, 2), (48, 84, 2), (66, 110, 2), (66, 110, 2)], [(12, 18, 0), (12, 18, 0), (12, 18, 0), (12, 18, 0), (24, 32, 1), (24, 32, 1), (24, 32, 1), (24, 32, 1), (24, 32, 1), (40, 70, 2), (40, 70, 2), (40, 70, 2), (40, 70, 2), (58, 124, 3), (58, 124, 3), (58, 124, 3), (58, 124, 3), (84, 170, 3), (84, 170, 3), (84, 170, 3), (84, 170, 3), (108, 222, 4), (108, 222, 4)], [(14, 20, 1), (14, 20, 1), (14, 20, 1), (14, 20, 1), (14, 20, 1), (28, 54, 1), (28, 54, 1), (28, 54, 1), (28, 54, 1), (44, 96, 2), (44, 96, 2), (44, 96, 2), (44, 96, 2), (72, 150, 3), (72, 150, 3), (72, 150, 3), (72, 150, 3), (94, 219, 3), (94, 219, 3), (94, 219, 3), (94, 219, 3), (120, 276, 4), (120, 276, 4), (120, 276, 4), (120, 276, 4)]]
        for name,chain in data['sharp'].items():
            d,e,tags=parts0(name)
            need(4<=d<=12 and tags is not None and len(tags)+d==12)
            cut=[Q,Q//3]+[-Q]*(d-1)
            for k,t,p,cells,code in chain:
                need(2<=k<=d and -1000<t<=1001 and cut[k]<t*Q//1000 and max(cut)<=Q)
                tape=zlib.decompress(base64.b85decode(code))
                v=fast_row0(e,cut,k,t*Q//1000,sharp_plans[p],tags,tape,cover_sharp)
                need(v==cells)
                total+=v
                cut[k]=t*Q//1000
                m=saved.setdefault(name,{})
                m[k]=max(t,m.get(k,-1000))
        terminal={q for q,w in saved.items()if max(w.values())>1000}
        count=0
        for i in want:
            need(0<=i<12486)
            for q in marks0(i):
                need(any(dominates0(f,q)for f in terminal))
                count+=1
        if verbose:print('Independent exclusions:',want,'terminal choices:',count,'boxes:',total)
        def covered(p,t):
            # Independently proved terminal profiles. Available at either tree size.
            d=len(shape0(p,t))-1
            if d<4:return False
            v=id_label0(labels0(p,t),d)
            return any(dominates0(f,v) for f in terminal)
        more=set(terminal)
        total+=extra0('c-rk<J&YyURX#nv-XBA-*ljkkkk+rN5j)m;*;lu^N0#M)0HK|(s@F3klQ^&tvRBjHgFqIt5CVkcak8=y0nr9Tc!dzc8395FEGHmAK!6<ElARD(gw%5H`MKwuTlc;0nc1~Ly!(FY|JJShbMAM3>*fFc*~446{`KGzFwN<AG=ohI@5l81r#=<Gs}&Rp_pes*$JfXem?K?Pd{@O?npM*@ZU_Ir|K^*pUPJu3)Wy%b>+s}`{?b+#|GE%AX<vYJ^;&*05B{Wc*LoS{5+HOl9$%;H(vpv0wz5taXufMaF=dM9bhOMVm8!dY_wE^`A*RDyFCPA>){oY2S@*N8;Z>}VhWE5{(^lGm+kq=jQk#xklklpt{!I(muWkd@?=mxg{<iNr)ib5ko++*KzD`>-e%{BH2titEnHji($&Q?VUdjhgTBl{YrSuBm<y!8q57oun2fBMoJ0ESW`OC-E%3Al@TH|M5r@pz~-c}vgj`Yc{iv{Bnt&1<{8sEcwE9dJ~S}NSoykf%t_=hdFvtM=Ha$CnnFstG2BGHKPYiX4?-#1HHf2uSL^n32`hcA5I55Rd|495n_G5Y?e76h@yFIM1c#h1)YwTkAHg^azniPyEQ8I~sVHje*92U4osvmn}O(X8fG%9*wk&7i!QPH5j-S?Y^rm~}waMmZBy95G$BlM0RIp-rR_hY?&ie%>^cA@#K`^}a3=0j9s2lcfcAj4@@ZQ757|MVB;Vy>s{I@-gblkp_iKVB8ooqXmb?+T==IoJfbiW(xs>o250?kBn5=+jU*#%#My#GYTOPHIb*2oDC)F<VoU5!P1J{N8J2SnF)$#w9hH)M4KJeG*sJvz@59cv%6_GnMa_w_GYOIyr3F_C9%}LL=-WTxcGnf?)z`OC11Nvn|I9$5;wc;zuWeg-<{i_Ygpc!<i|zRtK~{ZmE%U-x0}p@A|NS2na=qCEN}CbarF%NgE^e(HViQMWVY+{{w_$}#5Le8$}P<#xKFpLA32f=lJ`pK^*Y{;JBIvZ`h3H6Z4k>CYZj||c}S)`bE5m6L7o~xp5088K-KCeQaw{Di;fI={VZ26Kc`7=zy0z%A33;n_`}Rm%;rB$r?c5j+`;T&a5MV}muAiQKX<dCLvhs2>lu`EBknfWMktSfzgsI2pyP3E7HF+`cEnc9CDbCk<#X=L3Ef;?&>84XWFV%qvzhB?&b2jHhsnI-C~O&8FTe9r<m29e&)TXyij^7Xc%0_v#IrR7=m7x)!h`so8%~D@&%s*;=wx1GPA9JjL^Mr{P(iSQTnr{>P7zJPSEUghH<NBDj7(f{xG0rJ_{)axkj~5aq`}M0t=9%(P<r{DkH*><;NMFA3KQl&uXKxRWrYV;v;e~kMF^GdzT$g&l+`fzLP#giyxi=G15J!e$2>*utU;FXjM<f5ju6(+y>b6A9v*z<*00@!b2Qu`@{P@sqcj!LEb(Ldtge|G(}hjr>dJBM32w$??fS_RC~{mI-rJ4K49R4k4|9T+Yi1&sSfDGg9S`py7>IC?y}r)U<U!q05rQjOAW=eCW66Ebv~mF<4u+I)*6C{P1(GMj&$J$dYdIT;cX4SPYANp>W5T~Nj?j;M*>{Zj=xD)3=&;S~P@R)0Mn{|Zn07}enww_X_vortdQqLlX$o1B>AC5%R$&6-{m!>xP%c9F`ZYJXl}i}mft5gYgrvJg-_$-9xKE|#q#UJ3t!s=ii0H_p^5w19nwf5~)C#$-wa?u5d$4j1?(sxy)@vy50iJgg{tF6xE&L53WQ58z0&)q>zm9Nu1RRNL`f=^($b}s|X09a~aajPD?<Ybz!;5Xt3CkVy@#!bSRda+J@ekc%y>oOTS3iztJeKM&F7DpliJ%EVo*8i>BC!F{q@dsBrFW}1!sBkp=yZS`z$4uvotN%J_cf#?l>!kt<fFPiA{|27Lu+Z>JlPpN$>Iqz@;?*I4Ho_DS@~WAA2D|?KXTW6FOv`c4_MEZld!d1@EPe@GD7C7@Ok*~$KFL;3_mBh_y~@U;@_(I*t^docKcc}rzgY_KLVe!NT<odqK1w&p6&wV*+u3lp*ORgyE3lm67r*YfKbGd!Ze|>ZKld|al1B`r_E;&eI=ebki3Ud7ZNJ`-3lr^ikG$REO#@QFk@ANZJLHqW5Y77#!w-VV|09XzH?mt*t;(zT=>%O6g9mvxR6lK%8Jks9vPj-Y}%**KaFVtod1z(<~CS}a6Opmz{<&FMgS{+noD_<h!FM4Z8WIspn8>JAj$z26jJ*WSSeZ8-B5<I;LKqdhJr@WUxkmSbLPCqP?arr!)J@9Mp`tQ{i74PN=ec^^Ho}woIjt0XXPK*Up~)Y2SdIi?TIw6ye6J8nsSd?22Wpd83$L|bh(_tWXYAsoWHZOwuq(eX`{B~_I4g;C)A#6+=gxOfmeJh<mU%zf3pwkaIDn7UOm?C$$iQ6$XqwRr&6ts%S@=LB9*6pHI91TSX87f)9CY{>$Wz=08l-yyB_XN7x)ixd2w+87nIDAhq#}Q=c9Qm9exOSDgXO(0rybO%Tnh1q$}{|>C|!`7Yy<$T$sdn!2I}L{EO$!`D&LQUbyFx^;}lKCw7UCxu@WDEr~gFVNL*h9#B=m#bxa}d$qf6R@DzJAKJ2+j3s-m2gwA>b75<X>nB&_g<h3glg})kLNDNRO)C}8Qnb#6%T4Q$kK^-QnCGPB<;+)JUgQVT@<=w9mzrgn$7Rf;Y!OLcze$?y2Bhuz>(81V?>NS#dd%klJdOz--z?w9Th7DlA8Xou_jnvXP(L^B2F&r={Bj<A7T6s9m5(vMug`}EUwPqYs?tS7xd!d=&&)$42S|I{xgrFZ38pq%q!Ox%ZCj&tE_6dEc0pFML*A9y%9%LuKs;@*=nQHcdsV#~7TBpHzOQ6rcc-AtZWo}$dR^uwYs|6Aj&7Q;-2C*F(pKb4kbcMkGM7gjA+7^|a0cXAbL4H@lg<{o6z|FBL%wz~FXp`R969j<m*YggxE-H|GdD^0rpx5uxI8Tb0x7HPrMnUk7#&ooP2(e91I2O8apK}n<yHA?yPPJiCx$0w+3gdJT8Da`9)lY^K?z7k3xkSUDAR-`mXsfIqLtAUL?D)VgvsWDyCyzYpF++abDf&!9%08`aJ5p@#g4?K(q1ODFs0&8{9F^((X{pYDV;gxKFi%;;y?57Qg@?GGCn4N5<E_P5zsYpNfZ0!GbFg~Fl^nX34Ke3a9KNe<03(k-<3IjRh)lyd3BZc(SJQ%-T3aa`8Q=s5T$&c$KRk&O3Bvfn_Fe?M}<x$X-*p>UsxsCP*aM++qxVby!8=T7%heKEz9rAIku%MRGySY(|ym9UY;Lh)(j!b*hRkJqzZOkk;#eYM4bkEDCV3#e$4z!2A(`$L+~>w<~y^z#FQFX+8^`@(v5U_E$(L&xwUz9%giaY0<6agg-D-|_wf$+3pu}9uDGu^<?8JdvD_V=AqA^xz_RseOLRqJTpO9MmRWo(DG}f<Ly3{zFwH8LO#Y{7!#_+;=7XqVFo+>jI>8q#JsC~87TofrM9`KYqY5q~Oo|pJFmv%7KWQ;DiW%)ZGfEA_Q}9Y6v=cAQT$i56%+Mk+7)CquzyecL=Km2)ISWKIRc5WRsEU#6f_~GabKo?Mx#VUhrhhzOrsvAsZ|~;ImA9sAz(mn#Q=SP0<(T_UV>L^8Hj6X}VAv@$_gs8tKb!h96^SZ-Q<)DGxWTkm?W{>>bDr6!NlKi`F^vWOn-t4V3=s$xa8EYqk6SCXFh4S8JuY*~Py%vS#WX+V+<Wsm`wBn2UQf087x$NEZNJi7SD)9fuKeX`3*zz{-}w3WUrhReTmP^_Kd`Fk2cV)KSV5t{C^Q7@!$9g<$TlpX5_slJJ8K88vzh1snDWoc(c0~9p$jOu#@QJvEu{W77c=J+)=`c>&HA)N_0Fu+eqg=jz*;et>x0n@IGHuB&4ZEGim03S8;zf83%sNmtY)+jeH*QUk+-unUzT3(pYNad%&2Y1=h-~{z4<DU)MxSYKoi|K7*cN}x)%!}Z<gCu(|nPnEeHQ~Lut#ZkhV0eWAvtY*|K704W#MR&f-Tkaa}gcGd)N8E9>h;s?v4KuH?67lD^oy(-F3f>1uj)HSDq4G|fHT9F4RTuNnNBub*vBu#|kDc0|CEXtu{ikCVB?Ofa*XXl9gw0NLjZpnUyk*Ts4V9Pgh~<STA%vQd~_WWDZ!r)VlX#fpsu+x9w+qG`z&N%#ceBN}hlCsI7yH?nG2+M}?IVmcTyj}Wr$iMFp;OD(Kh<Y>B&@B%8!lTT1Pt{OD9eF^Q$FuzVfbI@KSGQLi&Q7X9waD6M}0?lfj#l6Vc7MMMTYB`CT>0HB@ahK_B9yO01>2O~fybKQ4E-qey=eJldyaF$v^}?T*)(bQ%&SHC-y<l)58x33dvgv3c!NvK}^$4S*?i_d5xtURI^NguOvU0erSUF&?Z`6Qoi=BhoT{O<l!CLgCei78GDcL&w(RK@1x#!#%w6JOl>(hoM;xbkn^5Zd7Ry_`a`c-M4eD(VY)qLylkJa+p;TkC(wUR9fTVBl8&Q#`z(%NrfAxRc?U6|E=Q(G<s%h8Jcl^OFvpaoJ0TLQaHqk1ua$OtF4IU7|L_F2j`7j}R=Fe6{y3+KH>#?K;xZfWm8qbT!Cqc9?vHi_q*H=E7OR!}f7cUxLDAcul*ovuODgJZeS)aT!rIO+}YHi>hB31#w=kx~mU5YK}+Rcy{7Qw1|uO{0?qE2ooa6wAw*+t{RB(&6*;kSRYn&%7$~92?<j&N;7h{f!lwe&WiIBVzeLeELoLKR*}BWI6bWCcF*(jZ|f@!7E~E()~B0X#hU;{G8VE60B_WO8JCG!h<||bg6vEqpSJiGM+qNu<Vb|h+A=Ge)Q<k9EnX_2VDOxKIib@M+bkf1(%t0oJXS>?cydVx-c)Jqj^{CZX3sMSV>=;&*#EFnRQ=X)_fI`yt#*ylm5h5d!{2aeox}Z4G6Kk3R%*Iqp?RxSCV&~lu|uj#+*`;u^Z1l(V4pM>5e`BbS?c(PV%Utl@0xG&eJcZd$`5h2_b#FL_%icD8iyu)z5ROS;STn*h@YZ23gOmxiHCZv)@8)w~VJf!^qAJ*p_W>V>lK(cI?`o+O)(Rfo)p34zV74YOhq)aB_Nj+OeBLM}~Sm9n74jLtDW}BYSSR)NJe=o%aZ$4-2ZBPD))N_9u~kVh@O=Ii(zEUn*NLWnZQf%%_k264NQ>lb-EVB|E7Xh`>j-UC+43>v8Sg{a1gm%|i3lACQISZ<O9O4f9ev?K4e#^I*)FC9sP~oYBw{Gky|E`QnXjF=Ox0j)Q&0+hTefNE(R=m3*y^O2AoQ&gAo={W;?j?8*f$X{8Ft6kKLqu>nmo<@9^?2WW$N_{AravEYqYO#@3Dveg2!D?Bx<EW~KVomYpqyX*vugqeAaF3ad~FC)-yo8`B&wG7Tfpnw#JmP~KoF4GU&tt*xD90#LuH*5vV^DPIFISDI)&RX@PA4eH>MWzg*Qy1QJvQkr-Z?p7t^!k64V1hqhlXs66NsU&zDo6z;k#ib3tPxd@M&F-4UiWS>M;6kOG#w@6q=<zqGbZGtvfL~|XKA%)rbSoHdpTLzrj=Y?U3r<O(N5;G3JGbscaER5F<&M5&#mun#TjN)gZKqHdz+SV#zGrNJU$<7x7yp_qHbwJ{k&#rlcp6y3QH@SZGAt>Iy?2R5PD~?>9>rfo{<G(3Xw<{$%5+ScpuJD!I;%lGF>2t-r3R`U6P7}CdTX}zu$~BTWv<qjkET{j3(8lWlh(H^-)giwn0ctX%?JBTbsm-<e5^eN+!nmuKQxI-XuINx(i^eoz5Zz2BTHISdAE6y>Y4;#P5XISRaUmqGkHU`Rch}*`+C8O0^oND+edns`$2L_f;p`+O01aIoB?Y`MQ{SI@UPXbmj@t2qI98d01-9doVr$irTw8E%ki{XAG5`-rUGyeg7sD9#nf^W<;wyC-f~y(xWp%VHzpvy2RrT#R0uY0J^Ojb6zj>;*Ku>=2S}k_!C&Z^~HL6&J(QHStWF$6IWT9YQ(29@d%75a>t55-NX%p9pOR~XasHCjBYjYtVxt*8s+gO=fso4IiXwR*C$US(lHrnu_R=p#}rAZgUsqlgFRL>*vo|Z;gam1rkod34P@BOd_FlTB+sl_eaS^;G7}$ZqTgn-5j+o@qOLcYb}Bm<)1ybLPriWo{u7GtQ8peie)91CBze&PO^Hjb9FyqBO6dw6Z>-*r1$ar`X=%vPgOqycTB54VD#q*B%V%wMekjdc8(|-f(6cl3-jccANH#$wo5stVxd|Kcr)io}!r3gHmJ{#rdvJ|Ue}g{#hKFvPHWa|9kLIS}h}T^iK+UGrFDF^%8wUq<?txmM@!W%Q7OtJZmuW{!dC%1xOD4CQNHx0@J<d|irT6*TdRSRDKyi}y88=PsqjKz!X5YBYq0;81Ok0<!?Z52W{s^?euWR|nw0y&SW7Z=!WnWu;ZZTGmXsn{b{d3d{esxzbSe2vo8F~R!dV%+?n~i3CCQo7057s6U!ECUtjPtd|0a$C#0PP!wp_ML!{bb#l2vh1%h^K808e*d2ke6!eOMkzef@F|nBM`DQvMJ?c)VNJkJBDp8J<REGJEJ3jQaWkZ%yTX&(?4EEnSi2=tZa$0l%tG7V)Q^+^O8@RDF#5+`T1glD`GmD?J>-gKrzNJHDCHD_WWOTJs;N^(cTczjC3xQ?Rzg_tdl>fj0MKMsTEg+genV7tc=R`{$?RV(O4!y;)RJ*0ZFe2g0k#)OtDJf``7cJEr=A=NxD}}E@!jA)~zqEwLxep>PYM2Y}me*qlNUd=$lDqZICeXgkAO=?nIKE5oi`o_6ftpzIX61h0eX?E^Lo0Y<b;b>5Ddc#>#2~3eK|ey7^Xk4;B|LxD(OCw_u~@Wc_<!E8L!hwHm=>Z7evvUcRTA>Wz&OSikE^G&aT7g)OTNn+m(%3m+ho1<v1&B9eKtrw#;baZEP1sidN4cgsOB_cS%%OA&;=b?_exovE|&;^}3zvi#*rY{7~sxGS-$DNVvmo94Ps&w~N1Iv3kke1EL1a2M8<cpQ0Ts-STeI|v)q!^<F@1-5Gdm7;bU?So@5dd;cj&O-1RnRp6V*JndvcO_O*#uO7}_oyjldEJCkN798#`;ldXaqAc-;+{$lBY9h-mBWJ{-MVds3R@#7dELB~ljVp}j4jBHV6I5aEH9C1a0@%MbZzTm9W%$U&e(8mqy#2LK*;(z{zWPmN9cNsJPmtFu)1tz%xxsYr3_l-`=IiS-k;O6d;leSRcX9>-vQh9WDdVqxmz%j3f`NK4%a00EhENUqaiJ9elx>3g6fK-2U;oA7Omj|MbON;s>(=L;5CP<f*#a$ha8(sHGhn+ORU8xn?l95R#MA4U{eYtORb$B5Z!PvB#TWeJ)krCLDV1iy$GLJyLX~-(d<m%0vkE~%NlC&SLGTb*9~SG!4(&8HMlckS%~{GA&7ShfjTDxMk$q%+Vw2C0+d!;Wlk`rT{r@ghskW|t)K6nL@d>X01k&Nb)#JWeJ^8<?-x4o-kd7P<N46V%Czx+&|23=&T+9g?1yAhvhL(#EUm&g7&!`%x4#z&n#yuWilal>_=rw?0c&)P9dKE)!I!39x+yDaG-gi`iDaY*9!O6l%7(F>1EXbDx-%5YxAx71*Z=U~tJT<q3tX{U;)<pL8-;CN39sdX(KJRCqcN;Jo}k!d6jeP?q%w+lRm4Ls^e?k#b2_003m72tfzp1FQ;T*}RVz%}dutvkD53B&MucFLBGaHczX_4S2(#&98P|=|;lV%O`s-(&^`SEB*Ysr4dN-f<6G^Ym`wH1C3g0pB!_5A9JxMFd*g#G|@2&BWu&qrDsVx?MKrLFKDo%Wkdwa+fsjGPwn7$TRH`sZL*+BD3u-<<5d3)7O08+HG;ilN27^Tx_z0sV;J3C8}V0*)^JnYAo{oKcbvXuLckCj?-iwC+;K(Sj%Q5qk9z{o>Selp~NJj|Srv@JY4{wRZJwY2Ml!60l&RtVi4rs#6NiG6H-5<JrFz$1hX)?4k;=`4D62<V$jZi-2qMR|cq65cN@+9^DQvC<MVF1%JE(1I<?(>Rhkgra_~{WhH9=z_&ZY?CIIgr35%=C4P+y`UE;;suuR3x~53!)%QVs3^gr8moO9Mn^Jkgkn-UE6C4a;)Kb?Z0);AD8fWIUmzMEU9s*}>7xN4y20xmeVQ<Cp`bjbdS}BT@|moUU_5cnZ<HurYRHrAbSH`9AlghzZHGGEGEqbZ<H(@00`;C63L^==xoZpKH^r+J|EbH%%XUp34PUs<+OP4}e%98nv9^9{nV-<loTTkv*y)GR7^}Y4`ysTVGifyDAxkJz+8J}Z)tKAfwr^$aAG~c}mVM*>8s}#K`I+LcU8C>h!Qbw%>l0L)HFK+`;AkOBqruDDy;i0(QCYn-foz#2J`UR$)gnMEJ$9JZdN)c)or)E(k&5SB*w(S;L8M}}s?=iP@8jYl;y4q_Js5QSP53{H=MZMZIAbtY0$_Z7hH+_6B&*40?BA>M`T`j{si#B6O{22U3L+NuW0OaYudAl8AhYf4BV`NwY-V#~N0!^7tG&e~Yty&*8j{qkCLuL%ozdAh)U7jvm2bnASl?k86C>NB?lSr`&$>ej2HBT&@EkO#1%{=)0Lm*1edqpXZ7PY1kA}L#RK%uXKA7xUa_<JVa}hp#80u(wDK(g==VlMf5<8Rkyb^yP-w`QGq>9fUJfQ^{Y}L>dJhs!^)O0k?D*&}u)|RYcTQc;%R7GUPqKspj7jO6B_o9_Pkt`)u+{+APSQq`d?8gBlMz-s%>>p)p!4m!|v@_W%q8f4B`vQ=@i1iU(H@eVeC{-03_BslNq_2YY4*A6{durx8vs}$c&#KmJU4g&BS*Cf*x-5^Y#nx3_@G{EG_A-YBHRy>8ruods^M(}XdoVudgNt^{HsFp0wtlBB($wfI-3ZgV7s^OnZN;Xl^6^n=sXSw*ARgm_Mc*a@97b%JGM1by8dciF<wI+4M-eO7S?$IN2V;p%ECH1RaC}+ulpRXsJ?sdl%h6UKS<;Wj%6;OfA3oZz#v`Cpi}L5%Bn-|iX5tb+tyII3IarwTDYlq~!aaE8dNuEpD1DWep38V1<XFoxg;XL!=lBQ4gFw69G;T}eB{)5_kzX%rz`lKNZ{c?{3%{>@a29^elUew^7Rb};OSz4XkU{!z{Hz}A^s{Ph%=^~7m83=MjO=4&eXEj`GS%R3!gUeu+u6LA(Fw;;LOkc_3oXT9=+MH#_;SS=<+XsmRJZ=~$>Q06fWB1SE?+9OgcQ3D>q!-so>ZX{uV$MURaitbWnZ_a@t_*zW2~^ncglNC<?|51j$`Q^UGbb6cX>{+clbDEs>jIH_&`nU@4;SE#ZmP>+E}kCmU}=pBbNzNJf%e5JZeld^^sae^_ob#Mb_rosUul*(-Vrn)P!c*_}Pp+O+(%zd6KuZI4)g1qAl^F#<fe`7VjoJHb27XHh;OrvdqOrY)aVzdp1?LQ?{9Eok!);cltPMu+%RhSPZScOv#r*v|Za=gHQ%KBjo^KNok+WF-l))=QVLcZnH@QihjMlNS)I$&MEuX_D=AeO+9)l>j|z*;&pS5KGWyqfg?-upFTh51(0KP-h=)G=bY}H`;<JczqpJ4x;ED3lILpM(yFbrGj-lO)>m3%)U?M7KC6{jm%+ul?436{z^V9~+__`pPgosTPx{Z((4U;zm_#D2PhQJ<=hHi)jR=k>Q=1y}*Ph8nPq{GiftHqL-)ZuvF0L>Ar+Inj^i=%if^sY5RUPjLcY>I8au17lOFrIPa!uaga0knA0{CNYVG@tF&H26i_a9_Q`G&l&)nhyDk!AeE&UEj-EaQm}9z00D2M=)jeoS%wwRc}ctJxFh+d*`8Ccr{GJ?YAD>P?7GpxSHiy;xe^vTsPrWodPLdxaM0@cE~H-y+SD359H`lx)X47exXry0g~4bunSOgh1YgXMOWxqK0_y3>h1VwC>)yczd;f+ah>tf&JSS_itO=zirXB;r?xl`?oDFxV8P;7WZ#k{BYj3c>DF|_HQAFpY&VEZ@>Q19trM|;2sI?k>DN)?vdag3GR{LPag?>=EXvzsFZZ25kpqarn7N2oi=cF19jbH=+Lh7;dQb+Kv|xZXM5lKhO93o&Z~{7=-=8+ww`}hm-3m295BONcpGErX)Ec|`>s@>oo%30tD5!NGP-T-X&ZmKyZvLt-|&jT-$ye}a`?Qrf1Fz7*WvF<&1IAQoJw7<)4|KWLQfgEZXm~%?>Wv~AWQeoSgBKPWKM*hGC^rWlA9-;O!{XVdHk2iLllkq@Zh)Muddfa9h0Uv&&o4L4r>d|!?CKbTcfE+QD245OH|zykBWna%@{Km^#Bq_43GD{#@x-ZQd6XY$J;eApIG{k+#r&g;tlo#aZhF=sWnZZXK7&($bt5v&Su?}?;O)PPJBH2lao_}>q5qX6uRp)o_S(02k6xtC(O?gSa&ueLeGBCq)Tyu)lRr>Pl85S1s`lRK#qNkXQnvH5|irFtCyZA(#NOok^RbNpIYb8G>JyN^`!cS#!x7wkC=Aao8MT|z#SuN8bB@2Iaz%JrBC16YaRBy=APHw^O}2JbI)t;dCfhq`P1h$U;l-@J?7pX^Z%zk=6iLn;wNB_89o$y%)V}q**~2<=CfO4Zaz?J%vYY;8q@o2GUK**OQ5&L%n{R%+vAEI=2k0AjcT4O98n&VYU}jWT3>3|$%^e|&$gHH>B%<ISX~D5e!*a(J$ai;=`km9Gf5oM{u8paJf%0)P`s<1mX@*HA_>5Ir*!Ae9rGrf)PLyBHal%APqJ<0=6s3`yosOl`)o;h@810h?Iz>re(DpnejeBF-#<^Ed-osQyZ0d5QN|0%jxuh({%w+${!-z8!F;0lqPO(c$Cyy+d3&251&6ZZK9iPhk{E2ZNDSJ-LtQ%r3;Wo6xNWn|Bj(+O*T4M|$`j8@DQ}Z0(5ycBPU1R?eQ--79;G?-pX7V*ROy<Vj*rDlD9zzU%Ga(`P+|wfvC=g1<Cn2uqytETI*y#<-raNXy(i`7nqAynm6tpAprf(o)7S8FZJn2MB3$)pZ8HZ)@)hp|$?p-;n54;0zR%EIVkCj^9mI*N_to0-U1Fh~VjFT?Bz?W4k6db9xZIn8vbQbzTJ{nx%X;H>LXw!I7}+?Oh^2X3QbLfQ`R+$>{Jpp6$EvNcBH5)E)FNOmI9UYpZk@7J5{)`6V%r3c4Hj}ty8xwhlcQO@{X~9LW>f=@3?ms|+yU!3Q0!Oqts1ZMtvdF;RgJ!|<Cx<QpbK{TPp$o#@9t6i9<}dL`yRFbZ%6GPU(Ed1z1jQ2#O%$}WA;5_|G*IY8~^nDe)ihWUi;Z=KYQ(Gul?-xe{J^q&U0Jdx%|d=h!g&c1t+}9oUk`v%gSPnA=os#xnVFb;396=&RYJBz#;2%14S4N!Pxy^Jdxk8@xfr;+uS%#xO{(2V`FxwD~Ug)S+Z06w0vK-bu+Oazgg#v{d=9weHU-Oq{xr0vHWViMxEpr0QRlYoiTS}n-(tF{{V&YmKF',more)
        covered.more=lambda p,t: any(dominates0(f,id_label0(labels0(p,t),len(shape0(p,t))-1)) for f in more)
        verified4=depth4()
        def screen(i,p):
            result=[]
            need(p==parents0(i))
            for t in range(1,13):
                d=len(shape0(p,t))-1
                if d<4 or covered.more(p,t) or (i,t) in verified4:continue
                need(d>=5)
                result.append(t)
            return result
        covered.screen=screen
        covered.exclusions=tuple(want)+(4349,)
        return total,count,covered

    data={"trees":[3123,3312,3953,4205,4235,4236,4573,5696,5818,8486,8676,9639,9640,10804,11172,11250,11403,12025,12026,12293,12321,12396,12415],"proof":[["26000",2,1001,0,"c-mcy%MAc92tpmAR~f+l=Q9;QH7N(=K@_3f%MZQjor#Nr%9Q4WoDh94=$WX^h(B{%`F9tmxjY*p?E"],["1300020",2,540,0,"c-mEp(G5T$2m@~jf7=0c|Mgz9LQLKTNP&ZoP_r2$7YR-wCE-e0<fmS%@ZoxHt<Sigc>Y)`9X1Hs3|I"],["1300020",3,1001,1,"c-obZ(GkNi2tzeQe$fVYcj*2z`Dz5XiJSJW?;{}+AObi8=a+LteS8=jq&%Z~XkVH~*o+xH4Q5e!spk(^u8&#m@RcmlWJu!l8N!nPB@-<U<CxcK5i^szAtIoYM00?apuIOX$jXn6tG;IX(tF_A<k9;Y&C2EKDz=PMQDGH{z30*otyk8~Zfq*_+wG42OkVS9JID"],["13000010",2,490,0,"c-n1@!3h8`2m>9$uNk23zn;`av3>NwC<jI)<WSkDzQ&SVs5^(ocsEh17z_Sj8ZIz^eau*Y+?_FOzEu!V"],["0006000",2,540,1,"c-lRT!4Uu<2m@0DUn${Ih4x<&bBU;{Fvx;H!E{DM?A)C(kg60ZMkWrGc||wQ`wi^>>NC{kuAoDZb_DEX-i9Y6Xy=&CnwR<kQ9l;6"],["0006000",3,1001,1,"c-l=(!4be93}T4%8PWyf{?p|O)`xh40a3sh-12x&ge0~R;UPg>C=xG4aw~Ux_iZ^=UR4^M<tb6VlCos#D*r#v+cwxeTHSzXNzFbBA4>cZPX"],["230002",2,1001,0,"c-k$C!3_W~2m&3#FSq}cO$!vG2<VJ)I!jM&w~gA-D}&mAJ`&I;hc(T;j7I)QD-K-99uBM"],["00710",2,1001,0,"c-muN0D*u1L>L%EfCLbW001RT1aS"],["2300001",2,540,0,"c-l>h(GdV32tpa6Ul}0xU(ZXjtaqr$0R%+t%TQtlq>$I-LHP|7bvt(O;OVl;JSkJ6pO_!+nqmR5vJNi"],["2300001",3,1001,1,"c-oau+YJLT2xEx*#T&p7-G8R4;Te)jm1;!?v9Y-j8QwI@=$}J)=0E{(mf=(2D`)4qjPUrEi8;E}FdOj$D3xOvy&svCf>UtErv3%OmUeL5k=x+gO^f3j4I)A$jh!bnu5#nx+oNW4UIWGj(zojBwRAnz3hz=&YSs6T9EhZm-ia4yue)BQufzwvA~|~"],["23000000",2,490,0,"c-l>i+YJC92m?EWzjOfIe?6iF6)rr|QUHg@`54_XJ7rBtCU`zQKI%{~`{x;^9FnY@&(0EeH8v~)5h("],["00100000010",2,235,1,"c-nP~$qm3T2n44Hf1w2E!s)*uD;%*UKQcnV?gA{5(X9sI4MC&@DhXTWM`-0jHA=U6g{vL=g~;$Y^20Lgg)g9Xe9otM0jC@j(E"],["00100000010",3,280,1,"c-p;^?U{oh41hC4|H1|WWe7p{pNHr2ftn(;z1F+eLK2dOm<T`=-fvL39V%4+%@~7<><z_OQFf<oBM!}43&u*IflfB){<oaZE!fjVTNSptEPO<H9pT*M6yRWT({YCOgCsmsNaBMY!owwW>y7I4d`}1vd<6}Ljo|lluC^wiFz>f)&+2x6@GdWj13U7HF;eYbmCgF#HSTxr4@&AvouhZs19;Ze_i%i<yK4IXN%?weJdvp9C02|)r3!w9++mU7I1Rrnct%pfUm}I1kaJR2%1P;j?3HC%l#5RekDzsA-Q_CGT*xe<y-aRQvbN0g{21NZDs++6*vk;CZrv*zp~5A;u?G~|a?`!0mbFt`d-wV|TfR}2Z*pHl?$FFXpT96!z1C?fH=p7UL@N_>"],["00100000010",4,400,2,"c-qZUOLD^?4AmjhB~E<+BLq1?Z0!4ADAOki+ceE0o#~=aBP4`=2#6F9dIOgW(Z?f%V7ox!r5DbJCJzg}je&+M(Pyi&*9hS^Io`rZS6v5yzTHGCg`aKx2aMxr(}5a+$q}b`04HXdrqe)?Oi=I19Er`!l!Pef*h8b3|Da{bJDQ<DEec;xyq(hBZ&XaX`R>;JU@t&V`Jd}Kl6Z&Z;rH%XS0|1(Eu+N3S@&)?&~e(Ri?y>}XPY_G>*<PeLC)l45WJC-XupzGLX#%*Nqxn$A3Ewicj}p?O@EhE+FKO?<pRIVIVqKt(O=e8zmXCtqgN76=zy(zAB<Y9fPcE!O17BRl>N?Rf02#Fa*@d#t^2me<0@kntnf10uhA~!cJq@iCLR77>r_wyj2lWRyC;k8QK7h&<UY^yQo#zy`(0VB^Wt_eRrjdIwXR_3bzN7D#(q(z73yZ@ZQIlbSX;K)b1K2R&KgmdRppE*uZN0yh<IfsoWalYE%gf{*_w9"],["00100000010",5,575,2,"c-oCmTN1+{2;>m`6{Y_PRquZ_r#y5*(oEYO5m}ap0Ez)ud@}G5ODVxOXd1P4BuIh#QFfY~5D_3}n`Q%#PK)^qWqP{sF(w)^EkhYL*PG*)rik%vtBU@<0__*_7dgeYDaAY$x-Fo&Tga-OJbvb!%jVc4wut?l+nG7&*%^MR3F;v;Uf5OTH!P*86)Udw;A*Q)!4pfaFN<8%%uLyPo4)tZ+_J81-Ao0Y`3-&sKo|"],["00100000010",6,705,2,"c-no7!3}^g3<Es`U&mPh*nhbQC!q2`;;On)d<9<0=a<b!6-n@0=G;v82!M?T-ot_s(QhcE{-aE#m!)#oek^@lo0E`bXSgS4hsj2*s#DT_Je<u1I9e7T"],["00100000010",7,1001,2,"c-l>i!3_W~2m%?xK9T*GB*pg8UW^<j0uRIfYt61();-xIkO3p?ASvGMdFIi<NqGZn5)b("],["13000100",2,490,0,"c-mcy+X(<L2m>>Ozh;2C|9Vm-MWlz1cp#8yG#_T$cu|YWy2U&senV0}(p8iOeG>C5BD%!|y2uVd"],["205000",2,1001,0,"c-kdO+YJCf3^9aX2I&6t$yJZkBLx)s8rB$cLk|LcKTC3%8*jsP%se@a2?G"],["0020000010",2,350,0,"c-muN_{RVOA`n6Z&XAP_i!;bE$jX7B9EAH1q#nu!$$|g_7{i1>=Ka$_2D(551P~GcA<+y&"],["0020000010",3,410,0,"c-no9Q4+);2t#uS`&sb2LhpY%rv~eG*QxtvA|fFIq{f-BqNapxZ?GA4%y{G~^79JlYf|R&CkeZ-3Pjd_&kw31^mFCei<|z*S(B$WD{1v8rBD-QM!CPtjcOtG-P0U$r%n<sz~RA(eyN;x$H4l2B+%*Z^Yr0%UH^<Kbp"],["0020000010",4,590,1,"c-o~>S(bz#46H-+FUtXBaqcj7-~T}Uh9pE0cr)5lO4v-L3Iqsm^cYw0c;GL1V_@gmcVLW#b@x*Ey@tx{eXm}7=e@VqIsZP`S(f?KkfgIpLp+8o&R{>{ch!?8PlK=4pFi!ESs);^fJSh`67B*(zY;nzOJS9ErtjyB7!V_6#V9>57I0vs0uDK^vwAnMR=R`)6uwNXL`>s?m7aB-=28~GUr}GkDl$jbr_j}}>byR~*#+^bV>$t8$B0@=bvxD$H6l*HrzvXxgDjR)zVaQC94ncZRXT-o<I6-~I*pSe&Qbplw4SFz;&5SlX{vKjPHKxzstvTXJdVHm7SDX$Q4T6AXU^Z3ux;htbgVdbWws4?J~`}YcVu4LzWaJf?2BuOquiv_toY6?^Q{r{1CcSSt^"],["0020000010",5,700,1,"c-p;^TN1+{2t`>$f5B`3?HcO-x8zjt5fW{hJ|@R8AqaTU00;^8j2^h9nb+o|1PGMha2lthm`k=0i5&dEJUbW7m~9v55E1^4mdurDu7bo*Z+p-{+lk6oSV_#{W+<OLDN_900{9a^=SzKKxwhXSUIzFT@pXcYEUW&AAk%OUp)Pd9tcNo{qfJv|U#f5;a?CNg^*%JKpZ^#C5Z5Q4P`%IOrsi=KakXN+ZoenQ1%fy"],["0020000010",6,1001,1,"c-nQ1!41GL2m?Jtzcv%l{ij1EB&|ZFTpqD4Fu)+Ne<i2ButPQ{KnAlKW#mdk1Uk&QU=Ye@GgIo`^@mh33&y2f5|7hdx5kFvShXbCY8j+;clZVz>46p=xRY0uxxZvDYX=@kEGGB"],["002104",2,1001,0,"c-louK@tE!1nLp4_5W8kE6i+>1Q2+22VB+Fre@>+kkmbfbMl4<CMOj>Z%Yj9"],["000001000000",2,140,0,"c-muN_{RVQA`ntU1VsIll><@o^70HIhCE149x4I?3}En27YP6WK<x=I"],["000001000000",3,205,1,"c-obb+YN;<2!<KL*CHK37^Ch#PIF4ZUW}Ta&j=WPF0}wku66?>Z!L7T5JGXm+{BIu*gx@>&h80!j1(hKBp2dc3oo?|>SNG)0#Srj@{)>JIk<5gX4QLa31Ajskm5_w0euJLV;_;M24o@+F^je5qH8<#Xr@lDkB=T^ixz#I{9(^}60yOu$hDwH!0mrbvVU&P^;cC=PO~edJ7@aHKlk_nQ(0d)"],["000001000000",4,340,1,"c-qB~Tdu+|3`A!U=>8Gt23kL|3)ug1BF1rPfm;L;NSvsa9oLRMK+y1#9S`u=_5r=L|0(6ryA>Y(g?A}9(he=_SXuV7_dSLoOetlvGq3x18~>6c;kfk1ah!;R6_Fm#cN5b#sh9zkNmX-KvzoY9c-+e*VMXIhSZMI*r|YAhmSw#jV8g_daF!s+m#Wt-tT)_D;dyGI)z4__lmZA$xpR!nwP5#xKZIEo6ZUoMb<-<KEp=8y7nxEkoiDUYWmv_EtlbJ%Pv;AlTw16"],["000001000000",5,500,1,"c-noA*%8Db2!<&luL9D52kF1G%mPM}b!YZ-IOO;h;Ni0K;((naW>QL)5C2O_h!i@A828yh_=j9XkX;|0d)v3}NY>xUZdpX$LenP1HgVBX49%rQ#JmY-Vk-iB&YbN9<NLE9SsrY~e5s|BTHEk5w%&Vlud3DWZTQxsW%X#OXI?SW)zv{CgT{G!_y9u>DoX"],["000001000000",6,630,1,"c-mErK@z|)2m*P8J&KzDztIV?hqSA3Kt|xwnh%CQW_V7=-AT&*q?}upOj=EbKB)jL7$QfRRW<5vLajHC4I$AFtN"],["000001000000",7,730,1,"c-muNK!AThh|EI<VhsO8L_~lpWFbHfOvuT}0||LKIRyoI1%-d|{{Ud)3yS"],["000001000000",8,1001,1,"c-l>g!3_W)3<4RV`n$USlEm^-LO2N0lVyL)6;!;|9?TDj?hcbv510#Ta|-M"],["0021003",2,540,0,"c-muN_{RVO5RySeL<CGiL}X<d<bW(7mIDG=Acm-7_y=MEkvsz!%RyAgBjj~3001sa3t<"],["0021003",3,1001,0,"c-mEsQ4WAG2tzr9e$x6sy#MVMThT>dHfT!6BFv0$Gkfc84XjecA9BhB9H*ymz<s7|pdG*}k!baB<el}FH6eV-0|CEVJLDoeM*S_oF-GZBoi1vk>H=rc6xs"],["00030002",2,490,0,"c-lpb!41GL2m^13esKm!_a6_{E~$D5b3zDc!X%f=ndlN!QFfao%6({s@ijv^%bm`Gm9M?;kNxWlIQjuk_76q"],["00030002",3,595,0,"c-m!)(G37G2tpac-wFe?`)_9s(|(xTGZG^JG=)h;coE|j$V@CVbAZH3+G?2ZXe3!kcGJq{#;%rrI3bVCbN2oKDozfv"],["00030002",4,1001,0,"c-obYQ4WAG2t#|3QohyuACCxRE;IU}k8O~$5`ZGGrbj)sMGUST_k1jg(c-KBHdV^wU{X%O+28}Lu=W+L8B7vc_r;RmIEu>$n*&rt?~*ZAijhq<*|hy;KTa3iB8v"],["00210002",2,490,0,"c-m!*!3_W)2m?EW-_`|i|Lurv@aGYZ!ULcY##k;pY6>7hXD3OZ`_T%M_l((deh2J)?fN(;s=5H(4d?"],["00210002",3,595,0,"c-n1DTMob=4B`;}_VI7s{ZD5`eJpMnu|f+0NOYX&rF<?Z5CQl&^2&1Dx`?RA@Trz(uL>VYSEMbfBSm6L@r%Ao^g(Kl!RNYaz72k8Ggg=<@pt!HYY?qnb%X2VX+?`kiEHN~_VsYv4NrO;Sp"],["00210002",4,1001,0,"c-m!+Q4WAG2tzr9zomZby#MWp6z8((%NAHEotX%m%hYc+69K^fa8KFcuBBKlC@B_uUTv6X2a&FCFlsYr%6%x^DU?E%NJjk*Hw@P&OVbgeUn_*pBRPwsxBb~^Eswa~dIPS@9WD"],["00106",2,1001,0,"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["00007",2,1001,0,"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["20300000",2,490,0,"c-muN_{RVO5RyRzLH&~j0tN;k2GbxQi^P%p2UQ~{CkGLLU=SrM2NY$1Nih7=($dmK2LSBS4L|"],["20300000",3,595,1,"c-ozfQ4YW$2t#`ae#=hay#M9M1eHu<_OTZeY%LXV3~vmwIS>(?QBSJcZudd1I<A-chOP^ljJi~84^E3KIJR^WwJFX-!|n{PPv#f!O0qY*wDJwgKkh-T?No1h0P&R~C;"],["2030001",2,540,0,"c-l>i!3_W~2m)^izpy~}U$1G=K1!m81Yr}+rfQHxf;$Q^ZRU6%lI`|EHxl^QUh4qdl?o^"],["2030001",3,1001,0,"c-m!*NeTck3<7;buloO2hQ=&V=v-V91We$S&u=)X+^UVBBxq9I*y1B<M56z}eqtJjZq;L6B1-4N!R`Wx*An^"],["001005",2,1001,0,"c-l>h!4Uv42m&d>FBD+<Z_f#8=H_?^D*&z9yJm__F%&_Hznw+%yrw92p@JMC$-#!*u*Z7p<^c!g&H0ok^8(HX63G"],["0010004",2,540,1,"c-m!*+YNwF2tzxBzc7Mqq5Ch?czIr<Cn+tV0U(^5IC8pCR0LSkyh&;L)Y#R*P*EH7v5ZrWA7^8>){f5d{%OVzfqU+l4x+;<?6w=eT${V}hcD*?4EiW="],["0010004",3,1001,1,"c-mb~+Y!Ss2xEx!)4&2r%>KLiDnTB!@|l-}Y!PBfPp#gbhSg^cLjJ(1Di=)TW=9fBek~OToFW4+rKvA(a8|nZ6^GpTLap`PVn-Sxr*q@IN?XQ#cUNO|67#-5AjTAl!g20LvNI7GqO^>q;*9QB8()QoBee"],["0002000010",2,350,0,"c-muN_{RVOA`n6Z&XAP_i!;bE$jX7B9EAH1q#nu!$$|g_7{i1>=Ka$_2D(551P~GcA<+y&"],["0002000010",3,410,0,"c-no9OAdfA2t?-)Y~{1JdjHEcLTOFa)R*uHGXN0OmI)mK-F??-W5(t@rjAy2g>xc|FRCoz0k{<r2`gS702>P#<7WC5OF}X;onLl}vzN?Kk2Pn|tdlExkNUTE0nzOqSO"],["0002000010",4,590,0,"c-n1@+YP`V3<Es`{Uk91l>MhewNq8<>ky|v;s9ph&F80~ZB_Ks{obVRFcFbh{UUmJ)c%3xL8mk+prZ|mWE8+Nnk3WWsGMs%vQm0#Ema#@yO{F;Ln{!("],["0002000010",5,700,2,"c-rk!$#DcB4D2BG3rqrv0g~DLGoTFOk~r45$`3!>Q&S+Jqjdlo5i?c|UU8>oJo$I=N$=L$crs&HI3YOakbd{T7>gf(tu5!XwnR*q7BlOTWG-W6BwvFXk1-pK)3BjoD<fTs#!v=`BFO+m+vLRh;?nGBhuN=r_1A;n&KZRu-F7=$vWH^$$pIu;RtfRk1Hx~DYUWz#w|w_8#(aADrJeo;Ap|Y^u(g90CKgRw&THgcA=GQfVAABU;Fw2H9lWLrOWEPFJ)GZbZX>!*&dPkQEy7~C(~eI|;yd;@zoC{3VY|*!<@X|^7dO9Wd#X(`$4%{inwr$Nu|b!rnX8^O%6&OywS6jbgEwta&m)^=dbingogW+H4;!I-T5o<L(^talk?J03)4pH8W;rG;#PR;epTQT)_Dgv"],["0002000010",6,1001,2,"c-rk$+i}Do3{(;MMXmtXu+3cm9ca#gz&s4tx#W_Y@p^1w^jeUB$U!I<ei+7IltHL~VIp35SwuaA7PC!PX6!7*h~W)7#pK4u7&-!b6E?e^{RDUH+W;X`%9pFeZXj#rOrT)uu*Q-8N33>DmQ-oN>mjy{O?LMjv&dxNp#C9er#y!drnzRjQLUif6(^BE{yX61w3vflLF*6wAZS&e__kT&|A<(BmGDoLFD_>4k0NXN480Oftz5ww-I!O)lcHfys&PW%Ue&H{)HPdt!|wzGG>p&`0v#%4ae}DYFN+zwxafSH_MVd-b+4T4=VrGMPsv{7>|E)hh5iV5Luj;TPu{scbegB_iuyiC_4%>AMcpgN?$<Ic@~hzJ5{rJDd?@5G!dUy?@L6nc+_>@Ecmm$(Y<2"],["00100003",2,490,2,"c-m!-(Gh?!2tzZ3zc2#0gLVInI6-JdeKbwe9$W!KkUO@=j6j4Cg$KlOsE|EYnHh}=?6>6N1V4;lv*Zgz^?t6b9$lh+h}PdlSD~F+dGkJ9(F@Bb$2b!AF?=~IO&M&Q7t=l`R{"],["00100003",3,595,2,"c-n<fTN1+{2;>m?mGlG!yhFVIiI^^EQk_Yg-GN|O9!eB&n&I09qZNfpNxvw=F|)%$Qwq~xF!ANj@9unG<v0Ic%zYLwMZAwq=wX593DYb|yg@)!yH^uABXi_|t`rpYKq>P$>(a7%sN`-FG+W@=f5PZc5r(<_L@bcBWJDBHP)vgur?u}4j{MNr_au3bQB#wtFam3Ij$0z9p%|}{vs*ik*1~@Pm^DF="],["00100003",4,1001,2,"c-m!5+Y!Ss2xEx;TF?bz=>D^DmB^*dweo>wJ!~el-LD&eeBNT+i?Dw@sRF9B{426X=-+fiEWqGQEHc6jR|k|vKb<jcd{_1SLEUJ1JotW1#o?|f$A!=c7UZ$_v5DNXGdY!2uN10E>kW$48=3"],["001000002",2,440,2,"c-m!7K@Pwm2<szug(rZ2Q1|~Ak%18BvNjY7NCXUlR9vayj6j44${BGKW%7lsIlznqW!SqxTKNa#&n5Xo6&@NZyQA<BIqtMpe-|ybT_LGkHP{p{vHXcq=v#ZQJjU&54x9D>*0(2T"],["001000002",3,535,2,"c-oCmSr&sJ44gywEA0s&;S6Z+e<5D804`5$XC&(cBA}=^VnUscl{!gbo@aEsb=-y!YCy0)o}t>HO4q|8tKaBvZt=<8P`gy|+V1`v^_SpXV~Q~*g?fvKs5$aZB1zctp*08j44#PxUA&U(!+zXF%AAQ$@aDj-llcO^tq?|!C~+f3M>aJw^$7m=y?;=dvRBOVU_LW-?{mair&(TN$ksdhKHD3t$COUUDT`oTR>7w%#Zs+kzOJRkUjG7<5>zh"],["001000002",4,660,2,"c-noAYYxO92!uIA|AKe{h4%heGt0wmY`fjh1cez#0h|GM9+M3=o1x(y0>YCzh@iljCUgI^U9R|BRCpjE8GefpC`5u7%<eU!UR!3awPx6i%(OU_0!%Spq<`?T^XnICYppjgMijASRa8{>P<t{>iHJl=RKvT7q4(3Hnx>Q8xh1INt6%w;dz_Es1NrDLc>"],["001000002",5,1001,2,"c-m!)%MHLV2tz$Yuf$A{X8++(ZE{GYzI*^<1Ez47Zg>CSCIo(DN*%(HvLlXPLSe5ZklB6>EXo@rdZpvNertoIA5(QFl?CT~&C*>T%On(U"],["00000100001",2,235,1,"c-noA*$u=X3`D1h{ly)usUmUz4Oy8nK}wcvo)3Hs0w5tiBh>-UShR+dCLqJy!>lU9LTOEgXL4NB+U!f*74CqddY`@W751H^PjK3zyuFvb`w;z8y|O*Ai;;OQn;ZE%0O*K}h`ea{*O1fLMFFJ)LsdA0"],["00000100001",3,280,2,"c-pm6Tax1-4Add=>)aq<J0}<;!1q6pYrDlGPC{y?re>vTS_nO`j0okh^&(wPrk!6da+xNYlT7j^$8>GpX&Ri%sY{8Uu2!q%e2g6V-%pS0pwjRjSGiXHogCjsxF&L|LYv}h$n7ldwLnQ|HJIuT=Ua_GmgARS`AK}Ag1>p(dd4a@e{)cLzrj_7?aChKj?q$qJX^_PE4h|_SYvU6{m*CTSNSjES0_zH+(2IkS-fQAu9k08uxTt%vGt+zi#<Opt5Bs>1E}*d19)7kL1gu_?HAfW<L_`M{EGKnFo-BU9-Ug&AK>H7yo`JK6Z;zHKko~casNlm`r^lae!vs!%&D*Q9aFedn};@6`mKUH*}h=8mz)J^RiGh6$hMU=CGJBYCwocs0pRh=jH>$e6_phj(>MgxprvxH5ufUi!>JH$6)Cxmb0$=C-ZbsJlfLvvXm0rA2X>8lM{a&YBJvq~-a|y^XxyQlpHDP}q)qb%Cv^)cQ_C)<O*f6H?*iilU)5O>nPcgka;X}#)|y+O7c=c0;8XLVzU|w(m)`vj34bHuzt*^*A$H~rq9m0v-+mT@-745LErv6bXfwm@5FhKl0`d4t>lOI_X=7ewNfelw_sFFh&UkzC!&jK+^chwD2O?zstN"],["00000100001",4,400,2,"c-qxeS$5kn48$S)D<>DQxakDus@(rPdL4kEET_s#+UI^0lL1I91Vz#zV%g|hxzOdpnG=NP6HTXi(^VGSCJj&YC(?_r*GJtnjgBuBZuHKBcj<P0+UM)ry?FE3@f*Fp>vWq%Znt>|oU;bI_cq_u|13RwR%_1U267VlFJ$}Mx)8z^wrw*O;+!MUZ}PCW*$7zJ(&PN}EUBMAVCMZEB-a7#ceCG5*fWgGO#qCpFQ*O|V*wKGp#4V14#piF@BSxZoTUMXKS}W&PC)@Wc*W_WdsO1#0l$#ItA_ozvV58?ss~8-x9?nWj6YZF$O`zzDA*nBA2Gp*?Abiy8zn1uYzc1*&&KoE@EGSUbL<6o13v|fm)ZDXL0WhX>-cr@`()i~$ze^8x6o;O2Z{AK`qJq0U{Fex+VF|XtYhAXIU)Z}@J{ekG0ubd9_Ygw7+dE9URtm|VD7wi3Uq`A<cLIdRZF4Mj~MjA`gh>lIuBoT7%vC=6~BvrNprA2V^F(v`tvM~a!l-ie{^Pq<(Ys5Nd9lQSvoC;j)S}|d~Oi1tYeG`e>tUlEG3s1YpXTJ)?#Xqj0pQnNttb}36gV+U@8<7*J4I77E1WZME&U?z%?~xqD+;z7Hs$vA_Z(~=elNC_`7YGqi3mwYoK{otl7g^ou#Fc%01?KPo;{Lac%cpTVzsg2`k1Yu4@8E-W~0Pxic1}<|oZR%s)~EWlU?X*lp`MY>zBEhfdEKA3ZB~)Nc13<XAdV6%9Lp{=FJZ6_tE@nNJ7z!aDP}_Y;FdPO5T;nn?011YSAgTBrjf?2)6Tadlg9b5uAL!n)R9%5^Ys"],["00000100001",5,575,2,"c-p;>O%}r-2!uIAw^e(A1kn2*jaLRtUh}ibrk_zWFrX3vqchhCy?nkw?sNyj6}47Mp$EY41$D3V6MR4Rc-Zs&B5&So>rxJVb8b{BwbEZPoY)%C$Cec=$?A%IIP8SZ2(ySVR#inZ46dg&H9P`T;ZyB>`Z(jF_z5u`xoS`MmGG00=FPk8kBIb0*BJiYvfU%RuCrz)&Ft4}&?aGDg_RYzjJ<Q{xpwjK1^abR-v"],["00000100001",6,705,2,"c-mcxK@Pw`2m*P8*8=|kkEV39N!uM|5+lINWIh!B6e^9GE0B+mLc=|zKw^gya!0m%sofqbAIaI|281vU?*"],["00000100001",7,1001,2,"c-l>gyAc2&3_>$Rv?F2vAvwueC<UKK#FIk$XQn;x*lx?e08}-MCY$5{lM;jjo+b=f"],["7_0102212223",4,1001,4,"c-n1^TMob=2n6>c(0_Ubx&N(9S!orLPJ;3n5g-%wBAU5map4c$6Ae8=`i{+HS2W04R0L{C6|-Q|>?SLNed<Z;+qz;kt$8TFtR0OtI-ZRHJe=V?UoblEps<|>c&sGA"],["7_0111121213",3,520,3,"c-rNXK@!6t2t_$WSGtG4kM}=Xr=r1Nw5jc)o4lDMpu$H8k@76>2a)p}A&hJ8Yz&dEiJh%pjFD*#W)>C^^F_hwQ1t=m9*~1Hl71sAGN~$8Z4)J_#ziRhO0*P|G&SG+bjdfU57pFXy?XI{cXjmrEMJ&9FL$-b%5lp!Ig(SK8`CLt8`YK-^$+AE?>b{Wo3{>_%+ON8BCw<XqQJA=n3Os@9e!$<yCt{yH(p@nc`y"],["7_0111121213",4,1001,3,"c-qZTK@!9u2;&`c2k-0upT=wjMO>@xaWm5@5@Ha501=6i{u4})<-~wfk)(9T5-msLqOOQI@}Wpjm>Krq1pwJm8AM<L?Bv|ytX$bB_p*%v)_MbRbQ8SgdI8zqm~h5iZ{HD@K4+@9v~}g~MjP-Zns{Y*^`=ki>dD!`@#r1m9EOS8=k<)e68PY18}od}oa4Yh|AA6UjDB-7){}SGUHt{_RbFc"],["7_0102111213",3,520,4,"c-p0pQ4+%-2t@Y~{gr><3bFS;Ri^^RP-7>V_BrAp$gY6#^7sH!mMDczcd3__mC{y_>*N^`;SLO876D>6RCMZzT(wmUYl^2CSq{gdhmAJFb@%lh?fPawS=deT=j<>f!4Q&NZ*s*Kw$rT)aQWM0S;M!V?%Tq4kLqD!`;GpxE@(RS51vLp2Dx4%KlL2E0mUa*%K"],["7_0102111213",4,1001,4,"c-n=JQ4+%-2t@ZHkZ++!2;ToxOck^>nb<x@QCJXw1$SRxaS|>#-95=MEXU#WAaZIIi8*!LGWg(`2O{EmXBX^|D+=f!qmV@vJ}A2C7176ftG%O<9jU31rH-~Qv^UVd&Gj3R&+gT9BU`2_rHo-9_u-pITLXG_%<TLR5K2Q=!!}ggQ?1rI?U!sJY{=dk$wH6"],["7_0111121361",3,520,4,"c-pm)T@HjG420(p`zr6Wdj!kg|59cP6}SAvsL6grp@nt^fXr6@FTh2PWf^nsYzSexw;Zc>Kb+L`L{N;R)PydXxI1Mrzc*%ZrWV8t0@JLLwX*iEy3gR#c6`k0QtK(==lv>iaC57gid`yhO`VAG40bnyz3qAz$-`q=o23P!GV61+L+x6xaHvWzCY`G>r_~VO%wb;3Dj}t`2dUB=(pbCbmu7r)Op*U!eRKc0O4<1WN$+_}"],["7_0111121361",4,1001,4,"c-n<fZ5D(e2;?H#@1P@y_dgYH`LLGKcE^_(&cGl*f{5fl-wWIzQzo#DSc6r{iY3M5H8{0yt~-^Wn);<yK}2{5W&o0=h{!%Vh=Ku80G;ePP=;;?iQg})4#~P}=*c@6HJQZQnVc7O-m2xkbB&*%@IbWh`}qjtQBusUo!tV=-2MUDvnT5saYCdz_uiL&jbe!V?uR8VgEN-Q#!vE_{OK0P7^gq>a3$F+>O?V@8vb3<9DM*`D`GP"],["7_0111121351",3,520,3,"c-rNXK@!6t2t_$WSGtG4kM}=Xr=r1Nw5jc)o4lDMpu$H8k@76>2a)p}A&hJ8Yz&dEiJh%pjFD*#W)>C^^F_hwQ1t=m9*~1Hl71sAGN~$8Z4)J_#ziRhO0*P|G&SG+bjdfU57pFXy?XI{cXjmrEMJ&9FL$-b%5lp!Ig(SK8`CLt8`YK-^$+AE?>b{Wo3{>_%+ON8BCw<XqQJA=n3Os@9e!$<yCt{yH(p@nc`y"],["7_0111121351",4,1001,3,"c-qZTK@!9u2;&`c2k-0upT=wjMO>@xaWm5@5@Ha501=6i{u4})<-~wfk)(9T5-msLqOOQI@}Wpjm>Krq1pwJm8AM<L?Bv|ytX$bB_p*%v)_MbRbQ8SgdI8zqm~h5iZ{HD@K4+@9v~}g~MjP-Zns{Y*^`=ki>dD!`@#r1m9EOS8=k<)e68PY18}od}oa4Yh|AA6UjDB-7){}SGUHt{_RbFc"],["7_5171727374",2,261,3,"c-n1>+YJCP2m+ad4j>D3|IJL5KE8TJA|Q}xtRz7@>xnA6HaVgIYNG=w?&;p;Mki5ETNQYp()^PPkSh|V"],["7_5171727374",3,500,4,"c-pN}S(dCI49z0?R~MkJp#m(T9QMBs&I<`c6tK#EeLa9&GA955p7$SsbQ?fp7+@U2PW<VG_2_XNMd}mA874ZW0RBsu{XEYt4PR5sLbCHT1$k|QOahUCUgY>1zQZqZrI@Q2rw~dc$tPh+3ZEkIH@yE!@)j?oF92V_=PSPmu-uVk1HhnR5NqNq^MKC-aL(by)>Yzkv!Zjh;JnLt5QB@BEZ71A5=@3Q!iS|;40WTV5x6RJqCQiNjDeV5sT5$v{2^j(#Ov9&vA?jF=gPVkkP}5rGr`4^N>Rm1W>t5&s=dDCZo~p&LF@>dw=xh?Mb#ZWm-+8m+No~#zq-(yc_roIWbv}fV@S_F_v%h9uVJfO^6G4vaXsr@q%M6CnWW-E^5lnN+_rt+=qp&ab<=pS0kYHieuowIwF%PZ<BEo5VfXC4*2xl=`xR}LaqP!&=>Hmbnupfj+xi8PlFm({yNORb)UozuIFj0L7yH(AuN$Ev_q9f=aXqsivppn}f3}%gh5"],["7_5171727374",4,1001,4,"c-n1@!41G53<I+WRQ(bs3_<rF3DpU$%A*HJ*jy0VnX`Q1$nX|r-F9K;cqdA&%da8NKlh|lAB|E|g{o#~3@u=hEx?w?%-p#}+`IRHj{=xcV1uv{3j_u@K@4($+2Wob373y?T{p$B8|4"],["8_51818283",2,232,3,"c-n1>!3_W)2m?C@3(x^{|ILiFV&cO~pgAb8AiN_2Ve{^jXsdfBG$|!h9P!`!q6RCfOC@iU9P`fxV#^T("],["8_51818283",3,200,4,"c-qC2ZIXi^42E-v{c8^(dxaLkJ1FS=ufc3W042q`wL7y<1j;MqgCYPCV*dq9=(-L%sOd<Q+O1l56R$(o`yPNB^>I{a&?HoQzm)=|6m5)_JY6ExQ<XC4DF9QnKO(f%7%FBEV^%Nk4+#K1ptXJ(YFpi&zr>jEc5N1{wL+q~LD?GY4O!6744FK6XtbEBKCDxpq(il89^+E-34CtoQNL5!fX|Q*#+c8pfDJG1#(1#DrXj*vXsk!``J`g>X;J#4%*nrOr`PZ*!~Qm=_FveO_v6!Sv}5)6J$)HX|M&&b?V4(4Vw!oZaA+-@bKE;8eW4|vQ-hiHx$TubW{NuJST)n{5w#Vy@orb5tKxbz8W5Rjl0Em{mrD1(-B!sY18p&iFYjF&U!v7&iGIRDjo8gu5ad)2JTGl^+59gTSOJy=gb16k%JtMXc;UM4H6-L8X^+@-a8Bi9+I32#`~z*|arg"],["8_51818283",4,600,5,"c-oy*S(f8A48$Sw+ns-}Cy2GWZ!p$wpTdjUvX9;`RRAf`OJ?2+Xc7ca1i>O@kwE_X39XM0d5{lL$Ir(nV^6_JJ|C34vt9+cKR-v%=il-(n?qzqk=X-Q1Mg%dvR?mTqo0{28#Anamdm+V#<{v*_FFJ+u?3n(F2=T8p|h=*YeR*yd}zU{C!1}iZLZyyxX``kE;1c`=4ze2VZ-WNEWCv(mbAI6+RNo?X_UE)^LKq|>(|=X@?Yexw6E4PcQYIpI?hKrSWy&jDA6X0;MuTa&gegz4QvK!jao5kN1+`j+9XLuk|cpnC88l2TAU;)JXw;)X$HyjECW__Q$m2?B#NieJc*7O5R&7UZ}aUo$85XZqQ5&iqT3YsG|RVK%+5Msr8xxW!@d!Ai6l<_Dmx7d&QNBCs5T(SyqmF!JM(n<P{K8_#IC4EjQ1-+sLq#>JmpHCv{I$%aQd$amAKW3g!!PeY5O$D<o%vyW!?3#%Ew5EP!=|#9F4ZeL{TJvk~f&d^Pz8quY@zv8~@VImz63q9Vr1$aMfD?r&Gl*xdUpsHXm;!d$7oC?%tTbx2=51R~)eM|Ad*owvtU%>s)tY4EsbRMPkp(sQIC!I1%2aKUYi|aA5G07v-+l6-6nsgZ$d<gtG!8eHe>r6!}F_l#T#%u8T06>fO1yUl-0S&m)dWp6sG5!xe?uwYRIfuA8Q5+pg^}Z(y`#<!9*9b|PKZv>jv*Ark6PNhOAYAl4$=elJp1Ma9ewV$zyVT+Bf=kLttz@XptDhkb{3z?^<9s3~<s7U`I<wd^dwihvvIm`#w4SjD%tdrN#5;@x?uJ8ECY;V@|;4hO?4NuC8~;qnSd={2~ks0Etrz)@q;z^tUPJaw%#@~sG;NKqDV-fAI5Xq0F>o9a4U>8|^?@;l5g7b{=Z1XUEz-fE0?!J5F^wRS;DEuR-Wjyd<LnpQ8+P>hP+88mF!6WNT}cs;c2CDH{_!7SgYeRXV=kbC+neI-qc+bH?<m0DUY7UR<lPRd&=^!AidJBisKoY|l6r7WtVeB~1NTVtpC<sJ)7r6e1sdclyJkW2oD>>gf#-gfa)j97j4RW~)iNUM$Sjtuj~@io#THNT_!aree{w<_36SEJ$l*P?$B6pp+j>GbR4O-;$#HawAjas2i=`&Q1EzW@F{Lt)ZiF8%lQ3Ws);VYm%9jKd9bIvr2vGk%xTnOMyFGvsnPL8vcoVehp1m>RZ?Dw>#aBp(>Ct%d<11cxhkyF+g9-EVj7d`5-GlS?Px-#kSxJ@i%FqM^6cnu!^1x)xhN-|ojF>OZnlra0>f`u=E@pIM!q#i~TUt1I<Nghjy7*`EiS4ku*}iBN-R1wB^|z9L_bRl`ayKD#nIpgs*i-|y7wzUjdU9~={kxv9mRWKY>*BJObg7qJCPI{"],["8_51818283",5,1001,5,"c-mcx!41GL2*hp?4)`V^-G4b$NZU^>1V%E@B%UMqILh}C$k~6)N#?03rQNrsWYq+zP*~%H8hox5vBwy5mej<)Zb|bG2>"],["5_51515253545556",2,1001,3,"c-l>hfeipL2m+ad9{~3ski1fxltj@3VC1up!KA@HxZl$m%1u5d_D!u31e7X{{E{nL7TO&tblQ{k)DQhz6o&"],["6_515253545556",2,278,3,"c-k$B2?+o|48x+M237;--`Ti*VU#uul4ep8npLUw?T$pz&{x~eSneT=$1hdj4IicD4A%"],["6_515253545556",3,1001,4,"c-n<g+mQqz2qcL6bpw#Q6h<bA)%*jomWL?1Q*~V<3N{Tm00BR}2d_h7o7@?DN(l~VjK7yNosrb-8&{%fd9R!^WXyrWzSz8CcqqUx-(rqQh&as77A~3=>*oCmPi~x)`6ykmCOWMnO0Smpn7t|ItkbDQ@6H<4{V~6PPwSKL`a{K@a$N<=JlW0*{=?mgag~eHF3wpf2LRX*e?TLbmJCrhj{9~jsvdC5a(Izh3PhYVXBHKe!Qgoo8_G7v8411Jz_sGYQfFW>H_xv}7c?g(ZG${4@1a^&KlEV!kaQ(5-jE7qY5OHa&#zXz?ZCG)ttnL4nbJe8Z$W+6s_O|yyw%p4?qbwy8fo*S7xQMuM$R`rd#;^8"],["9_519192",2,440,5,"c-l=(0TP2S2+K$OfcOU6>L0YacR2U@-U5`(P#`3<1sW7u2R#~nhEuk|)jqo0#y?~XM?{>A41xSuw|nhf?1DH8Wt#dQZJy^8ktnfd>(t{z^{g}LCKTvS312yLdCWxSCLhy^jHTG~)-w^eS1vNjvZfTuwmYg}+jIse)bk`qJt#C(SiYLC+T{b-;R#ia>v|Jb4EO!HzfqVzVg"],["9_519192",3,520,5,"c-n<giIKw~4BSSN0)m|qVm@CDF=Vd)Dm=H6z_Ihp2@6TP=)nLYD-LoxV?7<A^^DU=Fx#JaW65jgOWK>P7k8mJy3OF?9PKc;FBu=Oaa^5a9xgD|<(kza4*$u(<+e5KV%pJ-!^kS`d02c2H%vX}K9)Z8cRL-r9fi4GUoLjF6XSLAx-e0Mp&v9R3h={ix^-sD@7Tt{xSM7{qnH~vb!>XSfigaD%en&zDW)`gA7j@LQc^CGqc2!YiU!t<qFy}&tzZgc+dT2p+kBd7!Y*U0wLj_6W}OB1*nGM{@1i>kM8Rj-ee^Nql=Y_kOFr<U(&{dL;P_T~=9$h1<RoU2B)xrLUBRS7&KA#kpV>yr-)x&7^X$EKVrQlW1nm1Cvn=j^@@IZ_I@TA%7vgKRciTO7O3Sj8MK%?&64h#6DYc4k{LZgm@KPW3(Xj_*S?+i0(s?npmhzg*DPTj?CU=p=76nzv2Mos@C_w!!Yh6nd>nYlOy8*jd=QhP3fS|ZC"],["9_519192",4,600,5,"c-n=IT@J$_41;}<qV=`p=L(~+``;*<LwVS$N&759Y#;(i0^bzGc8j*cwPkwMJA0Hslv38+zwD1VDv_gdhah`_T85Pu<mWT@tY*s)queVvL#xb5*)Qpb%b9A5DObJ|r81+-)F7fNGIIr!3(23Y4ys1njQjjSJ5!{ey^lV|tI;;PXUmf}Velo("],["9_519192",5,680,5,"c-mdd%MHLV2m??rVm{|4*?&5#z@cjUxEKq7CVUx00(@1R&OrWdGbFjJ)T6;CJR%(tk=I(grtNZO?|9k`k5>=h"],["9_519192",6,1001,5,"c-l3J$q@h`3<7BcLjOfFCK~s_H2_2KjQHHR)r8cI)NWFh?XhH(3e$%JLB<Nw"]],"aux":[["10300001",2,490,0,[-1000,-1000,-1000,-1000,-1000,-1000],"c-k$B!3_W~2m%?xFD%gRKb|Q{kAz%MpfRLTRohue&?cK4O3GVnM&)J?JD|_!ng`T93TO"],["10300001",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-p0p*%5#s3`DmGezU1S>AyL~9G;BehYym0%|QU1hC2<VQ&3950MAsmmxw@waUyur)t1*Nz7gAEjTlYHL7J+?RCU-z0`_X?R+>KA@3}mg&Ud{Te`?DdEI(M?ob)I4d8^eeIiyt5`wSbd11y;"],["000700",2,1001,1,[-1000,-1000,-1000,-1000],"c-oCl*%iPb2+I)u!UniR?fx6(6-3m}#)~5f0s-cok7q5THnY|QA{Wmgx+;KXgVm=%RkWH#+gKhNNHLTiPs3tUcq@rw#>2h=KV}`~IBfGB>0J!;OL-8iunNM`d&Q6Yl-|zYxd&eoEFY_UPRsfEldO#KI!3JDc%H!(@&iOEKtT"],["0000600",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-mD=+Y!V-2%?DmY6)u(n*K|2F0AIV;`jhjAVE~cRh2CTB4A4GL^(96i)^ln15LE>_F<_HI)1GaU=oL9%UV3|J`Xy+X@*U1rTt&7ovdc1RCD);@B#AJsM#MEoq@Rblt>Ro1hA7n;O5N_<t#0@"],["0000600",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-m!7(G|oX2xExer*r~=9q#rY$#)5ATWzQofslw0O`bpE)8xSKxEjn#DYBuVrb^<8{wS8Dv}I025x7<J?09b0jhU>I8mgVU@v~ko!po&h_1*oQshm(SH^*(}?mR&F7>U3aHDLs5wKhJb7x5mmy_-Y1412j)e36f4yBnWc9gqjWPG>G7!lOH&wi#8cF&6lX_ly|*{>lvbjkrSS!qb&`*QvJ5_;lq9BECNc@dp~JLdO"],["3000020",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-oy&+mXaD2vZUF>k@J`M9u7_{{on^0~pA9Gno~W1oIFw0R#j3cKnP;YY}k2b*I^(d%07tEDi9&1qMlGi+HofCfD4AT<2~DK=rXLfS!VX*HEIj$!F%7{XVX{x6tf@KIzW!@UxB;bV_)81{OZlXm2wDsSdSk<Z#wd`jMI<nfin0?dg_J<6rpvVK5yIB2@0$JNd)++6opXJrAWiM-_xeCJH$(Yi*h_^<G);FuRHPQXr)D*L!Q`MC?`ryHTYb*gWSc|Bw?_!5BH!VD2fjC*`9-;+kYxnJ_K$?@PSyl853E(Gm65b=*My0ov%mKL"],["3000020",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-oaw+Y!Sc4AT((tv3iW#F?i155Uz=a2qad<Zu`x$)*Jq9d#@D<MX0F1^9+mA)m3RD<MfwyVeV$X)JuIS`>xlBm`2HY#}6ZpnmF2v(M=83o>E$G)<Xoo5;L1$Oo%jc(#BZBJEje1I53Yx7JJnQz9zOVzbEI^LuetNK<Q-uh}ktD(C*|&4GQF<tcVKcrX^hu@<3Vj(;Ytj|5kM`^v=~=INX*<{6%$WyA_6PS2R`h?U^t12^I<AboUx)hTzpC12|{#(dqz8<vrNBL"],["00005000",2,490,1,[-1000,-1000,-1000,-1000,-1000,-1000],"c-mcz(GkEP2tzYOe`N$Sh3-EQ*95#?+b6_aK!Jp5#ib*)<QRZjija$_K4h5opX-(PuQ?4TO*w_6%2NWKRPwy4RdjHSdab=xfAR*=3K>2"],["00005000",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-mc!(G9>L2t;oP`>8U4&?UP6M5ZUSk@x~??hXVN6PZ~G8zo8Qstu?l=KzuB0PNmyAQaKX1329EXD1TZw}tOLeXfhVh&o2%bZ)aTR9RT2!Yqb#?vy)9%?tVy$tUpwUg;bL"],["00005000",4,1001,1,[490,595,-1000,-1000,-1000,-1000],"c-l40%MAb^2m{a#q2AiMfctMp1V8UmNC`j*+-UfEjd$&%C4fq=mSKB_Cq>11kgdtOgHCd#4Wd{H`v"],["11006",2,1001,0,[-1000,-1000,-1000],"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["11000000000",2,235,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@$qm3T2n4qXe{lz)3h2Kh6bOqIMHvZm3>XL$tDh$!XG<W`4Ym-B{g7sl&bznb?nP85H$aBg#!NJ5%kYm=HEL%5L%832s2I}"],["11000000000",3,280,2,[235,-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pN{QFg>22%JOYH+utduVBsnkK`*1V%*epU-xy)fD9-^z|d$n+@Wn7wq0RCcbAG&U8SckQ+1r#G0rL<?bq{drSG?+v&93SqrI<4E5I%AB6=(cU6K%XhnSr3uV|nBlZ~Pj-!IT?a-V-*hD44(vuncph25U$r>Tp_;ORx}m~eQ>@`ne>WTuZ>7(Z<~`W#5|7Ks1i9HN}p35^h0ZKHjeHOt4&Kgd@^Z!kY3WZZDao_|$yURFOR-swx`PK~lz?yR##w4rBRro}4dtD_X#_ZX!B>ZnFd<Vi1sXHY{qQR}d9f2HZ@v{-Mc^-x~@q2Hj|!%<IgAC2cBVlhwu4T#H_$^"],["11000000000",4,400,2,[235,280,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-qBNZF1`{2;>m`Yxe|^<Rio=_rH<nu?v!AC!Y3YI_)xu4<U>|76CT-20lIzIZYF-Nv4-kQv__=Rm4}ACBDN%(~!62{!!TH=1(Y}n}6-yy8j0AJR66x-5TUJ!nVxAklPujeBn)Cp!t)ynjDh4|3|R=QoFV{&y`$C*$j5~EE(V<->g%q_nTc#LMyc7Iy>fcOM4GVmXR_WwVl-W<VYjV-t?dINRme?SOL4M&7(j93;BuibCW<z<Ac|z>G%p{e^D1Tf3^QUP{FyMF@fHbbNs1K1=FIH%`V<M?!6>NL-v8*hM_jEt(nZUl6ODP=O`R8K5Lgb=3e@hQW{@F+SlMb@YyaWe&t&rtw&4ts`z*Kn7NY$uVY!3h`Qop5sQOoigf9;xUbvp8+&!=+w(0BHu~3mqkeJAZ}ag^A@k0c@#B7W&dzpE`-A#B;G3}5(_;Fo<J*eNk)i2Qj_5yPxj$odsG2TNU<rL9sw;Q}(^AI8NiG)JR^jS-D7qJ?T?^K(b&ph4$XZ7~5PQ{3$cF+IZ1vPyjUTqEYh(=$`|+qjj;8tA+F&<YT?#bRII!8mn$%-fy+^mAYo~a`M(?6h^Eqp<3_7akJ-uSD-^tI{+N3($oqeyvET;zSf?AY@t@R!gX5DtPI~&cZa{AKVfEqbe@EBBDa?8S9s~Rivm{!%lBbei=-YuRMR))~ZoL(1g#tyje1?<o$NPWdOye@X;3bnoO5&r-tmpxJ"],["11000000000",5,575,2,[235,280,400,-1000,-1000,-1000,-1000,-1000,-1000],"c-pOzTXw@B3`A!U{SEF00)i#P-v5#~osncW5BDS=y<j8;384fK6VJRV_~LgFvbf+39Tw%zI6sd%g&CzVTV9DOS?}eNjC*8RzCWwOY$h+>Vaa>my|XB(oStCG^7t>N_qXVcS5a%#C$9G#s)LH>=+GN#tBn|UEy%O54RF!S7z`M?b}j^+^DjpIsHqOca*n&y!8usdiz7<)EE&w{|C3x`Ozr#3$M)!&U2vtOi!8dN68-J^F(Nv~p)$+YZe6~))f&H>yd0zcUS)^12b-h0Vs;}d*|v0cwsi~Pw(j~5G6rH<"],["11000000000",6,705,2,[235,280,400,575,-1000,-1000,-1000,-1000,-1000],"c-mcx!41GL2m=`+-`Gr0_FoRw4wYK<LM((Y;-&RItoXBJbZ-;>25^vLq*`Bqr*?USsWVA7n!O=WDkiB^C6}JF&4uQwsvG*c6BP"],["11000000000",7,1001,2,[235,280,400,575,705,-1000,-1000,-1000,-1000],"c-lpY!3h8`3<4b@eQNe!QexXj1U(LcjbYbn{a&1)@|vWiETm4JwmC393J?"],["0002004",2,540,1,[-1000,-1000,-1000,-1000,-1000],"c-m!*+YNv~2n4qXe~%KR3+=z5jl9q3B(M-B0ECkrM|KY`Sqrd|ysfJ7DY1)#p+;%Y#|n-dKh8$g)*c<p{;A3y0;Fv_#z8nNVcQ<~a&7LaKYS%042URi"],["0002004",3,1001,1,[540,-1000,-1000,-1000,-1000],"c-mb}TM`2y2+JYtC*TFP;{ET&ltA~<;s`Mh1XzLRXgo&taS24P5d2k$h$@2yoT`)%KR!V7WLM?YTT-Q;d&*<&yK|UnH~!GEXO^neI;pK{cJYlYikfq#mS|<UvlVdPb%EWr*6}X>)SMh=CcHi5xcmFuAC;>j_W"],["106000",2,1001,0,[-1000,-1000,-1000,-1000],"c-l=%Q5FC&1nLm`%>laq`FaccSV#!a@bb3f(;1Nh@lZ@uaqR7Ez4KhT-`Rx)%aWiU7fUk_yZ"],["016000",2,1001,0,[-1000,-1000,-1000,-1000],"c-l>i$qfKN2m&d>uM|N4^_d0zEQyQ<0@1{37Gag)LK7!8$=+yE>2Ka!-=}wWVKkDUUk@t}4~q"],["30003",2,1001,0,[-1000,-1000,-1000],"c-muN0D*u1L>NREK*T==23c9ze*id41)c"],["110005",2,1001,0,[-1000,-1000,-1000,-1000],"c-mErxe)*{2m>jC6cxbr-yU-ka$s)&=ouo!czRK#uUwT;<mwSSYeI8M5oXU5oTl4Kmx=<c_9GYMR8T{GOpEWuhWzdyROc6K"],["1030002",2,540,0,[-1000,-1000,-1000,-1000,-1000],"c-l3H!3_XF2*Nr9U)g_3bE3J1Kqxff8cEwRMGb~Y*_pBVcl_xG4(13$"],["1030002",3,1001,0,[540,-1000,-1000,-1000,-1000],"c-m!+*$u!j2tz$Ye{BY6_a6_n97&M+6mc0GAaKkST%#TW*MM6ybCROu5cJi=4^Imz8wISzcshGZL+;<&xv;*9Sw<}lE5YibWjXKQc>#~77Iy"],["0000200001",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@%MrjJ2t>CCuTTP{i_m{TOn~U9qfb$m&jOC5Vg1lrrbJzWorsu_r;~fm)x-u@fhV{OjqNPEh-d*RB0<TGr|6R_)m7->KP@yie-k{XEAZa1xVC949k2O_5Bj1i7X"],["0000200001",3,410,1,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pO!SrUUF3_x=Tf2B8&B&R6${?~Du1(2#R-QGYTdt3mN&Ey1`X}?1DPxCy>#bskR8A5<yUKpd1K_dfrsOO2j6F;&Za$LOy_&d@s#)vVR#Knn=YT#B>Ym7y~5-pG)NJw7J6g{uIF?Oe5&LON@*tDwEs?|L}HxaXRBHfp4y3Grev(>B;@vS$*GA+@_-$FJs*s74X98kus8ngz{cKgSlw)8({(jbGm_n#2eCpuvsCLXcAkk;RMJY*RsdviaM(mkD!dF=R#t7?7!6Wh#^lm"],["0000200001",4,590,1,[350,410,-1000,-1000,-1000,-1000,-1000,-1000],"c-n=IQ4+%-2t+xA{S@Q`qUQcbb0T1qHlyux1YB4ZK<V(Lhlda#yZ~a1Xc1N*suOME(%=`|ktnGXZM$P;+IyL|4F*mLI$ifEM0ce%-GZxMr{RBJ#`~8RKXC(R$yr2-1}UXxJ&rtR9&1xUYz=BLs`qMZ;!N3Q<zr@IPA{7>(_fBbEuX6BF`f"],["0000200001",5,700,1,[350,410,590,-1000,-1000,-1000,-1000,-1000],"c-m!*Sq{KJ2tqx?{0eygJCbVKNxD2^5VwfI@#WW9u^i53+}0a)mRtroJ4oOhwDA3hY6=^YiKnBko2euc9S7HS59$"],["0000200001",6,1001,1,[350,410,590,700,-1000,-1000,-1000,-1000],"c-nQ1!41GL2m=|SU)x=v`)`M8;L-BPNd!A_Afm|lx0a)?SYSE2B;6Gy(_dUb?v!kq$N)%+Dq*QF2F^)(j`4d_m(zMT#-c;dkr%n!8WI"],["1100004",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-n<e!3_g32=fsAk`2lZWt`jpjS3D4NPW~`;sA~mz>(M$uRdHLf~4e`*rG1mQ$EP;4#=X1Bf(nhcV)go{U%f+m7;-2;x<~I5$12obwWq|8}wh@tg2@t@oAV@YtjsnK>~K~yBF2ra~7<qjpLl}gnax9Ot?4c"],["1100004",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-oCl?GeQw2+I)tD;rd1sP4ZK_axGme%-xr3Lyjq9EO}yy&S}=#mWHgU{`2xbss2{4A-RvGCgca5(^#k0fC6%@trV;l=+hQ99}RcM5q?u^geff&14P*Ti3Oo0QO?C8&s{<VbDO9j9r9cr_4N9Y}U%5@xo{5BmWWH2+SL-E?<A&q^Z)x$SYc4YX{IWK#n~?6}?;Q9$!dq_n`afv75fp_nY+(!s=5P"],["0130002",2,540,0,[-1000,-1000,-1000,-1000,-1000],"c-j?+!3_W~5P}%Ox3~Y2O~nw2!o%1ZiP|o0LCkUc<`0;X20#"],["0130002",3,1001,0,[540,-1000,-1000,-1000,-1000],"c-l>k%Mk!E2tsLMk6-~w|K&OBC)xE~a6l1A98;2K%p>46_+@5JQj{Em#mspM>w>J1%27~ztU~Hv*7!l3-o_+0tzn%ESL(YuPsh2E{Q`4#7Fz"],["01300001",2,490,0,[-1000,-1000,-1000,-1000,-1000,-1000],"c-j?+(G37V6u~-#-(&wJUyepJz%kZpq^bL1*P$*rdmWQ~Dfa>469?G"],["01300001",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-p0pT@rvG2!!_#zOtO4=>CUu0<5ei>!ELik>yW;pyEtLxhW{6V1QSuvOZ)4BFr11CtWjAd?S9u$1p~a9Q62p&#4ZlNW#0Cy0<n@_F8VdzOHY~|J3OnOh1^zg60qG8kvPTi`gzUrTKWn3RfpAU;"],["0100000020",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-no9>kY#&2!wBl{Iy5uO%b#ILa4x5QBbXZ7@6Y<IFbvEkk=SMx|lu$(l)+5%6(pP%&>@M2lo6_**`A;dDHCU1o`eE)tW|<I8#@v>NUjN{)gip7Wczi@f!C}rm%ABIkN>bz&t`voxkEZCT(9G^*L("],["00020003",2,490,2,[-1000,-1000,-1000,-1000,-1000,-1000],"c-m!-(Gh?!2tzZ3zc2#0gLVInI6-JdeKbwe9$W!KkUO@=j6j4Cg$KlOsE|EYnHh}=?6>6N1V4;lv*Zgz^?t6b9$lh+h}PdlSD~F+dGkJ9(F@Bb$2b!AF?=~IO&M&Q7t=l`R{"],["00020003",3,595,2,[490,-1000,-1000,-1000,-1000,-1000],"c-n<fTN1+{2;>m?h4cg!JVfq)BBrcpCQQ?2H!cQwDG}gwg>PG|;@XIbnV=;SA}%6fnOW#Bgyhs^_nG|#zwy09GP>r-KI=X7f2@D$)Bt_Aw5q9U>tD^hwRIdHVKYvED50fb&*-~3qEvyaRoAT0V~geX6ET5RYRnM|MkDPx<)AeRg%`IP`$60?GdhR?tdA(XL-060wURvP"],["00020003",4,1001,2,[490,595,-1000,-1000,-1000,-1000],"c-m!+(Gh?!2tygdUs7B^tozT#Nw8H<-?ax#2o)hA@AB%G`^_#w6Zx~I3NRA%=ZKaN-)XZ|0ckBKaPgR0sr&|lkJ%VyUYIotdh<>It);c#)|f~v&!Cz6=Ds`Gi{ATj%(oAP^#s_h9P$"],["0002000001",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@?G3;n2t?ly{)G{+Th#prA{DBs#y&$lKJLH?3hPHHAw@=ux`?O{ZxBA$T(Y4#&<}o&raQ)NW;MZ*F35J{O2*|zY%BH1pOe~sZv@ww3HM2BEo;#WKI;L)94Yh"],["0002000001",3,410,1,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pOz*%5>w42DyLud*FTk}kyl+hH~bxFX8z^^HXG=Ntu4ve^j=)9VT)KF#wi7q<u9YzP5@MPZC)2F(oMsa_}gP5wwd)wufz@ONZhj1glri;EK%^}tnBHOA^-%@)XCNJ!q!9DQF;W4zshxumcjA!}FbwRiUfJw(hhiS%5O^;i_BRI98O@vSezIz>zAF5Y+s*t0`EazI^o_uwc{nQi*VzqZbAD`}7~71vv4{obWtheeopL~2;m?`)eqMyDU{XV$bf_%`3})3xfO$tOMm)!C5j"],["0002000001",4,590,1,[350,410,-1000,-1000,-1000,-1000,-1000,-1000],"c-obaTXMr73`Mnw_R|<P5QNAcVzU4BbgBn(z;VXynL(04k1GQRKXByz2EM-GinJ^tNcGb3hxzM@0Bh_uQVWas2xHD4NT2Rgg0#jMS!w7%2(A_OSSLxm{%h`wIH^e&a?`9)xQ*oLgHeNs>N(=L6p}-g>RGMS*Z}=tpCO-#p>vHW6C5HkyHmL(r$FJ<0{n!YsETTp&f?`9xLelY?VcTOY+eqa>G25P7a*WK!n))jV8Omdwi~D5uo-LDbvZ-(qpqZX3x{b%cZF_W!^tedL)ZpdYmfP|jZxe2?9S7yV1C<v0o;ONFa"],["0002000001",5,700,2,[350,410,590,-1000,-1000,-1000,-1000,-1000],"c-rk!$#DcB4D2BM1ttOQ+7Uo9&OZan+(;Z_wrU@KxaU9!9W5as!ehj&!G~XIg-<-!@b_k0T;cUlN(Y!%9F^{}4zk&Ko08??S+C2Opiy`~RQUvS0$!=mq>3WVi*q+ggQQi8B0%JcyAmxU2E%kn^*p(r;F13wQ)I|UIomeYW5P3{SrjD=CRM2R`TzWkU%(d&mGt#If~ga-Ky#~dL+SLIa<$1v^z_aJ#Jg5@@U%++dh3MNIVh$6%6A>3a%)A`5wIt4&dI%XOFPKTz@lpNdW@LMxgs`nCUx&7Z1XUxo!3xdF54ZpC*`-2TaPZ2CuLmc7GbhnY5OC0?Ai7>o}rWrW;@@d$ZuIj%OtyIyQ_^e$4TvWxHYb?*9KXtWG;GADYxO|)wWyV6TE1PIPTdb)3eDQ>%47@-Ash+X_4$erj3M^S1NlTP1}3{i{TiwV9WPE{tSKqWprsO"],["0002000001",6,1001,2,[350,410,590,700,-1000,-1000,-1000,-1000],"c-rk$QI>-s49p?+7uXAEuaL|1{x`_mBm@Le&~~@&zUQDufk_4u0T2+BMqlIm7Zf1a1{s5`<7;agNw4!>KSBunpzs~XxR?7qfpZS}aC&*3C?sJ8Y2q)sQg;Fx`f8y%)Ingn=jObjoy#F6222wj^Da{b^JH)KZJ1}i6gp=val1ti%vq7_R?xH+b72nDWxHrwbW8833`#G<cwH?kc2rR9nOMvKeRg!oD2@Topyi`IFpk=I*4su+-#uabt3++dKDn47AFHT!>$0*;%Uq=ycYU5sPxgjOQ1cT5?`7@mMxC3B5AY5sz(x@^iNGBxb#kIvm0#gARdH4M)~(Dzjmk|2>$%x2On=Fe<l?`wMH9RU_yX71{(JPw_2EwOv{kV_4|0BfZEta1D_ESbbyzHqf~`X=@z~xCbnl@*`f2!IYA;;4@YnbOB@uVf"],["000200002",2,440,2,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-m!7K@Pwm2<szug(rZ2Q1|~Ak%18BvNjY7NCXUlR9vayj6j44${BGKW%7lsIlznqW!SqxTKNa#&n5Xo6&@NZyQA<BIqtMpe-|ybT_LGkHP{p{vHXcq=v#ZQJjU&54x9D>*0(2T"],["000200002",3,535,2,[440,-1000,-1000,-1000,-1000,-1000,-1000],"c-oauK@P((2=gO)E!ztU<o|Drh7%H{Q@d)m0@N6i0z}0L+lIQGrEu)~juBU#QABuJAHR`4futZ^y>Z{{Xj8Hb<x=7$BKQ;a$?&d9nA&k1+H12+Hk9~qOI>^H23YK96>GDL8%ovtxA`#floGeNhv-Da(H-yyXrpCrL~1Y|EIG(On*=A9E@!)o*(b|4+YLooP0cT8<C$gI<{w(YNg@"],["000200002",4,660,2,[440,535,-1000,-1000,-1000,-1000,-1000],"c-oDQQ4+%-2t@Y~`32zuiQ4;L%_%4*Y3;OqijM380#3s_OJ>7nIU?#W0%1iPGZGq2oB6@`j@oLR#HyHWvlkH0LIx-NMD?|!i0bGR4M#8k9g>LjIre1yh1_oWJXv*j4v&+ZvqdR&KN-T}>Sr!)F5PdQ5JL~ka1C2fonvZ|%a>H+dU!kmtd1`X"],["000200002",5,1001,2,[440,535,660,-1000,-1000,-1000,-1000],"c-n1_Q4)Y42t+wVzknCWy8q#rcG+tD@HvB&yj3$&wr<_3KWxRZHVl@Cpi;gWDX;Z2>Eu9~J2be3k$txAb?Z~k)1VZ65=o3@bXX={KqSbH&@c4uia!KCbN!9hh*HlTQ+#`K&8xXpA0sItEd"],["000030001",2,440,0,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-mEr+YJC92m?EWzm@@X|M7@zKobwjI{*peIP5m}lZq{hNuo*KIx4XaMGp}Em;15y4<KoO06NzX9R"],["000030001",3,535,0,[440,-1000,-1000,-1000,-1000,-1000,-1000],"c-mczQ4Yf}2t$2{{MKgwBfJ0Q&>X6@&7NdHmNBp>Y>a`jp47lW;xJFwiYOJq(-HB<D?%dWlfCGSpgmQqsOh|mgrJ9P-Cf&P$7hrIn|T_aIo~EP)@@bh7p=q?Nd"],["000030001",4,660,0,[440,535,-1000,-1000,-1000,-1000,-1000],"c-mEnF%keE48nLs&rQJp|FLJ;G)o{rX#5nqs@}44$vqHRi9S9-c1s*dGKJ9v9J&X}"],["000030001",5,1001,0,[440,535,660,-1000,-1000,-1000,-1000],"c-no8K@xy42m|v7Jq9@Q|MztSY8^U`?j>oO03-ul$~IpdXMYVoR@KZx1!@&<%Sh+tOeIlKkmVSL!o9yV3bz%qdQ(ZfkbReowsCj(CqG|)0Xte89s"],["7_1171727273",2,440,3,[-1000,-1000,-1000,-1000,-1000,-1000],"c-lRR%Mk!E2tp|$CmS#n5c{vpS-<-nbN~TIa&k#c;E=k7$e(u?(gDzkFK(f&@cU2i2AdH~TjE4~W|mq$kJk}K"],["7_1171727273",3,520,3,[440,-1000,-1000,-1000,-1000,-1000],"c-noBOA>@I2t@l3v%=X6>^1klm^Gw>F<Nn6<pa$x0V)U24;qI+aAN_Lht4WlL_%jkMC7WN@LdC-?RxUorc8(l?#(n)tE?<sdxa{D{iY4zgKg$dC5Dr{RIOXkObP|>yvE%8>{)lGsYB)I^Dp>2EMHx_=NqT#=2xZ}e{Nf6-(!(&&i=?4{G`Mp>6UZ{Z3bgK_tvjuLhu8a?>{X"],["7_1171727273",4,1001,3,[440,520,-1000,-1000,-1000,-1000],"c-mEtOAZ7f2t+vt&R&ZBwD-Rl8H#AjyhP<!g(8iJ=$UHX`sNk&f!kqgFd8M&rU?C$e9o(6oK<sk2WP_)UaT7oK#ll;x@@!Rh$$wlG&7-=eGq}et^6`^I&(>_*;~4@G!9hcW_PSyZT}{np5ps#)>=G2vtlG<"],["7_0121222371",4,1001,4,[490,595,-1000,-1000,-1000,-1000],"c-noA(G9>L2t;oY^#5>#y8l*9!D5Rh?L`#jd;qvk<Rj&BUuwK%!>&@iddkLmdE>PNu-Xc$6cPW9%3D88&}KEfR3%gaZK@Uxd`hFL?Sp8(l)e@^&5%m2AQ#en9Gx~O(`e)}OJ>b%g2}@K-?~TlJ%nRb?{LH8xd5|)Fr5"],["7_1121222371",4,1001,4,[490,595,-1000,-1000,-1000,-1000],"c-noA(G9>L2t;oY^#5>#y8l*9!D5Rh?L`#jd;qvk<Rj&BUuwK%!>&@iddkLmdE>PNu-Xc$6cPW9%3D88&}KEfR3%gaZK@Uxd`hFL?Sp8(l)e@^&5%m2AQ#en9Gx~O(`e)}OJ>b%g2}@K-?~TlJ%nRb?{LH8xd5|)Fr5"],["7_0111717273",2,408,4,[-1000,-1000,-1000,-1000,-1000,-1000],"c-nP~feFAc2n25tJAl7K-6H!>A~kJDLZAoA`~E{RF)VAkOw5*V-JN%DTs~NB<Sw}!aeS&FjgSy0y8nrYFBDlaH!pbi4z%I{RtFpi"],["7_0111717273",3,520,4,[408,-1000,-1000,-1000,-1000,-1000],"c-o~>(UpTR4AT(z8wQAXz?mYj{~&&6JH!p4z0#f@q(+Vvi2@kJ*B>-ULc$3PoSAr^T9%ZQ_eM%-8k~_0y0*$0WCBRq(*-gU1R@<Jo$H!pbSCQ%ZbM%1E|Og-AA;n+L=*>D@yA*6!iZeXl@A;%)(Omd8DMwYp<L{|DO<Rs6!6?D3Y0S*ZG$`-E3a#)MeSR8K9-C524cJLd$^3tViXU}3v=^pQ15(-W|akxls$S>Z;T!?{ry^0OWgB@UyO!Z<B|&h!SHvDQI3Z>pC@w<5x~9+%~0#+sNbSZHicL}#J=s%l-<`h_}l82`uqNDuGU}V4!r;"],["7_0111717273",4,1001,4,[408,520,-1000,-1000,-1000,-1000],"c-n1^Q4YW$2t&CD?%(1W=I(zdvX;5HkG((wwH31undy7;)qAtFA6!pO(~+9}lSu!KFypPY_iSI7^(EDcM+FdUNJo${Mg*6!>3pS4szu5S>)7`wRPu?TtToH~VhW)2x>P?aCgUmQoN98hE*7}~6tN`8"],["7_4142717273",2,440,3,[-1000,-1000,-1000,-1000,-1000,-1000],"c-lRR+YJC93<4R#uPz{6!2Ks{6slg6@(4gd488Cj3Sl)N@U!+c4MBFv<O6(VIknI1g%o*;b=fpN4jT"],["7_4142717273",3,520,3,[440,-1000,-1000,-1000,-1000,-1000],"c-m!(K@I>R2m||wJ)w7L{r~sOf-do}lTb(*AXz&f9G1Z>21RR#2AAzy)>rt^yZac!9gfJ{0paBSpVX2xDXQQ{T#COinXXbU<9aW83lZ="],["7_4142717273",4,1001,3,[440,520,-1000,-1000,-1000,-1000],"c-l>iNeaL~2n72bF6WGz|39xuXMst9P+|%EAZdHEZ$#Q_H0;2EP~jeT5j5%ZC!tZLPT`2mbllZitEzhrQC&SV=LIXj4le"],["8_11818182",3,520,4,[350,-1000,-1000,-1000,-1000,-1000,-1000],"c-oauOBTZ*2;>mm+U^yu5HR;Yldt?tZJI1P@dE>l69B{T^8tyX-xmfvOS!1{+-sDqYQ2=x=oxh);^3e*037vt#9pC{?IuJdopFUjR}}z*y#f7XL@P&V%BJ0_%hkA`DfINap`XoJXv=tm|3M=i(9}|W)E_~22ipQ>UCd&kN1Tkda_V^_Y)7V>Zy)czyJ6pXDhZ2W_DGKgCpD1CDA!|32Vy3AbfsF>rklgH*I>!K#hVqGPPh|$I-FW;9(a8-z43`!-SL!{bJxeW$Qv=FT?Y"],["8_11818182",4,600,4,[350,520,-1000,-1000,-1000,-1000,-1000],"c-noA*$o6C3`5fhv;R2I0!RNfMH`bvnoIj65^RV;gqU18#M0HV<VF&@QSThaJ8_cs=0EnaypdI$3_wJc5|5EmxJs?{WLDRvg+7pd2y3YVE9{ZuuClAcI0&^a&761xfyV8~!pom_5=XUQZ=Ke9Zzq1LZ^mF@cjlOLegToaE4u"],["8_11818182",5,1001,4,[350,520,600,-1000,-1000,-1000,-1000],"c-mEr(G7q=2t!!}@Z0v>f4W9EqQ)0UX(5<3vJtn3J%0A@UJkD?G#}hzZo@;aT18PoX7+8SZ{N|m0jdB4OG$QftqbkMC4o1^pA<C"],["8_41428182",2,433,3,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-no8(Gh?!2t(f-IDljU_n)jMfouIUKp>C<7KS-0BixSWa;xa&IPXCw6($fhW!HA4Mo7N4L(Hh}*YkrH<0cX("],["8_41428182",3,520,3,[433,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@K@xy42m|v7Pt<!MJiz~dtRob4s^cCK$OM37Ox<uH5W&Je&@vHu<@2hwHEZ}`S5@o1t3nYPZX?ZNe=$gRCeCtN0gH)X^*n+besK5f&pEV8R-baugvY}PES(s8"],["8_41428182",4,600,3,[433,520,-1000,-1000,-1000,-1000,-1000],"c-mEpOA5e12t#v@ME6za{>PJ!rO@evKz_i`_#-q)@N1gF&O9pk$X#YF&8|l}F1B~a6_HU{F=S?q%h%RgH@!#<ga"],["8_41428182",5,1001,3,[433,520,600,-1000,-1000,-1000,-1000],"c-l>h!3_W)2m?Dufw#K<e#C;&cs#Bp1&YM4j!8;9EeP6c7x&QDp{X!amQ_<rE4(gZuF-61m<(h"],["9_118182",3,500,4,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-oav+i}Do4BR5}OY+a71tVO9bNv^>L_z{=#=gw0Ef9LF763tQ>lX};zY8k9ox90sUv-w{ymL$Iil6E`_+%SAd;mgxXp%X}eA!csF-g}1_XkAp@fp(KwNn%%mKBD=p!`7;g10C>8zd1vn^&LXNtL8@QgmhC&dB`dOm>3BIFzL_<E|6iIII1Gg0eG|^S*+yk7_+n>_vJFL~6}d6tz~m%bG7x+I4ulWs7TO8|B&RmH*wnOf`u|CUz>D0=r5sHO4YJ2pUoSUF%dXY+cIwe)Eb_YcAzB8+d$e9<{!;u0)ICbF95`*L?_nAMp|s^t$61-cowY!<~)8xLzmx0l}e_ZU"],["9_118182",4,600,4,[350,500,-1000,-1000,-1000,-1000,-1000,-1000],"c-nQ3Q4+%-2t>JvNxua>LaN^XOip&iq-mPI85I{;RD^W-W|1ClQh?xEkb7==tmq0Mob``oH(qOBmbJ$NNM|5Xql&2c?T0j0&iSHc-YtQQ?xT+`Di*OR))N;M?ZX}(7tyHrjFjP`d>#DgNNk>Xubfl#&$m%+a5Va+WP>!(`C1>#3Qzi<6Q*z5o0L+v8In&_3OD8lwN~yUsI}GBn(K#)-)4T)G*s>QYB~P"],["9_118182",5,680,4,[350,500,600,-1000,-1000,-1000,-1000,-1000],"c-mczT?)W32!p+d+GnS||LMZ~DU9_Kl3-Ax0`x}+e66^4NhZF#`T)$$S4z%7N!OaVpeiu4C#NiFargGgQPS>BMC|<n!Xy;r"],["9_118182",6,1001,4,[350,500,600,680,-1000,-1000,-1000,-1000],"c-l3Hfe8Qr2*P|s`~OMFiWb-u7>s+wv-*{wHqX<98XSSm3<G7Va&C@y3?c"]],"sharp":{"7_0102030351":[[2,902,1,1913,"c-oy)*>Qw03{^EyhE3YQ7S$x7YE5+7^6v7J$AGQ-1VBLP%jXt1r-j@SJx@}$$+ivNbrd`7#9lU5VWn;O+SE$z_ORPw#Xe8*LA91Tppqh}rGQA1Wd$Y+z+_hA!l94lSi!|~2&G=1ACJdwg(?uYYPK)AYxooyB&xp7T}<p+Rb07N_FY_IejXuaB|8dcU3dq4MeNCpUgoyG6~o<<bV{{Cy_XED=Qykbb*b<v(>O|*y$LVy!NZYzbR>}P8ub;-Y6AZD&d1;~#?dMERD|bwwzC<sD?~uE?qELj1{jVQtU}{2B9rpNa4Fc0FBiW`u?45sJ>1EJfLR=cBU%jcfJV8)tGTAiHIP)P98z7vgjt`JZ+=G)25;)2REr&#3VWVLc+C)-RmV~fZM2u`moA?=8jim9T8-kg@pWm5<<)hP4F;!M0X;Ief_zRrk9<_yUrLF7_>?RQ(8~MA?bXSB=z#N=xu;%*70>Uw@_br!f>UW8QcGNyd8ujL^w9={R~^p+$){m^jA}LV${Ubt#yLqCJ8J_apDDiXgKCPDkdX2YqHlz`U3*|%X!^(6oLY;?{SN#v20_bv|NaMTdz0R7x!t!@Mk|7L>V5z{N*Ld7kV^glNScMK"],[3,1001,1,179,"c-l>iiw(d)2tt`gZVSEcKNBg|URq4>!xLy}d>TXrJ_+x3@?jW^Ao)wipUc9UjO_oxhUhyxU4~G*C8@Hkp3`M8)0_6yKT2Dfa&`mo<tO|"]],"9_414243":[[2,625,0,93,"c-lRR0SW*x2m<{}x)&_}|FT#SOhFD6D2z4{BqE?`2yO{VMgCti#iRD_H%InxL#6xY^aEg{4vG"],[3,767,0,119,"c-l>h+YNv)3<Es`us|MWfI9n6R*{M#asIlKfyKn1>o_sZ0Q<_FH23fb@ZODN(jAC=L!|d7GPxb2k*bze4Yde8=>byQ3wH"],[4,891,0,75,"c-l?L!3_W*5JJ&kgdH%r1!(`J5uJG1$AJW(g};oDNF}{teo5I=*l@cj+|O#<?6nWbW((i"],[5,1001,0,445,"c-nPO0TO^92;(o!4}`z4|38O|1!!K^NRi1#iVzliB(L%ifUOd39$PE=Ab_WJlcE7u_VC+7K-9H=Sj`Yqf`ulgpE}jKwh3glcj}BGJM_iqqqCG-R<@q66|M@9ClgLZru;i=`RMizw)*mX#$Sfl<-z2rX*`GdoHoX=KU_CT(}r#"]],"10_4142":[[2,304,0,45,"c-muN_{RVOA`n7VMHNV^sjK}{RRc2ARn^o$Bv6f+nVC5Nbu9)A"],[3,439,0,137,"c-lRUfeFAc2n2tKZV>g|K-2x_lA4h8!~-AXfkkaUI6N2w825x1C?XKkKkJ_!n$kgldQ&bFWV=^O4YWEPWSP6ab7tn;L}W&Miy9VR"],[4,675,0,121,"c-mcx$qm3j3<BxJ273$G{yVdRl}Dt&XE=b>;ID}Q;>#y81!N{nF7oYbzdfoR(o8fL#)N8l>qF72#x4rd-1`6x1`{{"],[5,849,0,147,"c-mc!Q3}8?2t#v--N4lDzxMt&lbNm*wg(!LAOa%s<@zT*NzXJhxe@~OT{^tqFmTfpz8kIZbyT%RzEn@gA=bp4Q9L`H5by"],[6,1001,0,195,"c-mEs0S>?*2m|{U%09sU|1`1!YTOY7N-RK;xQm)RZQ%+2gn`;T#!E5uM7j+2k8HtZ0;@EVX$9(`w#_nS<=j^dg$R+07~Va9WI-<S"]],"8_31323381":[[2,683,0,111,"c-k#W2@wDw3?hULWF`>pU(AzD*$s{dFxoNY8@&$9gd{ro3NYe)Q+s;kY{c*9l-4%G>PKoVm4Tgf0V!S(PX"],[3,838,0,115,"c-l>h!41GL2m^13stbV00EPWGiwciaJz)u-48!KneQmZG*fC3C=H7=sw^nq_K|zdCI4<?Xr|HRts_Zsz7M1w|cajUu"],[4,871,0,357,"c-m!7i4nsv2-6VV0LTJBrs)3TaOJV@oKzf-g)jhxIAZ3{uKqv_@a|rSD}r7MN)1C!PSOq;6O}Ag{Q?)BzwGg(MMN8+nvA|-X65J}I>Q#+-Qe)M$+QwAdC%zVn5rE!qf2RSzQ#tstb^5>UX?yweO}jheG@-nZz*d"],[5,1001,0,245,"c-mcziwyuF2t(P$b^_RcG$P31=Ux+wmMW5Xon>+RCdie(I2<QJ_l_ao7+U%09<DzC?s0?)f}}p=#-3GeRn$zZ@r*2#7W~@P+f4EOBD("]],"8_11212223":[[2,891,0,207,"c-l2ffepYg2;zwC0&x$_GrIr3X(np1rBnbAw&*Gb?!67j^YouEV&LhSk#sMY-YEk!qy2RFCR#^AZ!Q9<nq?rAiQ&HK<21W1Uf&tatWQAk5=#B4BpWj"],[3,812,0,557,"c-m!9i4nsv2-7Y}CIC-Sy8kx10tP#2#1Vmb%mr|e*qHG#c~_3ra6Q_yb~;+T%0qX=cXyuW^p&F%l0w-?v3QB9ntD^)7{kdKqe?YioIVYjthptDobXxIK~(F5dk-LMbH5WCq)v*M`Qzk1lX2Z3>yl7q*ON39nK!9tbs>!wi0(JTI<r?)_%>n>{@m`J4*(wvGk+gO{s2PtQLF"],[4,1001,1,2795,"c-oCt33lxu2xT`(S0PE4fp0Z=>*jnWkxV@wYqT<7&=x?6p)R_~Z8G?Ll=QPQEDNvC?DcBOPeq~lJ4-A}*{|?Q3oP+nWjwjRowe2wK}V$xHbmTn_Qz<2G0tOc0IDH6`?jMP5Se}d-S=}&Pcgak=gd(8)EL_-K)j6Y#r8-HV}F-u>3>Tre8P(#il62s=QM90enEVqROC_9Lab*vCt}HB%Sc`+qkxH(S;B|-TLjDOP25b|Xw&Lyec?HCtmph!L`5DSgSCNwcZZ6eyfpo3wS0=CXKL%+`;bCI8z;h>Hu>E<zuy|XrxCfJLGAXUrV@{_1Wkc?U>%XSYeCp3I5;jEd-mN?;NEkuEA;MP-3$^b)>A#!y_r=_9tu75{P(E{Zq&Fs;AHo|$@~$MlI>#vQ3rxfNxkd5Xp`%5$cP2HP^V5eMT@t4MmJ1`$P;~(JWjavb>P&!cFgtJCwDTz9QX|Y6V;3g;K}(%kLk?%IF9pAjaS^HJ~|7pE6)MZ$OXb~xCwGGMT&al<|uoogpG*|7|(~>bDQdcVIr+6RqkSev}p2`c-cxdy0zAT)w0?d{oHR?uLqPVF;~SR>X4bUHNmK!_W@P(>Du*rK&85o8E1*hrfXIn%go#Ic)uo&8E0?%OkQ5N8TI8K4)SriT_G`b$YkKuwShYLor8K)(wk$KiJH{)b?5OOkXsd7<rdiUVljHV8a6Pj_?u%rnw4fUYn`&1QDO44OmSuqHM5?giV2sNg2)W!dq$8Q3FXP4>=*4(h}B$@L{DVWKyi!wCYeurkt*kF^E*g)a_|L+-|fYa6;k3%A_#D#zJ@UD)b*?#Hdz&!k3;6P{EcC%tmeg{NFK^Nj)?i-;~#Y|)Xx"]],"8_01212223":[[2,891,0,211,"c-l>iff2wU2m>=jH!x0s-9q=@#%lt#*9U_M3Yh&<&1>%lsA=0}$cBSF4P5T-l)d>w#swLHxP{#ip2{?1Af0q5(YCaX_I~$K*<7da)?5au)8y>|tA`wO"],[3,812,0,557,"c-m!9i4nsv2-7Y}CIC-Sy8kx10tP#2#1Vmb%mr|e*qHG#c~_3ra6Q_yb~;+T%0qX=cXyuW^p&F%l0w-?v3QB9ntD^)7{kdKqe?YioIVYjthptDobXxIK~(F5dk-LMbH5WCq)v*M`Qzk1lX2Z3>yl7q*ON39nK!9tbs>!wi0(JTI<r?)_%>n>{@m`J4*(wvGk+gO{s2PtQLF"],[4,1001,1,2795,"c-oCt33lxu2xT`(S0PE4fp0Z=>*jnWkxV@wYqT<7&=x?6p)R_~Z8G?Ll=QPQEDNvC?DcBOPeq~lJ4-A}*{|?Q3oP+nWjwjRowe2wK}V$xHbmTn_Qz<2G0tOc0IDH6`?jMP5Se}d-S=}&Pcgak=gd(8)EL_-K)j6Y#r8-HV}F-u>3>Tre8P(#il62s=QM90enEVqROC_9Lab*vCt}HB%Sc`+qkxH(S;B|-TLjDOP25b|Xw&Lyec?HCtmph!L`5DSgSCNwcZZ6eyfpo3wS0=CXKL%+`;bCI8z;h>Hu>E<zuy|XrxCfJLGAXUrV@{_1Wkc?U>%XSYeCp3I5;jEd-mN?;NEkuEA;MP-3$^b)>A#!y_r=_9tu75{P(E{Zq&Fs;AHo|$@~$MlI>#vQ3rxfNxkd5Xp`%5$cP2HP^V5eMT@t4MmJ1`$P;~(JWjavb>P&!cFgtJCwDTz9QX|Y6V;3g;K}(%kLk?%IF9pAjaS^HJ~|7pE6)MZ$OXb~xCwGGMT&al<|uoogpG*|7|(~>bDQdcVIr+6RqkSev}p2`c-cxdy0zAT)w0?d{oHR?uLqPVF;~SR>X4bUHNmK!_W@P(>Du*rK&85o8E1*hrfXIn%go#Ic)uo&8E0?%OkQ5N8TI8K4)SriT_G`b$YkKuwShYLor8K)(wk$KiJH{)b?5OOkXsd7<rdiUVljHV8a6Pj_?u%rnw4fUYn`&1QDO44OmSuqHM5?giV2sNg2)W!dq$8Q3FXP4>=*4(h}B$@L{DVWKyi!wCYeurkt*kF^E*g)a_|L+-|fYa6;k3%A_#D#zJ@UD)b*?#Hdz&!k3;6P{EcC%tmeg{NFK^Nj)?i-;~#Y|)Xx"]],"10_1181":[[2,433,0,117,"c-lQlfe`>92x6CN1I6|qj0>;+Q9uw78dovybkgWzn#=ZpA77a36@nro%uIUA4%_Z0=^Lz4k~&y}5jF"],[3,497,0,509,"c-n1Fi4nsv2-6VRz;-4G$YZqKe->YP>|WefoB@fT05}FV90x|(lylTpLMo-~qtG_mHa4bv!&z%Z^<?<2|Iu!xwRT<$_&gEK9`PKj{z3_`gXq0q;=7`%Ap2!RB&^}<PQxqwRxchp&AKFC=A1p%{Kzm|p9mD1EL3BD&J22x;b^*DB=?z}$he)dV9QZ$lzGBj{O>7cb~|^EAs>ck;`IjGdN<D"],[4,733,0,541,"c-oCmfephT4D&ApdO%6wjQxL1H7B7+>!fL>ki^7p02~*dxXOblkjk@UUhs_u5mYM6t@smHI7<NH%2I^&Zjj&l#;@V{puDa;fukL@)z%Z}{mjS=SgZo7inDLPx#)<yboKhq&1@()F;y2!A_8nM%sI1T&ak}o<hn~VejNQF4Q<>o&lqh6E+-jj#yH%Y9j>I`9tyCvhWD@@IbzPZ9arwJ@NwKZUt)pR!W*o8IWz"],[5,887,0,169,"c-mcz(Fs5?2m`ZA)CFwae=>Qo{pvd~kZ=eLjh99@--V`wf#gp{M0=AarYc?bEyCe(5_a+VB0<ZsVJ?mrv1@HnDS%X|%9ZN_ZzL2v"],[6,1001,0,73,"c-muN0D*rH5<&ra|Nbc}!-bXqDXRd1Do6xGs{;A|Aj-g+AOHYSk`_7"]],"10_3132":[[2,508,0,87,"c-l3JfepYw2m%>KaRRaX4`!ZETL?!&02Ws-5s@Ic-$JKcEIaWlH;Bsh$8D}OPqzk`X|)bQs}BA"],[3,578,0,133,"c-mEr!41GL2m?JtJ3$C^fk4=QFDvAcRy|o*IuO8y_;KA}Ye0L=Lsb!hNdL|V8oL^-BFE{TW=gGHS5%+><;){<&P?|Rz~_h&3%cDF#s"],[4,752,0,283,"c-m!*%Mrvd2t!pwI>5iXfu#S!JS*_#kmSu6fdmGEg(t_yS*28p<RBvDm5)Bgk|f4E&Z7sdZxzHJWrKf3ZFl~rGGpZe>8<xM6E)&fCo}=n;wi#6_U`8ue)NH#<eGck60Yzf)Onqb+7Brq9JK"],[5,799,0,471,"c-nPOff2+Y2xFIm3m{JM`;Wst0ejWHpEd*$Qc48)5}|iC!A$?*r{Z<h42x{{LahnndF<s8<oY_xes>=QRwAu=Kvi8yPeAXgh2G;$tTiCbLzFrMk-Cvta12zCp>qr~*SU_uJtbIAdZE#h;gAR0H=^2`bf!^@-D=Pu-{j9PcK^Kb1&FviGy"],[6,1001,0,431,"c-n1Gixq@02xFInTOf7+&3Ho6>UlPPpa~{u)=2v;f2~fLeQ)tC-Rs%Q@f18rM%c&QgPyq!Ezi4ki^oFRh(Zr~I|jc8eP9q4XRDH(Z((2vs@cD)UC<0Lc}vulSmVby%3mo{QGewslu3AlNt)<=Z>I&h60<)6t#VmZ"]],"7_0102030361":[[2,895,1,7791,"c-rk(TYBp#4AyGeWyD!W3|`F%WHC*5$T#SUxHxIg%;Sg#4Au?MFS!6n#r1Xk&?lMq)5iA+A0PPe!2^7(xQISc>&L($aw7fNwD$DrbU?Yl<#O5T-$vtBslMBUr><S3ukXB;4YsY<+vKjbslQj}eKi1cyTEqZNJ^UL2YbJn-K%+Wk>57?#XsER<|Ii5*JSs8N2VChicW*rn%r~-G?L8q>fc?3VH39PI*4t?<>b&IvNxQz?!t2oPBaT;qtgev=gr;mhO26Rai6DDhJDfbz!2Ei7c+0;O0sxb*NHb&+L^*0h-5W5J<LF3*lk`{c4q6C?KzmotoU}r-|Z&m0_>_N^aR>sr6y0FX)}{J#%|ZK*+m`H<PAP)_9(o1gPr$STU8o&nG=7A*r^_NMm!URN8=C1fg6((z=cvhf_RX9vVN4KAg^h$QFjS$uk98<^wQY}w!}Qm2QM+*4K3XE+a98vskj`04|uqElb3!GV==;y>5TQJv4q>AI0T9}wzu<j2fU1+Hlx!f&on<cQl0N4cOXyP`Lcp}9+~*!>IEIg(e^X$j8C@3URa#Ap(Wsk(07h!Xi*);bDTAFT306IKB7cULk8Ysj7t%B3*qH01%FTHw_8HzJL60dJKGc-#urLU`w>nH-WO#Y&KI!D@z;*A5(4z00CbIf2IL8&?vQ&H4bb5w#x6<lx~!q5Lny{>GplVB4M)pXmP##F*#B^T2Z#Wb?NZ|uEx`gyvNp7#O9)}YwYcy)5^z7HJj7^Fsplm*TJi^W<E_S4Us}Azb=C-{ICv4GW1Q)Il-EH!#Tln~(&m3)ksRLwL8W}`k0>}6wy^?5IK#_siLBMf=t%S)T1O~@9WxI}Tm1;3MJ1smP*&_}3|Fqe_%7a>=9_k2ug^qorMCNulIwX)_bQN50^_N3>=P~uC0=_)BK4BR7*J=m%uVNawx@QJkg12}4?lPF=}mH!E4eA{H+39pF=u?rG`lDIfk}0~skKU_>5zBQL3fJ1$HMy#c4hcasZ`&J`2i`j9`PIdg6}fzLC?lp$%BEsKxu~Y%a^t1q6dmUT45@=QC&@9pJs!Od3Vf2FUo`F0|D>nksr`6^Z2MjP`k$?gRq-bT&{w~Prtl60Ne%HDSwP6PpYlQL*L%-?a5;NPi?jLagQ9hj?tgq&>}Q{Ah9Bbj9@2m45T3@6nQ=$bnz)t*btxhJ4fCf8(RSNU<&3b`hEO2*d+&Fz9ok@XMZ{t7$&`b>lbdpgu1js=S)r4ninG|O&JL!eyL@}O~bHh%riPc5WYgLF6Q&M<dJirJvU*_AmW=x@yeDCxl`CFm0N5GM10!PLp39moH6VkCeYp$=SP+dMM$MAC0R!PQ?I??vNo<Lf&~c?t!pi2(s;iZwXm$5$*SiHZS$%{)mYb{uQ@s-b%)16Tc(^#89!UbdYKm#WiEExh6Q^)mZl2VM`$0@X{fnlJ=5o8xnPYNTF;%zg*L1yW2k98(tUWZsRn8;ag{2yF9F-L;w+t_XvSmqRS`~r>AB!kD!a)DsaBV?zB5|NV8*@@vV8^6m%yT0!ke1RKphKkmQwCYa-S0(!<T}qn9@5;*T<3{c{(Fkqha=<?V)1)PfGXnJ8Jj_t1CWTr!>P(J|1QJ*pJo6P||0U1X{6L4eP%ITcoBnHawD>k7L*_5yjS9O;mSZg?DyYDm7%*Sj$jSZ*_%>^$N$~bPEF-!Af{TK~9stbPBU6s4bo}qURVFH(JyUHEs9=9W~^!0{1o9zC`)4oPF14k3l{yXc<1Aq?hcmp2x+(d5zu?QT{7^*r#6`i0bd^tDnxW;1@K#LyZ5LzJ5thA|30~(;k=fULh;}`aO~L=0T^E=g+UN*WP(A+pct<JOVhzdQ(sEQ#XU>|Ma)?UE9Bu|Negamd26Zs{VeG*wb-?&i+E*e|&JKe*DC*@9%#AQQ;*B"],[3,938,1,205,"c-mErff2wU2m><>b_){spNVU*wP)W`LWlrO9j~jw=~u)OF|fJ1Gl)3ckKw>rSbJN%?myEhuPREaB-5~QFRTmAOxPj7u9`lMKXd2hPpxP21{duiVg"],[4,1001,1,55,"c-k$9$q@iB5Q3~m(tm-@UhyHQG|6@RxpJpLgkC^i7`Omgh7MK"]],"8_01118182":[[2,622,1,1153,"c-nnZfsw=@2&9^%jnhIRrkhLjOLiU>QIq-kHK4Evs3B^kFio3`Zo#u{+fE(3g4Sq{+jW2(!3#b?#z*H6R07Gjin`uA$f6XJ^+4gCb59az?m%ore=S7M5M%W7HetuQ?@&!~=I9wCY7s^H8{x$qM@sUMh`@bE(lOy)Ggza^yo?>X24ODtOupOg6|-P6t0m@^5{r$IXe6ZWgT?eO@>+wQg%gh>G4k?qL{3YJZ2fU^uLc7-%U<bpzDO2`Za68bbiQ{gY#x7M!&+uNF~XNjL?>qMkOm-fC(!5t4R-&4T|SQ&@muv3^JLJ`<DTru>OIf-CU2aO%WxY?xt@;OS7mVD@AZO4S)9*BP^%gvkvNsp%E}h1<()`5)Ays(QcD$06*pUdBv(@@ZRxg+I^e_!k%|zh*sAGT5&H`uhYOM"],[3,778,1,871,"c-nPP3zCH}2+L`-dy4{|W1q$QU%^=d)%TlCRVX2$79dW%VQn~<_tLqdDhuA2R5rA8S(kOH1Cwp|LW|l@xUU7&N?mgQqLsEh8+sQJ@FU<-h^T7RJE`dDU`SR0<!jSRXD}FRmW5(9c4ncWZwSLToVt`kJ`UAqMYLGK?UC`yET<qHxfAJmJWk>8=NZ3XREf+HH$-RQS>9sJt-b0^3FBR<@}>F(_4m;cPo8+nUYw??Zjn7!@w!gEXPIpqj}rM7>6U+fnK2_pfLvvd{RZ~2?<2wf{my`je){<vcm&3Hq}08{?qj$YOP|aUo@rBT)W-+h;ZBw_M&yj1Gx;5;1JIORB{_WfrDvOC(4^ACpNRZ8{s6RyhoJ"],[4,889,1,235,"c-mczfepYQ2n2r`kSPkt{v(ls+NA9v2A_*SlX#QJO!`F3#GMd`@g<3ilk@of1;JRwSX$3Q;B7Bs9J4kxitM(=-7oD@J8!HDS{Mv{N}6+aM?^Xt6XxcnJj+m1y8-zyAIJ"],[5,1001,1,73,"c-k$A!4Uv32*Q{~aR2?diZ%}*2M~N|e%o<E*9{b)ybRX%oRrk+2iq+U5d"]],"9_011191":[[2,612,1,1215,"c-nPSiIKw~4BTqsHewfI38$JE(lT>;0E;-c4*Fl102K<Sc*rMMy5%82!=gZpHeMGCcjtmTo(AKqek<e`&#HXNSf3Dc(=Knf-MAxE@XG7frmRC&Y-8s-cF`Em((Emk@{~>{!D6?lO87SUfqmbJXy2WSWRyT)2Dtm_3*v1lAXZHT=z--WlZnBmb4nt^?Up`}+Hnxv%L0mHatLod0uCDa(Hdws9e7Cttv+qjrZvu^9qTkqx&SLN=90Y*8&7rKNCGN{H%z{H>K2LDPIY=`=at3=WMhV5tVrwc`<sL`HNRb04-0ped=>)#$QzGwyw6|AxeF>gnj>HOTX6mlT$N(J)XdNixm?wX>JVOTWg0Fi8!e^CaZADHqqC0rYOX!|R4tosN77Y?hM81L{|{EFCz|gKkMNEr<uc!Z;}6P~9I5"],[3,739,1,1109,"c-n1K339|B4AW~u`io%GXS4y*|34v9%RtUm7O;(wkC_FC9XEve8NnXrX`0-eFx_sr&6vW7P9cPD&UnLOUpp!Gbs{Z4L-_RKlZf+{h8PiT`RP^^;T;z97vou|Eip&lYNCKDcXIezbkNlAwCP540je(XsnY_|Q^f8^h+KWsOTKrlmbdwqC~2}>(xB@7Mb8}X3FE^TIr~w)u;k4+iahf+u(IUcx5iIWN(stJyq?}oFBH-RZF;nXxjK3Vd>;Mf_I@vy3Ele8qZ4+iDUGVlN}c@e1JKbDr%FSOt?B2tVO`hkE9YFwO5_72!(w?IUMZ!WKtZiQg~g0>`n0S48#ddweWV~t9!}2YFk4ftd`sVejVg6r0l!7=o<&QeII4x~wv~FqygMv5?wdA$rnB*|&osb786^Htyc_f>a2l`z(BBW8TFRmN$j_5?bNvH9d9*("],[4,842,1,315,"c-mc!3l0Mz2nFA1KzoTIu=l@_DIeQ(cZep84+N5pe|8q#6!SQSaDT}>F@@yHF_#;UotPyjh`9M>c?|UQlYxAiuL{J1bx>7%%OPzaMIALDbhzH4W^UfMU)PpZX=oJ?@rCLIJ(3?JR=CTO)&2MXY(K;6Da-"],[5,935,1,125,"c-l>jiw%H43__Wvv{QJ|{Z}G_pD0aQ!XpJD{dTTYg-;YwDB8Wzq(>I%sAa&1u_Mi8@~7J_z=e_4er)TW6M~}@&H"],[6,1001,1,47,"c-muN0D*rH@*kZ32Nnd98fxl5@K2pVT|?vFKXm{$3l5e"]],"9_313233":[[2,563,1,57,"c-kF`!3_W~2m+a=pkwI%D;cRgjw1mW{Fu*0@*G1&+7l4s9tx!-kE-qk2Z{+K"],[3,763,1,83,"c-l>g$q@h`3<9Y}ay1eAuPLLM_;3dvEI?EE2`XwWf=_suQz&8{<9e&9%`e)`%zd*DOI-;h"],[4,788,1,2173,"c-oaziE+dr3{*9-T?N=l7m!q=X0Az1^dTPmGL!Z32`sHv_y7b1BWNR<EdxF_fNl510mpGa`2ib0`)JzvdFzrL@^53;f_*ZFn|<Gp{V-yqr^Mhcr<}8!viCV~@)@;dF~fNRH^y~d*Y)|8WqrXVc5*?e2LMV2NJHFMn9nxmr~IzLAA3`$-AhX8_C|8DJs(f0tuz*=pzG7pk$hyPE6&W?t-PR_1cR8Rw-suqlWLfK2FVg;^}#oCZbIiAqZHuO#?-iig+S|An2QV!neiUaNV>4kp!+>4K9t3vGqKhxt(2-ztM8ko=*$;7wpPF8`To&cN8*bnCggX89vBt>6<?J)k@MvUC!l=FV6@lj0MXDCqWFMm`IO60@iJ=S+6F<W_4ZO}9P9IqP%YI*X+j%YQ?exkQqRz-^MU0?-XhPzl(19xO8bS;Q5AW<6#Z<_bU~r_Rr8rEVMZ%p%dWU|?H;w;qVbUwh=c$LIH3P)t^Zz#_6=}vC%G*zJDzNRp~q5>3+5=gk7mah{~7O%akUdzZ_HRLr0Mp`gV<OapV7T(C7WcYFgiatBpI)P=j%sta;fzp@rsE3W%AfC@qs8Vje&5TS$M#nMc2LADEv=sG_on9xyBwns!X`n7IEbg5=}Scx!%w;8SrA<#+RXu|Hm)A)fYh"],[3,904,0,689,"c-nnV+Y!Ss2-6VRz}~<fBOavt|L2Mj#$4O099}{|0LO!f7cL~4p?82*Su{pt#h-3xr*&^8+j}Y{wwf~OTB?p5AK->j01POb%xM#t26lv5>q#@_i9ruOnfab)9FiArT#V_kuT4J`&+&q|v$Miz?C`&!`%LctSY|N4C|*|4pD6ak?AP9cci6KJd$p<qae)=JKmQNk!*|C+VfGzAxb!D6tb3VD^7_IX1u$5P"],[2,804,0,421,"c-mb~+ZDwi2+I(6gW?9Vh8?8)|K?l>T0M<M!dn2ui{GnwU6+{wwzDu6^;X+#j#9!Zhjz4ZkI!*&X`FMFD{HMasZYFr03-o-vQ#3KGa0Iv=dO%H7R#!-GmZ*_9$WNB*WQk`W7aCdco|#w4^DJC$3iG>Pr&Ki(J+z`M-m*An_7{<v-NrYJ}Oax"],[3,912,2,839,"c-oDRff0is3;=%%mmrS8K+Mv4du@P_py2r`knjltd@+t=EJ-Pe2m=4nkui^~C`50n=#ezEu)Vf7xziaZXYN1_XrzLVZPier<}C8E9+UCJf@)X;?_sOH6_4ZrE9BzGzq<KV%Hdvlr|(Xks;B(uU$(G#-q1Xjeaf;2m#;iH@35POsAvRh*({&E`gVoDC-4KMqMm2"],[5,809,1,2541,"c-oy*33kLF2<0?QdWym6F>r3vbNkAsf-#-GVvIX{J}7`l3x8>Q&*eB^FQ5Fiwp%$s&m8TH%jYTeycpQZ$Dww)9%oj4x`Ffa9AH<Czgxh<zXuD-Km<_RQcB)gv`T^J^9u?e;63Hp5@EksTIg)cYHxR?DMtR;7~?tAvwdgren)I`?Quoc{)9RJbGvsj+pv$}d>Y}XUa*OO76**}Ma$NmCyNHaTJ3T)bOw7|49}f^&3$>t1Kv#FO3*^rwD5*ygqxgYN><hGJmO|PaE!*<$ZEt#%9{*3WM4m5x|4Pp>^=y)jko|2qioV^wbfdQYZc_Ypq>7=Qio^N$|7N2wT6|v&-B)zFs#F{H&^GN`bn57VQ90}EbJNe{9tDZmTWPd5WrYVb$IT8rNg|KHc@4jbdItxlOSx;fDbDNb!c|w!)x2S?tZ;qRf>yPHy)#o**9%r1x$&yuP#Bkia>`%Y>)k9Yg!q&uTjo1HRt?jod82KG4@@TIF6_hk>4+Z_&(S)ha}*g9LRhOdX21uMRrCIj0s3-8FeOqRduBrGjZl?%+=n_?opnAw0qo@e1*o$CFi#hxe>h|p2=$-E5CYa<nQ!R_lqDs2{G-uWm#q(HD1DwBclxtyEQ#Qb{P;b*Nw;HmDuvI9lN&ft;JpQgq#o01vyCbnIVWTPlyJrw43wqg7N)N`2n6@^lA"],[6,865,1,391,"c-n1G!4be92xA-U6v7_ee+;fcP}FPu#3TeIDwx@1v}k~@d!RL<2hQbjbhMgbZU~$4nJvy-r5lHV9S}?+YvNe0PPIdng&~S4sl#XRH8&KpYO1QxNBr;f@UrhGk&`scP$(B4kI9OSZHYJW0m(>4*8"],[7,1001,1,45,"c-ke2#}NPk41(Ck>^~rv#!Cc{LwAVpiMf}WlBF6jJ`Qg"]]}}
    return capsproof0(data,True)

if __name__ == "__main__":
  check_reshetov()
  print("Height and diameter", diameter_nine(), flush=True)
  verify11()
  verify12()
  verify_cut12()
  print("Low angle regions verified.",flush=True)
  verify8()
  print("Depth eight checks passed.",flush=True)
  checkdual()
  print("Arm checks passed.",flush=True)
  _,_,covered=cap_paths_proof()
  verify_paths12(covered)
  print("All 4766 rooted trees on twelve labels excluded.",flush=True)


# Further results for thirteen faces. See README.md for chart, geometry and proof.
# Original additions by ilyaVozniy with OpenAI Codex. Apache-2.0.
# Session label supplied by the contributor: GPT-6.3 Astra Persistent.
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, comb
import math
import itertools
import json
import lzma
import base64

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def cross(a,b):
    x,y,z=a
    u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def det(a,b,c):
    return dot(a,cross(b,c))
def minus(a,b):
    return tuple(s-t for s,t in zip(a,b))
def hull(face,normal):
    k=max(range(3),key=lambda j:abs(normal[j]))
    i,j=(k+1)%3,(k+2)%3
    if normal[k]<0:i,j=j,i
    pts=sorted(face,key=lambda t:(t[i],t[j]))
    def chain(pts):
        st=[]
        for c in pts:
            while len(st)>=2:
                a,b=st[-2:]
                if (b[i]-a[i])*(c[j]-a[j])>(b[j]-a[j])*(c[i]-a[i]):break
                st.pop()
            st.append(c)
        return st[:-1]
    return chain(pts)+chain(pts[::-1])

def verify(rows):
    if any(len(row)!=4 or not all(type(k)==int for k in row) or row[3]<=0 for row in rows):raise ValueError("integer planes with positive offsets required")
    n=len(rows)
    A=[tuple(row[:3]) for row in rows]
    H=[row[3] for row in rows]
    if any(dot(a,a)==0 for a in A) or len({tuple(Q(k,h) for k in a) for a,h in zip(A,H)})!=n:
        raise ValueError("degenerate or duplicate plane")
    # Positive spanning: for each independent pair its orthogonal
    # line has both signs on the normals. No recession ray can remain.
    rank3=False
    for a,b in combinations(A,2):
        u=cross(a,b)
        if not any(u):continue
        s=[dot(u,c) for c in A]
        if not min(s)<0<max(s):raise ValueError("unbounded half-spaces")
        rank3=True
    if not rank3:raise ValueError("not full rank")
    pts=set()
    for i,j,k in combinations(range(n),3):
        a,b,c=A[i],A[j],A[k]
        d=det(a,b,c)
        if d==0:continue
        t=tuple((H[i]*x+H[j]*y+H[k]*z)*(1 if d>0 else -1) for x,y,z in zip(cross(b,c),cross(c,a),cross(a,b)))
        if all(dot(t,q)<=abs(d)*h for q,h in zip(A,H)):
            pts.add(tuple(Q(t0,abs(d)) for t0 in t))
    V=sorted(pts)
    edges={}
    faces=[]
    volume6=0
    M=[0]*3
    for i,(a,h) in enumerate(zip(A,H)):
        xs=[v for v in V if dot(a,v)==h]
        poly=hull(xs,a)
        if len(poly)<3 or len(poly)!=len(xs):raise ValueError("missing or degenerate facet %d"%i)
        face=[V.index(p) for p in poly]
        faces.append(face)
        for u,v in zip(face,face[1:]+face[:1]):
            edges[u,v]=edges.get((u,v),0)+1
        for b,c in zip(poly[1:-1],poly[2:]):
            w=det(poly[0],b,c)
            if w<=0:raise ValueError("orientation error")
            volume6+=w
            for k in range(3): M[k]+=w*(poly[0][k]+b[k]+c[k])
    if not all(x==1 and (v,u) in edges for (u,v),x in edges.items()) or len(V)-len(edges)//2+n!=2:raise ValueError("surface error")
    G=tuple(x/(4*volume6) for x in M)
    hh=[h-dot(G,a) for h,a in zip(H,A)]
    if not min(hh)>0:raise ValueError("exterior centroid")
    signs=[]
    for i,a in enumerate(A):
        m,j=max((hh[i]*dot(a,b)/(hh[j]*dot(a,a))-1,j) for j,b in enumerate(A) if i!=j)
        if m==0:raise ValueError("boundary projection")
        signs.append((m,j))
    return dict(V=V,F=faces,G=G,volume=volume6/6,signs=signs,stable=[i for i,(m,j) in enumerate(signs) if m<0])
def require(c):
    if not c:raise ArithmeticError("cut certificate failed")
def val(co,t):
    y=Q(0)
    for k in reversed(co):y=y*t+k
    return y
def bernstein(co):
    n=len(co)-1
    return [sum(co[i]*Q(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]
def fit_cut(rows,cut,second,verbose=True):
    # Input numbering is zero based and refers to the 14-plane list.
    retained=[i for i in range(len(rows)) if i!=cut]
    B=verify([rows[i] for i in retained])
    E=verify(rows)
    require(len(rows)==14 and len(B['V'])==22 and len(E['V'])==24)
    require([retained[k] for k in B['stable']]==[0,second] and E['stable']==[0])
    A=[tuple(row[:3]) for row in rows];H=[row[3] for row in rows]
    n=A[cut];h=H[cut]
    extra=[v for v in B['V'] if dot(n,v)>=h]
    require(len(extra)==1)
    v=extra[0];b=dot(n,v)
    require(b>h)
    new=[E['V'][j] for j in E['F'][cut]]
    require(len(new)==3 and set(B['V'])-{v}==set(E['V'])-set(new))
    eta=abs(det(*[minus(q,v) for q in new]))/(6*B['volume'])
    require(eta==1-E['volume']/B['volume'] and 0<eta<1)
    c=tuple((v[k]+sum(w[k] for w in new))/4 for k in range(3))
    require(all(B['G'][k]-eta*c[k]==(1-eta)*E['G'][k] for k in range(3)))
    # Multiply the h_i(t) of the planes centred at G(t) by 1 - eta t^3.
    co=[]
    for i,a in enumerate(A):
        m=b if i==cut else Q(H[i])
        z=h-b if i==cut else Q(0)
        q=[m-dot(a,B['G']),z,Q(0),eta*(dot(a,v)-m),eta*(dot(a,minus(c,v))-z)]
        require(min(bernstein(q))>0)
        co.append(q)
    def score(i,j):
        return [s*dot(A[i],A[j])-t*dot(A[i],A[i]) for s,t in zip(co[i],co[j])]
    for j in range(len(rows)):
        if j: require(max(bernstein(score(0,j)))<0)
        if j not in (cut,second):require(max(bernstein(score(second,j)))<0)
    blockers=[]
    for i in range(1,len(rows)):
        if i==second:continue
        p=next(j for j in range(len(rows)) if j!=i and min(bernstein(score(i,j)))>0)
        blockers.append((i,p))
    P=score(second,cut)
    require(val(P,0)<0<val(P,1))
    require(min(bernstein([i*P[i] for i in range(1,5)]))>0)
    l,r=Q(0),Q(1)
    for _ in range(90):
        m=(l+r)/2
        if val(P,m)<0:l=m
        else:r=m
    if verbose:
        print("stable labels before and after the cut:",[0,second],E["stable"])
        print("throughout: positive blocker pairs",blockers)
        for tag,u,w in (("t_critical",l,r),("critical volume fraction",eta*l**3,eta*r**3),("full volume fraction",eta,eta)):
            print(tag, (u*10**17).__floor__(), (w*10**17).__floor__()+1,"units of 1e-17")
    return l,r,eta,B,E
def radius2(rows,d):
    A=[tuple(row[:3]) for row in rows]
    H=[row[3] for row in rows]
    G=d['G']
    R2=max(dot(minus(x,G),minus(x,G)) for x in d['V'])
    h=[v-dot(G,a) for v,a in zip(H,A)]
    candidates=[]
    for i,a in enumerate(A):
        c=[]
        for j,b in enumerate(A):
            if i==j: continue
            k=Q(dot(a,b),dot(a,a))
            t=tuple(y-k*x for x,y in zip(a,b))
            slack=h[j]-h[i]*k
            n=dot(t,t)
            if not n:
                if slack<=0:raise ValueError("parallel violation")
                continue
            if i in d['stable'] or slack<0:
                c.append((slack*slack/n,i,j,tuple(x*slack/n for x in t)))
        candidates.append((min if i in d['stable'] else max)(c))
    low,i,j,delta=min(candidates)
    Y=tuple(g+x for g,x in zip(G,delta))
    if not all(dot(Y,a)<h0 for a,h0 in zip(A,H)):raise ValueError("mass leaves solid")
    u=tuple(y+(H[i]-dot(Y,A[i]))/dot(A[i],A[i])*x for y,x in zip(Y,A[i]))
    if not all(dot(u,a)==h0 if k in (i,j) else dot(u,a)<h0 for k,(a,h0) in enumerate(zip(A,H))):raise ValueError("not attained on edge")
    return low/R2,i,j

TRUNC = [[0, 0, 1, 1],
 [-45721660612712, -262688773, 70235973733326, 100000000000000],
 [-64491100362454, -376255641, 39891080923450, 100000000000000],
 [-68936139069306, -233725209, 10386436030189, 100000000000000],
 [-62089840402171, -2009535012, -16067885783759, 100000000000000],
 [-46551791100832, 2814477894, -36102624685997, 100000000000000],
 [-29093641093359, -4054544620, -46926141475161, 100000000000000],
 [45928041730174, 272827616, 69763099488229, 100000000000000],
 [64488437170545, 392198955, 39327119491986, 100000000000000],
 [68743764762672, 306594501, 9962826881223, 100000000000000],
 [61829667054419, 1978812295, -16285706608432, 100000000000000],
 [46853213029907, -2037106295, -35855371025279, 100000000000000],
 [22032762500182, -1470312317, -19502171919374, 50000000000000],
 [28418965166357, 4081353461, -48224603111038, 100000000000000]]

ROBUST = [[0, 0, 1, 1],
 [-44701987207223, -123408829100, 71341416588634, 100000000000000],
 [-63650904388621, -152516808973, 42100019952295, 100000000000000],
 [-68995441391820, -234986018759, 13522101232361, 100000000000000],
 [-63581685092887, -1539809663790, -12581345571087, 100000000000000],
 [-49304819758104, 2744651867031, -33136416835823, 100000000000000],
 [-32201975542591, -3866620724280, -44702870720085, 100000000000000],
 [43907190663145, 178610272735, 72938567662729, 100000000000000],
 [63266882050357, 248457409205, 45417892366073, 100000000000000],
 [70120087804872, 302327245360, 18560811220789, 100000000000000],
 [67483927504112, -237825501961, -6519717473494, 100000000000000],
 [56824461048322, 2176192499229, -27741390151846, 100000000000000],
 [39780784010104, -3071683470517, -42929209708759, 100000000000000],
 [22047451443142, 3940484867992, -50040008553465, 100000000000000]]

# NEW from green87945, PR #261116, Apache-2.0, now with explicit offsets.

COMPARED = [[438216, 19484596, -1176459, 10000000],
 [181754, 14731504, 7697972, 10000000],
 [-1376, 9598392, 11794280, 10000000],
 [-135515, 4446415, 13445819, 10000000],
 [-340470, -469455, 13224957, 10000000],
 [79592, -4740740, 11407746, 10000000],
 [-944097, -7880347, 8243457, 10000000],
 [463012, -9505058, 4901160, 10000000],
 [464405, 13371232, -9550008, 10000000],
 [405130, 7449182, -12898317, 10000000],
 [284829, 1817876, -13603840, 10000000],
 [-105511, -3198709, -12247342, 10000000],
 [584409, -7052276, -9205710, 10000000],
 [-823827, -9075881, -5764859, 10000000]]

# A separate local analysis, with a different scale from the inherited replay.
"""Exact local analysis, with scaled integers and outward error bounds."""
from fractions import Fraction as Q
import numpy as np
S=10**30
def check(c,why="verification failure"):
    if not c:raise ArithmeticError(why)
class Ball:
    """(a +/- b)/S, either one number or a whole array of integer balls."""
    def __init__(self,a,b=0):
        self.a=a;self.b=b
    def __add__(x,y):
        if not isinstance(y,Ball):y=Ball(S*y)
        return Ball(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return Ball(-x.a,x.b)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return y+-x
    def __mul__(x,y):
        if not isinstance(y,Ball):return Ball(x.a*y,x.b*abs(y))
        return Ball(x.a*y.a//S, (abs(x.a)*y.b+(abs(y.a)+y.b)*x.b)//S+2)
    __rmul__=__mul__
    def inv(x):
        check(abs(x.a)>x.b,'division by interval containing zero')
        a=S*S//x.a
        return Ball(a,max(a-S*S//(x.a+x.b),S*S//(x.a-x.b)-a)+1)
    def __truediv__(x,y):return x*(y.inv() if isinstance(y,Ball) else Ball(S*y).inv())
    def __rtruediv__(x,y):return x.inv()*y
    def __getitem__(x,i):
        return Ball(x.a[i],x.b[i] if isinstance(x.b,np.ndarray) else x.b)
    def outer(x,y):
        return x[:,None]*y[None,:]
    def lo(x):return x.a-x.b
    def hi(x):return x.a+x.b
    def size(x):return abs(x.a)+x.b
def cat(arr):
    return Ball(np.array([x.a for x in arr],dtype=object),np.array([x.b+0*x.a for x in arr],dtype=object))
def intval(v):
    check(type(v) is int)
    return Ball(v*S)
N=36
K=23
Z1=Ball(np.zeros(N,dtype=object))
Z2=Ball(np.zeros((K,K),dtype=object))
class AD:
    def __init__(self,x,d=Z1,h=Z2):
        self.x=x;self.d=d;self.h=h
    @classmethod
    def variable(cls,x,i):
        d=np.zeros(N,dtype=object);d[i]=S
        return cls(x,Ball(d))
    def __add__(x,y):
        if not isinstance(y,AD):return AD(x.x+y,x.d,x.h)
        return AD(x.x+y.x,x.d+y.d,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return AD(-x.x,-x.d,-x.h)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return y+-x
    def __mul__(x,y):
        if not isinstance(y,AD):return AD(x.x*y,x.d*y,x.h*y)
        t=x.d[:K].outer(y.d[:K])
        return AD(x.x*y.x,x.d*y.x+y.d*x.x,x.h*y.x+y.h*x.x+t+Ball(t.a.T,t.b.T))
    __rmul__=__mul__
    def inv(x):
        u=x.x.inv()
        z=x.d[:K]
        return AD(u,-x.d*(u*u),(z.outer(z)*(u*2)-x.h)*(u*u))
    def __truediv__(x,y):return x*(y.inv() if isinstance(y,AD) else intval(y).inv())
    def __rtruediv__(x,y):return x.inv()*y

def dot(a,b):
    return sum(k*v for k,v in zip(a,b))
def cross(a,b):
    x,y,z=a
    u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def det(a,b,c):return dot(a,cross(b,c))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def normals(t):
    # v_i is dimensionless up to the factor 10^8.
    a=[(0,0,1)]
    idx=12
    for j,(x,b,z) in enumerate(BASE[1:],1):
        if j not in GAUGE:b=t[idx]*10**8+b;idx+=1
        v=tuple((c if isinstance(c,AD) else AD(intval(c)))*Ball(10**22)
                for c in (t[j-1]*z+x,b,z-t[j-1]*x))
        parent=a[PARENT[j]]
        def ip(u,v):
            return u[0]*v[0]+u[2]*v[2]+t[23]*u[1]*v[1]
        q=ip(parent,v)/(ip(v,v)*(t[22]+t[23+j]))
        check(q.x.lo()>0)
        a.append(tuple(q*k for k in v))
    return a
def vertices(a):
    vv=[]
    for i,j,k in TRIPLES:
        c=cross(minus(a[j],a[i]),minus(a[k],a[i]))
        t=1/dot(c,a[i])
        vv.append(tuple(t*v for v in c))
    return vv
def moments(vv):
    w=0
    M=[0,0,0]
    for f in FACES:
        a=vv[f[0]]
        for k in range(2,len(f)):
            b,c=vv[f[k-1]],vv[f[k]]
            q=det(a,b,c)
            check(q.x.lo()>0,'wrong orientation')
            w+=q
            for j in range(3): M[j]+=q*(a[j]+b[j]+c[j])
    return [t/(4*w) for t in M]
def evaluate(u,geometry=False):
    a=normals([AD.variable(v,i) for i,v in enumerate(u)])
    v=vertices(a)
    if geometry:
        aa=[tuple(c.x if isinstance(c,AD) else intval(c) for c in row) for row in a]
        for j,t in enumerate(TRIPLES):
            check(len(set(t))==3)
            for i,b in enumerate(aa):
                if i not in t:check(dot(b,[k.x for k in v[j]]).hi()<S,'vertex leaves the proposed type')
        for i,f in enumerate(FACES):
            check(len(f)==len(set(f)) and len(f)>=3)
            check(set(f)=={j for j,t in enumerate(TRIPLES) if i in t})
            for k,idx in enumerate(f):
                check(len(set(TRIPLES[idx])&set(TRIPLES[f[k-1]]))==2)
        check(len(TRIPLES)==len(set(TRIPLES))==22 and all(tuple(sorted(t))==t for t in TRIPLES))
        check(len(FACES)==13)
        for i in range(1,13):
            def ip(q):
                p=aa[i]
                return p[0]*q[0]+p[2]*q[2]+u[23]*p[1]*q[1]
            for j in range(13):
                if i!=j and j!=(PARENT[i]):
                    check((ip(aa[j])-ip(aa[i])*u[22]).hi()<0,'unexpected parent')
            check(aa[i][2].hi()<S*9//10)
    return moments(v)

def inverse_midpoint(M):
    n=len(M)
    a=[[Q(k,S) for k in row]+[Q(int(i==j)) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        k=next(j for j in range(i,n) if a[j][i])
        a[i],a[k]=a[k],a[i]
        a[i]=[t/a[i][i] for t in a[i]]
        for j in range(n):
            if j!=i:
                a[j]=[t-a[j][i]*v for t,v in zip(a[j],a[i])]
    return np.array([[round(k*S) for k in row[n:]] for row in a],dtype=object)
def residual(u):
    X,Y,Z=evaluate(u[:23]+[Ball(0)]*13)
    L=Z+X*u[23]+Y*u[24]
    f=cat([L.d[i] for i in range(22)]+[X.x,Y.x,Z.x])
    A=[cat([L.h[i,j] for j in range(23)]+[X.d[i],Y.d[i]]) for i in range(22)]
    A.extend(cat([r.d[j] for j in range(23)]+[Ball(0),Ball(0)]) for r in (X,Y,Z))
    return f,cat(A)
def root():
    z=np.array([v*10**9 for v in GUESS],dtype=object)
    f,J=residual([Ball(k) for k in z])
    z=z-(inverse_midpoint(J.a)@f.a)//S
    f,J=residual([Ball(k) for k in z])
    B=inverse_midpoint(J.a)
    radius=10**10
    box=[Ball(k,radius) for k in z]
    _,M=residual(box)
    # Norms use the integer scale S^2 for both the correction and derivative.
    shift=max(abs(B@f.a)+abs(B)@f.b)
    defect=max((abs(np.eye(25,dtype=object)*(S*S)-B@M.a)+abs(B)@M.b).sum(axis=1))
    check(shift*S+defect*radius<radius*S*S,'contraction')
    return box
def positive(H):
    # Sufficient test for a symmetric interval matrix by diagonal perturbation.
    c=(H.a+H.a.T)//2
    b=np.maximum(H.b,H.b.T)+abs(H.a-H.a.T)
    A=c-np.diag(b.sum(axis=1))
    d=1
    while len(A):
        t=A[0,0]
        if t<=0:return False
        W=A[1:,1:]*t-np.outer(A[1:,0],A[0,1:])
        check((W%d==0).all(),'exact division')
        A=W//d
        d=t
    return True
def penalty(box,t,s,m,h):
    u=[Ball(k.a,k.b+t) for k in box[:22]]+[Ball(box[22].a,box[22].b+s),Ball(m//2,m//2)]+[Ball(h//2,h//2)]*12
    X,Y,Z=evaluate(u,True)
    P=Z+X*box[23]+Y*box[24]-(X*X+Y*Y)*5
    return P


CASES = [
{'id': 12232, 'gauge': (1, 6), 'parent': [-1, 0, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (46154574, 0, 69693855), (64830846, 39458, 39131502), (69093414, -1703714, 9520905), (61998286, 18088529, -16993815), (46147416, -33911189, -37005397), (28133416, 43000000, -47779063), (-46154566, 0, 69693872), (-64830867, -39641, 39131319), (-69093293, 1704943, 9520479), (-61998011, -18089316, -16994154), (-46147326, 33911135, -37005442), (-28133454, -42999895, -47779050)], 'guess': [396681507684691, 1678934024079074, 3171309836436680, 3380939916574416, 796737374605686, -146991428055369, -588764891151131, 533330827626724, 2642558175633748, 2835710594654141, 748603846381715, -562542009637208, 1514556957565746, -3931491900705649, 5800402614670379, -427828568154958, -96742, 315843647344857, -8402003250126592, 2563719689280913, 726696127727144, -1112652906740753, 997410617843265961984, -262947, -42807], 'tr': [(9, 10, 11), (8, 9, 10), (8, 9, 11), (10, 11, 12), (7, 8, 11), (7, 8, 10), (7, 10, 12), (0, 7, 12), (0, 7, 11), (6, 11, 12), (0, 6, 11), (0, 5, 12), (5, 6, 12), (0, 1, 5), (0, 1, 6), (1, 4, 6), (1, 2, 4), (1, 2, 5), (4, 5, 6), (2, 3, 5), (2, 3, 4), (3, 4, 5)], 'faces': [[7, 11, 13, 14, 10, 8], [13, 17, 16, 15, 14], [17, 19, 20, 16], [19, 21, 20], [21, 18, 15, 16, 20], [11, 12, 18, 21, 19, 17, 13], [12, 9, 10, 14, 15, 18], [4, 5, 6, 7, 8], [1, 5, 4, 2], [0, 1, 2], [3, 6, 5, 1, 0], [9, 3, 0, 2, 4, 8, 10], [11, 7, 6, 3, 9, 12]]},
{'id': 11854, 'gauge': (1, 12), 'parent': [-1, 0, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (-46914199, 0, 67847845), (-64871729, -36534, 35143166), (-66704127, -9446602, 3453881), (-55752094, 27831483, -23253693), (-39594828, -39027595, -39625325), (45731368, 137146, 70711157), (64716224, 199078, 41546498), (70313570, -177242, 13517794), (65736694, -9083365, -12197735), (52965439, 23920151, -33020768), (34310860, -36029851, -46879998), (15501348, 43000000, -52588157)], 'guess': [2210547280032284, 3800122091193380, 6043697572909106, 4932297564027597, 2909781077075488, 117536747669561, 1453384786599768, 156989419557267, 983542016738883, 2812324691753804, 1396305729138623, 2284764378964634, 3688049624484168, 18779488210525744, -3128915806713708, -1271335088757467, 1720490303402646, 3615117218856858, 10792849369522264, 1069923620454517, 7257427725067991, 262198641058011, 997135875673055297536, 94179067580546121728, 1157022982855505152], 'tr': [(2, 3, 4), (3, 4, 5), (1, 2, 4), (1, 2, 3), (1, 3, 5), (4, 5, 12), (0, 1, 5), (0, 1, 4), (0, 4, 12), (5, 11, 12), (0, 5, 11), (0, 6, 12), (0, 6, 11), (10, 11, 12), (6, 10, 12), (6, 7, 10), (6, 7, 11), (9, 10, 11), (7, 9, 11), (7, 8, 9), (7, 8, 10), (8, 9, 10)], 'faces': [[6, 10, 12, 11, 8, 7], [2, 3, 4, 6, 7], [0, 3, 2], [1, 4, 3, 0], [5, 1, 0, 2, 7, 8], [10, 6, 4, 1, 5, 9], [11, 12, 16, 15, 14], [16, 18, 19, 20, 15], [19, 21, 20], [18, 17, 21, 19], [17, 13, 14, 15, 20, 21], [10, 9, 13, 17, 18, 16, 12], [9, 5, 8, 11, 14, 13]]},
{'id': 10921, 'gauge': (1, 12), 'parent': [-1, 0, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (-47896814, 0, 65160561), (-64483737, 179678, 29375075), (-62240208, 20861154, -4538008), (-49561850, -35061490, -27671949), (45702537, 286498, 70912662), (64698125, 385342, 42536222), (70905198, 228495, 15653371), (67853519, 3377927, -9069587), (57163409, -15446169, -29969048), (40841858, 28395509, -45062453), (20748718, -37733832, -53133135), (1992105, 43000000, -54022873)], 'guess': [28892414234061312, 63337596555964048, 80607396790776400, 50951971791591736, -7287211221707652, 1603416878687275, 27784816579965564, 57129620629725712, 69667926398093432, 63862418566572552, 64096761219506728, 60025176983698960, 82681870470507424, -46875309281557352, 39602921813066752, 3927533993187273, 14705174025503290, 15242633169369718, 70261498203506008, -69808943581855224, 33124178382333140, -18323611212855652, 996338275086455144448, 194878461922586918912, 3038072746584703488], 'tr': [(2, 3, 4), (3, 4, 12), (1, 2, 4), (1, 2, 3), (4, 11, 12), (0, 1, 4), (0, 1, 3), (0, 3, 12), (0, 4, 11), (10, 11, 12), (0, 5, 12), (0, 5, 11), (9, 10, 11), (5, 10, 12), (5, 6, 10), (5, 6, 11), (6, 9, 11), (6, 7, 10), (6, 7, 9), (8, 9, 10), (7, 8, 10), (7, 8, 9)], 'faces': [[5, 8, 11, 10, 7, 6], [2, 5, 6, 3], [0, 2, 3], [1, 0, 3, 6, 7], [4, 8, 5, 2, 0, 1], [10, 11, 15, 14, 13], [15, 16, 18, 17, 14], [18, 21, 20, 17], [21, 19, 20], [16, 12, 19, 21, 18], [12, 9, 13, 14, 17, 20, 19], [8, 4, 9, 12, 16, 15, 11], [4, 1, 7, 10, 13, 9]]},
{'id': 9021, 'gauge': (1, 12), 'parent': [-1, 0, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (-48980947, 0, 61423600), (-62879563, 11883328, 21203038), (-57258279, -30036090, -10624393), (46101099, 286911, 70212881), (64812347, 361699, 42063762), (71036577, 268407, 15967994), (68676195, 574293, -7788799), (59278896, 9400613, -28244524), (44469129, -21092517, -43731236), (26115593, 31957684, -53078098), (5746171, -39314504, -55457756), (-11964491, 43000000, -51613361)], 'guess': [-281402937172503, -1886310700504633, 392642443993207, 1020426952521107, 1055337217178579, 1420302555678954, 2137262610590436, 3284325916526029, 3712731518602960, 3904706432702784, 2301678911587035, -411866996209326, 1040386841770303, -1769086659277537, 511056710065845, 981720546655835, 1660631811286449, -787006501424994, 10152900294073636, -1695959713987810, 3462795936966459, -973876490257382, 995198947657568092160, 310029847560660647936, 4864435075686420480], 'tr': [(2, 3, 12), (1, 2, 3), (3, 11, 12), (0, 1, 3), (0, 1, 2), (0, 2, 12), (10, 11, 12), (0, 3, 11), (9, 10, 11), (0, 4, 12), (0, 4, 11), (4, 10, 12), (8, 9, 10), (4, 5, 10), (4, 5, 11), (5, 9, 11), (5, 6, 10), (5, 6, 9), (7, 8, 9), (6, 8, 10), (6, 7, 8), (6, 7, 9)], 'faces': [[3, 7, 10, 9, 5, 4], [1, 3, 4], [0, 1, 4, 5], [2, 7, 3, 1, 0], [9, 10, 14, 13, 11], [14, 15, 17, 16, 13], [17, 21, 20, 19, 16], [21, 18, 20], [18, 12, 19, 20], [15, 8, 12, 18, 21, 17], [8, 6, 11, 13, 16, 19, 12], [7, 2, 6, 8, 15, 14, 10], [2, 0, 5, 9, 11, 6]]},
{'id': 5888, 'gauge': (1, 12), 'parent': [-1, 0, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (-49537334, 0, 58970482), (-61346614, -17042967, 16510696), (47118017, -2360901, 67874739), (64920961, -3313883, 39360089), (70368485, -3692095, 13864747), (67829917, -3513506, -8796394), (58964320, -7339478, -28207623), (45110528, 12276760, -43198574), (27951438, -26766889, -52692604), (9098971, 33430145, -56085130), (-10110563, -38973732, -52718173), (-24989610, 43000000, -44749930)], 'guess': [44893645724860400, 126382560694063840, 21462826848804652, 80230089850268704, 35360663952007840, 117085879851179376, 210036606468655840, 220887333053695584, 230057049843851584, 201984465001980896, 145637982842676736, 64977576932145880, 157676957464170176, 10450582109414516, 6156338574070512, -11871602598692478, -29635915562848352, -84107072098823472, 120184542555823424, -161552248676524864, 77915900368609280, -42490519823156992, 994197765739332370432, 461610064682777903104, -20374508823039979520], 'tr': [(1, 2, 12), (2, 11, 12), (0, 1, 2), (0, 1, 12), (10, 11, 12), (0, 2, 11), (9, 10, 11), (0, 3, 11), (8, 9, 10), (0, 3, 12), (3, 4, 11), (7, 8, 9), (4, 9, 11), (4, 5, 9), (3, 10, 12), (3, 4, 10), (6, 7, 9), (5, 6, 9), (6, 7, 8), (4, 5, 10), (5, 8, 10), (5, 6, 8)], 'faces': [[2, 5, 7, 9, 3], [0, 2, 3], [1, 5, 2, 0], [7, 10, 15, 14, 9], [10, 12, 13, 19, 15], [13, 17, 21, 20, 19], [17, 16, 18, 21], [16, 11, 18], [11, 8, 20, 21, 18], [12, 6, 8, 11, 16, 17, 13], [6, 4, 14, 15, 19, 20, 8], [7, 5, 1, 4, 6, 12, 10], [1, 0, 3, 9, 14, 4]]},
{'id': 4765, 'gauge': (1, 12), 'parent': [-1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (-50284415, 0, 48095813), (47850026, -8973536, 65951758), (64926869, -12140407, 36939878), (69658433, -13014859, 11785185), (66812356, -12408848, -10082080), (58201184, -10289363, -28589100), (44987809, -17170373, -43008576), (28674576, 12812659, -52389446), (10788646, -28515444, -56209383), (-7226832, 33898128, -54172124), (-24123487, -32170242, -45626153), (-35007261, 43000000, -35296452)], 'guess': [-138591158272730352, -104501018477987904, -140512923743415584, -168341972027465088, -252143840678102848, -314115068640242944, -334029878266574272, -345305001196476864, -268464411536088032, -228426611535808192, -141415302638589584, -142145702766747136, -283142798460977856, -416710291892287104, -482411377968066304, -511028447064546368, -1159273140559679744, -174156677656684608, -564374034427532096, 198578740915721792, -287558133733830464, 475647998824053120, 993360049296592338944, 619349823953677844480, -121163087814772883456], 'tr': [(1, 11, 12), (10, 11, 12), (0, 1, 11), (0, 1, 12), (9, 10, 11), (0, 2, 11), (8, 9, 10), (2, 3, 11), (3, 9, 11), (7, 8, 9), (3, 4, 9), (4, 5, 9), (5, 7, 9), (6, 7, 8), (5, 6, 7), (0, 2, 12), (5, 6, 8), (2, 10, 12), (4, 5, 8), (2, 3, 10), (4, 8, 10), (3, 4, 10)], 'faces': [[2, 5, 15, 3], [0, 2, 3], [5, 7, 19, 17, 15], [7, 8, 10, 21, 19], [10, 11, 18, 20, 21], [11, 12, 14, 16, 18], [14, 13, 16], [12, 9, 13, 14], [9, 6, 20, 18, 16, 13], [8, 4, 6, 9, 12, 11, 10], [4, 1, 17, 19, 21, 20, 6], [5, 2, 0, 1, 4, 8, 7], [1, 0, 3, 15, 17]]},
{'id': 12485, 'gauge': (1, 11), 'parent': [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 'A': [(0, 0, 100000000), (49264672, 0, 61534830), (64670450, -105574, 31043481), (67557580, -162326, 6016855), (63291825, -340072, -14877267), (54280854, -441776, -31575194), (41133343, 6115422, -44520196), (25255553, -16317410, -52749031), (8226182, 24720118, -55810266), (-9020855, 33725737, -53429508), (-24225272, -39115232, -45988112), (-37202647, 43000000, -31287059), (-43186870, -40108230, -18396642)], 'guess': [-646180737497000704, 313774497216505088, 1388216962700065024, 1308815946041340672, 9782900844803989504, 13987033902927337472, 17468892987597576192, 17594572934443968512, 14339123129006860288, 13917115514638415872, 8005503591858028544, 15707983932394110976, -889100940122256512, -1572103521458434816, -2388938678497662976, -1130286615732834560, -6115742751844313088, -13068169052855863296, 12400430990424238080, 8046314933562686464, -4957601168084660224, 2956827846059664384, 990359242269801971712, 883744962663642824704, 11019416160453181440], 'tr': [(0, 11, 12), (10, 11, 12), (9, 10, 11), (8, 9, 10), (7, 8, 10), (6, 7, 8), (0, 1, 12), (0, 1, 11), (5, 6, 7), (1, 10, 12), (1, 2, 10), (1, 2, 11), (4, 5, 7), (4, 5, 6), (2, 9, 11), (4, 6, 8), (2, 3, 10), (3, 7, 10), (2, 3, 9), (3, 4, 7), (3, 8, 9), (3, 4, 8)], 'faces': [[0, 6, 7], [6, 9, 10, 11, 7], [10, 16, 18, 14, 11], [16, 17, 19, 21, 20, 18], [19, 12, 13, 15, 21], [12, 8, 13], [8, 5, 15, 13], [17, 4, 5, 8, 12, 19], [4, 3, 20, 21, 15, 5], [3, 2, 14, 18, 20], [9, 1, 2, 3, 4, 17, 16, 10], [2, 1, 0, 7, 11, 14], [1, 9, 6, 0]]}
]
def case(d):
    global TRIPLES,FACES,BASE,GUESS,GAUGE,PARENT
    TRIPLES,FACES,BASE,GUESS,GAUGE,PARENT=[d[k] for k in ('tr','faces','A','guess','gauge','parent')]
    check(PARENT[0]==-1 and all(0<=PARENT[i]<i for i in range(1,13)))
    check(len(GAUGE)==2 and len(set(GAUGE))==2 and all(0<j<13 for j in GAUGE))
    check(BASE[GAUGE[0]][1]==0 and BASE[GAUGE[1]][1]!=0)
    check(all(x or z for x,y,z in BASE))
    box=root()
    print('Tree',d['id'],'ratio x 10^18 in',box[22].lo()//10**12,1+box[22].hi()//10**12,flush=True)
    check(0<box[22].lo() and box[22].hi()<S)
    P=penalty(box,10**18,0,0,0)
    check(positive(-P.h[:22,:22]),'concavity')
    R=penalty(box,10**18,10**19,10**19,10**19)
    check(max(R.d[22:].hi())<0,'monotonicity')
    return box

# Robust obstruction under all invertible linear maps.
def ceilroot(k):
    return math.isqrt(k)+1
def hull_int(A):
    """Primitive normals of triangular supporting planes, oriented outwards."""
    planes={}
    for i,j,k in itertools.combinations(range(len(A)),3):
        q=cross(minus(A[j],A[i]),minus(A[k],A[i]))
        g=gcd(*q)
        if not g:continue
        q=tuple(t//g for t in q)
        h=dot(A[i],q)
        if h<0:q=tuple(-t for t in q); h=-h
        if h>0 and max(dot(a,q) for a in A)==h:planes[q]=h
    return [(u,h,ceilroot(dot(u,u))) for u,h in planes.items()]
def adjacencies(A,delta):
    F=hull_int(A)
    if len(F)!=22:raise ValueError("unexpected reference hull")
    n=len(A)
    nb=[[] for _ in A]
    for i,j in combinations(range(n),2):
        if all(2*h-dot(A[i],u)-dot(A[j],u)>4*r*delta for u,h,r in F):continue
        nb[i].append(j);nb[j].append(i)
    return nb
def coefficient(a,b,d):
    v=minus(a,b)
    # Twice the symmetric part, with a robust correction.
    sub=2*d*(ceilroot(dot(v,v))+2*ceilroot(dot(a,a))+2*d)
    return [[a[i]*v[j]+a[j]*v[i]-(sub if i==j else 0) for i in range(3)] for j in range(3)]
def pd3(a):
    x,y,z=a
    return x[0]>0 and x[0]*y[1]>x[1]**2 and det(x,y,z)>0
def checkcert(mats,L):
    M=[[0]*3 for _ in range(3)]
    for k,w in L:
        if w<0:raise ValueError("negative weight")
        a=mats[k]
        for i in range(3):
            for j in range(3): M[i][j]+=w*a[i][j]
    return pd3(M)

def replay_ball(cert):
    A=cert['a']
    d=cert['d']
    check(len(A)==13 and d>=250000)
    check(all(len(x)==3 and all(type(y) is int for y in x) for x in A))
    # Positive spanning makes the origin interior to the reference hull.
    check(any(det(u,v,w) for u,v,w in combinations(A,3)))
    for u,v in combinations(A,2):
        t=cross(u,v)
        if any(t):
            r=[dot(q,t) for q in A]
            check(min(r)<0<max(r))
    nb=adjacencies(A,d)
    n=len(A)
    M={i*n+j:coefficient(A[i],A[j],d) for i in range(n) for j in nb[i]}
    parent=[-1]*n
    nodes=0
    leaves=0
    def visit(rec,L,left,free):
        nonlocal nodes,leaves
        nodes+=1
        i,data=rec
        if i=='p':
            check(len(data)==len(L) and all(type(k) is int and k>=0 for k in data))
            check(checkcert(M,list(zip(L,data))),'matrix test')
            leaves+=1
            return
        check(type(i) is int and i in left)
        rest=left-{i}
        cnt=0
        for j in nb[i]:
            a=j
            while a!=-1 and a!=i:a=parent[a]
            if a==i:continue
            parent[i]=j
            visit(data[cnt],L+[i*n+j],rest,free)
            parent[i]=-1
            cnt+=1
        if free:
            visit(data[cnt],L,rest,False)
            cnt+=1
        check(cnt==len(data))
    visit(cert['tree'],[],set(range(n)),True)
    return nodes,leaves

def verify_path_link(center,box):
    # The contraction has already centred the normalized polar at the exact stationary point.
    a=normals([AD.variable(v,i) for i,v in enumerate(box[:23]+[Ball(0)]*13)])
    for i,b in enumerate(a):
        s=0
        for j,q in enumerate(b):
            z=q.x if isinstance(q,AD) else intval(q)
            s+=(abs(z.a*10**9-center[i][j]*S)+z.b*10**9)**2
        check(s<(100*S)**2,'stationary reference')
def verify_cut_link(center,d):
    # In the pre-stretch coordinates the y component of each polar normal is multiplied by 10000.
    rows=TRUNC[:11]+TRUNC[12:]
    for row,b in zip(rows,center):
        h=row[3]-dot(row[:3],d['G'])
        q=[10**9*row[j]*(10000 if j==1 else 1)/h-b[j] for j in range(3)]
        check(dot(q,q)<100**2,'cut reference')

AFFINE_LENGTH = 579053
PROOFS = b"""
{Wp48S^xk9=GL@E0stWa8UO$Q%#btb<ykcF09^nrp1?*CBybQC=owwA$i5>#X5<eN7qmY*u(;b6$q{ikb@I?;H9oEG5;QKMSotVl
6mtP!1fxkUiC;1P_4!Q{y0(qURs`8UxK230S5p9oU|bES)hj2|wSP!MXlwNa=D0Isr0|Gcxr=`g47CSHi+Fgjjj7xX=kxd4OZlk;
4`o|iMk<0hmK;H{LYFqi$&42lfZBpn<v^55a^|QU$>HtrL!`Qh`8eUffASeU`?nZ5$fn@}Iuv$=I0s#~W(90Jo|MJRI=zr>O6FFh
JM(mrN&4{GzC*m*_w&e3|8f*rO|qoC)Mb3@)UdT>b#*?X)_H*T>XlwN5h#Sw1P#^G;GqNe(uadigK1I}BGO5Lg1!Sd3+r`4wjH)4
@=J#h^h07kCHa^j;|~{l`eS;gk5pDbUkm;+WITpTKeBYISos6G(=vQo4wDDI4eLK4Dm{j}*_MPgH;d1=Fi9W)Rfx&s7PW6=b&@Ql
pal23{OANA1Kia{&?r;rXoIE?XJxzhEm8W76(MpW)LkMsxIvfh|09p=PSi|{{H5!%=BSSmWo9K#zMmxltCxP?1#q9R`Yd<E=en{&
U{yya(Pvt553uGvrN0AXLU6OM0Z)1Nqf3i&Rjw?1`x?1PAtVxF&`H1LzV_3F;RN~rO6YB-BaOkBXK}da%0<jZiFJL+-FBkdy~2e0
%U+y_P_t@LzM4(#`qwh*We7k_n)l~?vb>6Nncu9a?L&Cu29L@@F<{DFM3?y^RCEql)c^pbxj-m2OqM~mQ9Gz<^$QxgrKTxGu$&jm
&FCkbGshJtvMHF+=(1e(K*du+in!X+6QZ-_d$icRSOhSTXR@!H`E604qFh);<FZar#EJdaEI3c0SJjja#n9Ncu?V}q7P5l!r2cO>
Trj4KGA+zpCQy<p?U&3-i5<q_MD83*B^~-e3p=ooc>#$3M=75RU?=6gzCvC3bt0#+et_>051>=kspN6<I$oTD`Gc-#`VynP8dkxA
K8kh9u8pgL$H=~^JF`<LaA%8B^!kDk6%TS8`tU?Tyzy^MMY{E|@AU)e$f`hZ%IIOO<R2<vq%og(nJNYUDeyo^%<YBy@HNTRlo6h{
Hy90sxw?b=xAQ?_Wyqj_Lo8zKq{=Qp4JM2)xvju|2tvi}O^zf<bDfygfP2PnSgTwh26H-0{8^-1%)8Voha?mo|Ho<p4$mM6=VYqd
`U{R(6iT)PXqBkZOuM6VSB1c3hLl=u#`$PEH3$}H2CXLvwi3VkcSu?Y;+v?v04xRzYiFt%T)pdq@zu)ePxoDa)aoQD{D<8$3p6z<
(Gv}FdB%Tt0mMe|agJ9d46VSuH4N9lw;Y+q6u<kq?J$x=C!A*orf9xf79GYU>N@d8qj)dj)`Al@QO<|dB@2pbsxyI+Zf&3RkEGS~
R|>Q{mwBBqO+mPtsMakbrK<D;3eAS1=RbQn)=nPut%!YL+}f?#_rv~{`HL}t-!+%iygtne-b>c*Ul89y(ehk%QcCZamYV|`BW_AV
s^AUp-c|(d`=Ue{_3tmq&~x1lha5gF>ln&a0<q|}^xv~cdx;UXuvmcgVL&!LIZ&OTK&UIgxv!uSOQ7<HE1yJo7iN2H{>TFe5K%w_
c!If9!X}~2+Ul8vh2Nczx5P+P5O0Lyqm5He8-1|(uTm?l?<m??Pv|I8Wmd$kZV-tiSbRrjhflr$hmuIw2wDi;v|OBL(ft`p3;P~1
Vb%%KdBvEVP|=KnVEI3ozFQ!=nl;fFw=<vcJa*!yTZTZ}yd)-6%uSwtpNa7S3_IBkD8mqaX^;;*JSlw3th42CY#?InSN^Ty08!EW
7xj;fiOIBh6^K<IN=(Z1gKiz_;>mgcD%2e0JRo_ZRIQIv)sHtr{Wy_bi+zxL7Sq~+Q6>Ga<n)5!(6Mfi`@rNVxH_|JnA&=4l4`_1
Llyc?ni-XXE3Jc0DW(DG-`NF3cm-5(wq}ibKci|_)0TgMeFM7^Jap7umKxem6E7QG!_ZkHB=35&ZJDIil6sft-OoansdUfr8q$_-
psE6jLSU+b52)G+p>2R1=!kRCFz@{eozFksqPO7AP9_hJkZuzZqGPFCvQxZh)-atsz>-g>XdPC2K}PT5%xM%z5d`w`FQ&gt+Jj?=
(!AZtvyM%3)^b3dTGCi2Q+X1qbQRvTqE)02vXh|7fd~yR{g)xE$-H97)yy>gXIKVv;ePfyug{J&ZU<;vLbU0XrcAd<%1Pj#Br#VV
o0d&L9T$~;WWo#}Hh<+sc>P9%lyHC#Y!k-+!J=(fI+vWm6f5g-T~Y{)@EC(tX#E(bJXXz)thBJ7h<-m`{>(8UZfc@Rm;7g1^C4!y
`W0O{uWNjaZ?5d5e6+Rw7oWjB%MTYcp8>nSYO6&CbPF#|{<b^)R$d8pG<142fyfupjaF%9_Z=Y-DUl$!N$;n^X^@k0x5*+&q_7s>
C)qN#Dp3G$8w=A_?NGyf`EeKdALvH3?+2Xu|Lcy5xbrLvk;XQ*QFAH)jnIYL?k<~|YD9WAaOJ@XhciJo9MGL}DQ5JYuG3W@pKkV%
FQ5_^`E+5!g>$)_SbAs$B`Ymw+9J4Y=NA}=$g5pO!V{UYT2#&{=ktqFFlPwNptYIeQh#attB3c5d-E+e63=ZLVL1vX9o;C2Tb*2J
3>MXg6E?$^vMNUcUHkp#sbmmIMJK#>;gYq`5=oSxk8D6J2P)A})Abd~N^Z3ppzDP@%ex^RB7CndIm)m7VK^Uz_w2dXB3SbkAzzsk
RtBlW7BZ2(MYWZZ>g{aYx^3OP+~e?g8qvks$xQS2F#HIFpJOQ}Z~ltD&I0td-3uuDy!MS$Vxopcp_uoTL|zM8_bN;)?Jty-&Q1c*
hXwY+sq4?TU9In14JByhYbL?t^C*NPt0t;3gnBNJVOa|>@a%beF(ur1s2z2Dn?3+%gQf$yLfq_8rDCUIL&QfSPqfDHzK%&56qh^#
f&+1Y4t5)b%h9DbeF6;rYt^-)ET^?p5gQVvV-C$oEEl}WETiY%Y^y%hFXcW^K_xvjddgw*f=1=~B*-1ilx}c?Oyw~ugxerbRHmn=
;{?T?wNK2U_>2oKhTM&-sW&qqz=9WBUCesf0}Mtc#3t`#GSU?phD#sxLzU_vyBjjqtc$34c>Bj+d2OOT^yl$HI}*@?X#kP4%>g==
u%H+RSpU)6MbPKWpo<!4w$H3+@e}!0q>W@JzucX!3L0`rW<(sk0Fk|igObWG*~9xZ(7w)SJ8F$<{=Q=Qba4#qDuvesT@93LyHvL-
7~Bf2^GqOpQj3pvBH=5wRuk|$Wwx6K#ReTc4nNk}FkcBQ*f9Q&L6o?OuE0Jofgr{L8y$p1-aa)(<+_bNEh0#o_GI_<NUk!xnF?y{
{%fr3r{4PU01*;w=2MI7<IHCxPliP{9*!c?fd5xtfLG=?XE?Mo@;pUq?*#jdra_CdF7yljKUV=?s2Kx<a3-m^E!N?F)XltV+UqJf
l$WgPfoh!KQ@gXTU$(i^8r1^=;FHMYt72@uh>U9wRP@w27(fhv-LvKT$D}RmwZ}Hf`l&LOcV9OE#YmKHr0EoV;!3Z7-(^X6=dV7R
>FR5XCa#f#1hb1Us4K2;2Fb~xDIQ4&oO4ByU7MAuT{$PDMlGb_$asO<7E2q!PKZE8db%ZC+_{n#Cta#2%I#EF422yQvNO;x5K*fQ
itaZb)C@fbq;Hrorc>*9)|;bZ(l<!LbgP)v*YdV^ii<btF3ymkBBBtIvw*$GDX_SC9{MwSO4k^CbOQ>Y6E0-tx@JS?s057}$`3R*
4Ym8#J&HwDcF437@l_-&MoaCIsD5)qHyZ%a;$%AxLgKj$w!T?iGt1R!15%Bb8p31RE1*_DR;Nu;^t$8tA9b1udYf>iOc+4OiOC<)
6kRB<3dkG7q5X?c(+Rh`z<^uD+*nZ4e0FK4MPy}-bgc75L6@_hxd$$vGNB{dvdcT8CMt`jX0s@2*<L-e)!U&bu4b)#!TBPriK|S6
Yj(HlQN-}Eb#;p?xmv9AE6~)hXRZrpg>oVph%4}@KYi+%5+|>syhOw>=ingj*M!r7qo4T2`wP!TcYC)ikz$nx6#`ZNJTgG8fuus8
PE&q&+M1Dnq3sdhrM=TY^P{Z#5p;PB6F35|9JPRV+&5U7LUU5RM>$Sg6sGICHTd>?Dp6fLU?rBB<sUP`7&#2q*}t0cRHD16wV+b&
GjY|dCD)TjCcQMxdGua?Xf-2-PlZHQGbwQnZRF>QMF)b6WPU&Tg)I<3L1->joPrcfl_Qs#@~e6QXij032EfsH{X@%opwT#G0*%w7
atfqS4&kFOZaKNU4As4W?tV|7tD+0jG_;I>VZZ|)orQcy{cS@2x7Qc;Vyuk6L|0=Yq8{kHS#&l96vWz<e`1Rua%V8(2SLM5PQgm$
KIvk?C?rWHJsST}AU#f8l<zF6F&6(S<U87}hECTm^_|4^w}bR2)n?8>3yGctYulAV1h5&1Wn;?KiHaInNXxNEO^{|y2cQB*Q8aCa
UoA+~vBxTSvXITV|H(EnZVXn!8Z?TNebDT2j(fD4UX3gxHArDoIS$7hIK@`rL;^b1Smy$-8_BW81L-Ay7@I+A!b(gpG=^iY8`aTq
5)p2bKCMZ%7S_YBmv-z$cD}1pP3zC2r18(Xu0Z1UJ8w64du@-^ZyhGhRPtzd8zncBFR68jF$+SVbaR%DC<+20q)wO0yGQs;!dsxJ
50ne}rO?W~H&+ED0coMUR6Ec~Nwh-klCt8wc<qPKH6+L}Qvcb5vz{@u!z^pvEb4%&X?XQ0PHSvUxAB`Ug#2o-o9|!(#vDey2Y2n8
x<FXO)f#2L><uUQj(8<g{#?cNE<WDdIrDj3l-XT2-5QINvX6j$8|wWujot4vtaTwnNpXq%!8|@!P{8PyOrg>R>T*CNQB1xI^Bb`U
(rCM)1z!`wKvoAT8tnxy7(rWn#<Bgqtta|y!YZbQ@@U_*au;o-_XkV1eWt!tewm7v|9>L!4eM6Qh>0w!+8G&AVf@(VQ$3bsO#<)P
i+WnPB#MLa1ykEc^_%QJHVHaXX_iL<M&5enp!vS%i+9(I`wYW)Ycdk|)4!^Upra4y$(qO(=UE~DT<i=~)T1rMvO#*$hVfShF?cj^
p@|osLsZW9Uh^@92$9WUO%s^gpyp~x-!O<WV@(H#!Cf4nUS)-tJ<5^PN3a_@a)QtZM5%UZ;{j1|UKr?8PO_1DbCqtw1Hw>{gRw~6
^6W5|1g2So=QQQL78+?2xr($}qNk;&y~crPQmsrN97ryxh<%%y*{oaz5M`M&{YC-u@2QQBFY3?Z@`~s_7KxR2T}I(&)H>46&O$HK
@QuyS81L?f3mh0hP=H2Cfc(@QPHIOEjJM&tJFX$LJ1WA<L-ZF?-pgrg_ym-4!&^run~eTs33>{P9JQ)O1*&iE;QZ;@PNEd7m!k+W
7r@#Sahqf%m@76k++1c>J~IVs<tnZQRjSKm^wwHQ+Lf(<Znt}l$<}f0ojpR57SRce&}oi^mGehYFgDB+qI`IUo6R={4t*s*wp>Sq
nUnbRX7SKtIl2k5q;=;&q+<Av4n(l}%OAsZm(>$u`G&H|n<e@BkeZK9bWm1G0|K8FeLVhaYu2`y`Eiz}YX|FiRA>iQ#EM3%%$P^W
fdt@MU{i{+*V6iFI6!dp6r{D(Fwa)0vKe|KNpkwZK(aZ9svI*h)%U#ZXf^DyhP`&P#M{Vn`qBRT+}oNpO=$k@zTp+dRF&Y|x#_6N
NKC5U3#~6-tDe5&g46w3K-Tf9C{_ataSUKat^Yg&-5v=RMacP2VtlT5I|u1l>tX;&(|^38DiN78q9KHXvn3V8wEftu!j?HjekRR^
;bCpPqYFCagYcKjI+9U=TqcOsXj4Q`zH*Jvv>f7po(r(Px{TbK-%A5*9pBo)<c2Bp{*=i7-D_mNJOc%j?Su70QOgf810PTD<On{8
Ys}m~<mUz$eHb?B0P9K7m56m+aJJEde2I%sGDhFncc7fSVQdGuz&s%V2!tss-hP)1fdnv#o*w&O1Ly~CE+NE}sSKpH&&gG}npP-n
<D6^cx3%p9tv&e*2k#QI(!=o=CsDjShj6Y4A+ExtE0M!!kW1fPiJ60uf|x0k5+l57E4>&UtK`{oYXL}j1!IJ|Fdc>4w)F%?CZ!T%
?bxv7(4xnl|De#;M_9=aSM*y9e&eh}GrDDFM1wg)Gi!;ZYYS1daIkN&&IU)oRBx>Ksqx9l`M8K{+ECqYiATtmKz^XKPi;JBJAGM&
JX~~KrR>iQ=~|ksszCZ$e(7E&4jF%MjLxIl8d1&1akr*niCt-}{K(Vhlk;2C(kG}X=kVX<Z<|HjHJ4z(Z~ima8JWkIb-RU`JuTk)
>E2x21bx-xr@T>wQO}?|mEd+3(nFGZ6##SeksW434FB}_u@3gXt1g3)`ms=?EV2t9=Epl2&aK!$(|<f4wtGI7AJ^mA4;GP4mae!Q
B9rT{){`ZcSnmpOS)pF7mpou}+JNcke?ju%>d2d)%}g+{X@Q(Z*rOPM;FI;x;1u33NK%QNZk{2EMqEN#Ww>+!<Vo$G;Va?->%WF1
Dn?;yQRz3;bex&ZOT<Y~t)F_8l&D&3|9+@}!R4g_Fu^$SM-K~^OBKOMBEGM)Iu#aJ?B+rd^?VQIK&Xa}c6enn64JjWt=FZNPmTPw
H;$7}svGRlX==jEuC`_K#|F0;6;<lXvUkJ}ea9bp^njf#S>rnhSW7}8tIX?w5?E+6l^nWK7Z0Iwj7j@od%oX&oD?mbh0UhF`FO8X
bC$R?mB0guyDe5^SuW2@2T{p_dh<5UX*7(Iot;auE}<mLa71Mgm25V#Wmx^T+GWlV31&~X$d5;mC>S!Gxz-|8wVs2uXjj<~T$1PD
<-cqtkt7goS^9=tAqe#k-Y-Y|u)Vf{*|V6JD}sk%cV?Y)Fcl_HuIBB*nqyl{LG-NqR6bFxq~ut$-}35Pt>_Jm*=%N^W=Dr?=K+}5
g;+g8!YvMyT*zKiPP`}RhV6?d?Dm0VlF_iF4{sCQ{1Og6+q9|mrBucY=3^{+ye4&7qw2pfPp>Y$p4G6pE|DWen5Rx&bNkPv$Zznw
9E40J=C`(ei7jkTNkTAl8u^<W$nWj`NLlA_tFQgp<JKE^tnPgU=mJe1zQAgnYItC>JngG%{zd)e27@91SS(h}zU9fvElEiOpPB_Y
dW#=NJMiSY`INcLe#Kv=T9V(ER7I)z`sYbw8Xz@1fbqI>%WqWE3SG#{sxcq8OFEp<$W&kTST>PBfKV|QLH%P?mur||XlP84Voa}2
f>sUHLUM&*LIo(*@WAXzD_*yN@Yl6xBO5#~Uqtnh7JILT$bjjdfF$Q0<I_}8S+WhE7a4o8FGV2ou5=t5oV))%*ckxw^r7ebouqGC
4M_BewpZLNWZo_nX~amj*%-3^Wg*)U*!_v{2^;R>Oj$$fUNX$;=>CvSZ}tXY1Ggfrn5x3J5WF5G;8(^1Ya?A9U|>RK6h<8vm_;s`
O>qE@qf(4gYt??;6_HC`e8->w1y=Emvz2GHy?5w1=C#mP_0YJRH(`Du%NUK%bS!7cO$A-*BB<pa)&!4Y|DPIE^5YeOF5IOF5V!)F
-@$01QU#{1+;p2y2_4lOvXppcW4)FQ<o9XR4`Pa)?|(m(oPIf?*l9-|9VdlXU;Azg7-_4>*67^H2F?+J_9$x>TbIxskM#@iq$3<V
Cisd{Nam+|j}47&6HWz)e_*rqWY%~9#^!HLQ&<|QI?P*%@2t%G84XPySapVEvcF@v>fWAFp<lUK1?@Q{_(3;&=KDNch*51daH>sK
x$KsrVk%!DG?$q&rQ}XpRMLgyYPQ7CevuK5q=!t92MoJ)x#*~axC+FObKVMC$s}6fNIp?Df5tl2J4<z(CvW3!sKiS;1<t2rD@%~y
=_J1u9zt7es$N<?A$3c~uj5+0VzYJYmp57(@8<T*huw6DgEu$@I%Vh1B|YlJP2AY+Ne?_tScY9pn07u00Nb}ilNczm#ueV?^2Is=
zoiT@$c6&Du{203r6@1Z%7+gaLfW*J%1BXsf-q+XFA@DASnck+sw6{^sfPHCN~ppni*1VKEc~Vy7ckWGnt@S7Q_x6S(?D<og>jAu
8vG-O1BDL)yIII<%M6ni-MTO_=co)wnFN}Fp^qn)XyrsD!)yK#fCTNZ;{-wTyL_`#Qq~Pdqvb)jbPLf}dT||~zd262jD0+aVW;$E
xVGuzk(R>6owX>@9ay$c^XUq^RF|)dQnyRBto!U-@?Sg?QUN9(Hdh=|kj62yX@^2hr3)abC67Uzvy7-8#7f{Ub6C@?_me~eX^mP)
#(V>hHh>N9r6uqG^uNOri=v(wZ!93}UA9yD<CBX9EupckP9Q0?mjU;G{|zZfOV^vMgM3cfm?sz+(-rq^$ZM6rN_+?CKc009Z;VM(
y6_{+>UX39N1!o$!Rv`tef#~weYDEq`6q4n|G6QY>Sf*aT%%fKU<WltG93gOllq<34B)eYDmMyaD42<yc2Xhbgp~ytVC^aD?kAkJ
q4}RYgiZ}iPg|otwyQ<e7zM<416#Y5aLyXwj)Yqx1fm~8iBgmfTHh2ST2y>HQ5LX)HB`uxa*+vC9SGw&3@B#M37?oWHqpdk3ifNh
`kOs(ev*jf;h%l2p%H(0^OMnR<9ddI7oiS3;o8KKne~;Yv5W915RKSLJuPQ<ddF$o0;|&H)7ukhZ-&i4KpLfrL5z{j3wIRIoEh5r
&C7Uhr+>9!=c|0rUlc~ku5XuZiH3t5V1o_~kw~49s*3w(`m4;`k0q=_nLubq+F88zK<8s%r6WV)m?P%xG%bN2RboBl4vt#ahBT9Z
6_skRnTxX;<?SWhHriM2rrSp%O$Xan12D`0iN$sxXUJg$k$P+o@=q#n1dMy9TZH4_lvpjFXmE&I=f*9L<}fpf@ns5HunqpA@%(r6
6w6l)sGknm#<rEQAF2EmW8-h%9wW`>(lB;HgeV0D6_V`jbi1fD5eY-fw&WW6Wln2{(8O{2<;<xp{p&<cpOQKlPPikuLdCuZi@P&4
N}WE~^R><ynJx1e-jn}f4;dI9YE&OK0=$Kf9FQ%cx=&<MZ4k5WS0VIk-QYo5%~UJ+QHrQM!*J4Z)v|K$lyoH&`0_T^SO*nowl*Sr
M5oS`^pKg@VX+?fpxO+LKKy}-!rPy9+P54b$Qt=8?rytXgcfyppQQ-d$0Pz^fcMUK1K`oAK#{vK*jiZ=m`Zha`BsH~-fBEc`7Y<h
5IID)guC7&_U`Gsgj^1YS`FCd3ZRzDI_89MVSqk*NnzOij|#en>GQdYjdI3{$iwKMK;}F$x1skv3q0Gjw)$%oU`h4AG#GWJ*oB)p
BdU$=WigQuK^#{<qRqCQqnx<$x|}|A@t6)9iIVOcvB*-g8Gc)|{4{yp(0>&bN1{(`RLI?i|H7v;&1kR-AelSF?hRrDB~9(7eTO)Y
6VFx_Yqr|<vkP<?Y#F6Qk%9WMMs8_rUU);-nz<oNV}_H^;v|cGr61>`Nj58T(LO3VdHqUE61T;;@1<8;gg%47VGc-x01-RE&klm>
!deEjzvFGi{dGf0TUygB49Te+3{jq!695G^2Y41x`uN@abM7KwVaKfKI-Wb$cH&{`EGnF=2ppJ-4dz;JJo!nWSQ0ej3-9G#kew5&
>Imh1?%`GvkS(IN93TB=YKA8M%aE5$q+!LB`~UA$e*p}W{4mFq*21COt7!?{FL>WH%J1Ykuj>E%h8a*@9B$K~7n<D4q*vB#;zjgE
68=y(e1QpCC_tW&b3Ye%1P4rG|Geh-qIV6nq@dY#Rntjy$nN$KCM%&m5UG~o><0TaUR8>QC>4l{^D6D-nX@23Os6w5JH!d~-22aZ
U(vQ>zGFz~XO}^o_@b)1iR&wRofWImi2wM=)1+TLyaap%h-APnI-EHV)3G$AIwx6Z%o$mR8gK;YzfNOO+I`loTYBhJxPAZCam|w&
(w8ifuD1hBwXUrFpdJto!;KUUSOR;<eW4Sh%D?_fWcHkLW^;XyZI9htgGognHUJY5_55{q-@3<mebjx2O7{0m%G=@tq*etC{Ik;6
Sq8rrU}~>r5<)4KjXLZ1s`Rq2&vDK{79ALsN`Gr@l;&BBTBnCuteK*>4YqyAwZs<{y%8c>E_TeXmQAD{k2GNT6p3KGJ$yA3=O!QA
*c8PS)usvx7?I%u5+Pa8te{>-KKUN)whJop^J_kOJ3cRKqmHeEQ1^@@c`%~grs7AbDU~*}sO>Ogz<NoDT?%)rY(VTr(<EU4te$y-
S663<RO-QRnQ``m+6Kx0q^w;k|2EJBKFWp$n+1nk&4XH8X>~Ioc2Ru?cGCbl)aQ>-RmpDc4=f$EGR0jj3ar_tj?e|D7F^Ecb%T6p
^zmjO2F7?;PP*z9{Ov3`$T9MyRs_*RrPM^``M{8^y4qQ&KTN`zpFELahe1Y>Jf`M@Gh0*KrQI8K;7t2g)YdsY4%+=}s4po)9qlGi
=ngfAKll2ca=Z?70*=Z6mqf1O=j4~=*f{IVm_D{dF|O$rRGix;XK3^Vh8y6h!qoP5`^aYQgDr|uBo>r`%g{?obcISR<*#gDhEu;7
K5*4@?7<)GDGkty!E*L2^Ay20%(oE~4o(~dGuN|NHCq}?B>CN<7Po76m;TM<xQYgyaIFivN^tVU$wv9ISVLW(fsb4r)4Ml(LjwN~
6}Lqs-zY~B(M$LHTZ9y!J1F_f{$v0~4kR=7@4Pfc5cuttCoBf<NL9S2Sy<6MnKDjejUak57N_xNWRF~yyR)ZQ#5F2Ng^YuwAyU=;
_pFv&&Fpy5;c!_~&XMb*uRU*M_GRb~(jj$>zxr(#A5kosDV=lA8o(5R_P5cT^bw_R#m1ak#_@3Z=rR&A;$=+$U52V?6*_dTSt)p0
suI@kMv{er$Mhnye6^W`5xm03^xFVPc>xqOdl9MK2qRb-Dl8M3Q*w*YNhwLl!)x@ymuR-tR7SE@VmxF&+rNG{A9{2v$7E*XAY@wY
5OPz5KvH2^c|uZRt2%!qU;BBm-OtrPkczX#XqE2Yan9{zwGpk@NRHN55#Wv|R|ke#j2V}9-v2-p-Q2M&W3$S)`q~*k?Nk<ctyVgF
d=bA*NXw<^;J10#ZQ$|`o>sQ*Uru!S>UEVEcdB`Ldw30?IaL1yk9_~8RN!G-)#ne}Re2vpj17m>%3`d1;#oO`IWGi6C+<Q8`osP@
&~qLOkTQiXdcXc(_PQ9YJOyg8+NLmcc{E3jCH6@(64zHKxd6MdFls3YIe3hXPqHdg9`-dWa!wJn(IN_j1oP<Eq5>4*-dSIq|CXFJ
CmUA{P>YV^Ak~6$7jM-U&c0a4!(fTJrPg`PV(x=XJ}@GhJ1etC>Tt07GP`ubWEsmoSmetg=K-yVJ7}cK@G<^?1(P6b$c2-QAVE>P
uBSf439zvc+eu$;LShl6Tb=LzaK<I2pRv~8cRyTjcBX%^fvAM}zr7+++j}%1?!+SP0&)^!2D4$k<{~)NIAr5IP>X|llp=vvyu!i-
6O1~LNfyYQ?~GsLLVd7Q35N>!ECI0lDr#=7U3cY~DWILIzC<&3jk|Z1%a^lr#z@wVOLPv7S15<9&k&?C{Q9oDZVXY(MgJ;ZjDEVI
d;MH<y!uzmoq_RN0_)@O4#x5~(_`{-@a2b2P+ZEPe*H7=lEc5cE2*j9RUtN8#FVGHf@oR8pZI9s@nZYBb=2%V;ABK)UG#b<tbR!@
@0}LzG`};)Fahj>IW+%q=1EcB?!uEPljrIlmp6+qg<^J}ogg5H%Jt5yuVWqP1C0FTPM@;qnJa0J^Q8^G-(NgY&CgFE-_D^2ffN1D
yMd(ZU__;&7|E;Qh~8U+QaFF;8DidV>0T3iEGM&xX1R`AdI?*&g<2a1<b0pFuJlr`BroMhDW-uE$rnJv6k9g<CFHy6+vvZ7>3YX%
<1JCxg@}C}QUD`fI^c<uC<A7ExpO`r*Lx4^i7Vr#H4b`)Ku+F_hHa3jd+k*a@g~G-!?r(w8JA1z6*1eU@Y_aJW!n65<y&QSZ^Qy4
SP5lGe<jDQsGqz|Lk=QWYsL`Gm%MZ8$6obv?qSrii@`JNYpnL}KIRi^0TOOe=V>j2Gy3wduEd+DcmG_{&oU7t+kNVtreVh#Of~AY
AcU*Zd*Ds~bj%e>)4-jkswI5k{R#ndjA-M=03-119A68|wV-`rtUz7hW4fDvG9e$7O;yY<!#&{)fVu?-p0)KU`B0QPU!Ds?6Wa9R
7_=bk!(X1DE2^1Odl{=YMRv{sN3XN-QW+9m56mN_@`<=Ghx_-Ej(G7q#8xn-`_O--lNzL6nMHsQtm6B9Eh;%EY;>vfKI(hS$N~p$
BH3S<?`L@r>la*CiStF^n~_(9rqNn%Emps)tHcx4mii!pG9Kj<rjPr9;+s69bd+cK@f8Vd|DsGOowj;$Fk2-c-u&si{XvG__@!Y^
-tXPmZc}hkCoJ!*kR08OpT!4>1->m5VF1|5oLjgjw0V0Q9Yh~qlt<m{W0fZ~Uh+5VjBeyu3NgxKIGT5Oq-zcu!aAV8q)#TD!`o2%
MbPR66G82YmwG%L;7nwau}@Ydv3AGLehPVgkvLY7-H-|0+{v<3Io$zt6y_h7>QsG=C2~-)A-q>#w2u}YQKBmty=Up@PrtnVv3Qx`
GyY6zD5EGssST#D%)BaR9RhM^l;R4;R9hLS@sz~+%2ghUx7)IMVNtt?`y*3I(B?<M(``Z38M;}jECth|(f~sEYIQGB=vnI-8ZKUg
XOFTt6kuxn0KiB(_))|&{S-?dlA<DRT|ywEqVMjT9AIRVqQ$VhK5Yr!1iawk8d}(z^-7hO3kd7<m<nm$d}>SAD5wk`OSV?kkO*-P
CXfPQttfQ1-@2Al8)?=Vp~8J|4Hp_<x9Oc;g=l<OgtQ(LFJp0S67o4xE9jZ)S7|$<-sHg2L%AGstO|CJ9m4NVG*WljQldK2V1cU-
OP;OR(xmUe(!7w)!(d%##edr`4PZ5F(-Z1qTx!!6Fqk=IR50)*mLApjVAw&LCb}xPVT^0tV`=Vu<I4h_@|*1{iujO!jxv8}Q{oAq
GeN3ZS?=Uinh<hOrxp)xMb?~x!KDCpdIORF^D|}ikKcOj23&43F5ZYOB2lq+OGNx);=a&e>Rg~aHVy8yQ}gP60G|;tw(k>$(27k=
dQ;Uc{E82A{9MIy88J9z%6@kkgQrUiQugNxRzONh-DsG-_m@M^beC+$aUsZWuP*yvC!2|St6-&|<zH}n*X*MP`*kJ4bi|;ln#`(C
rf7H??WY5ivt&LKnA}x(Z97_J?SevwT~Ftmo{7oQ&mPKfdg?o@=x^48wfwc+X4s)p!V)%SdT8p`5%tQ52{ADVX}p$A;SO_f>lN^k
zQOf8l^e%~!DMn;HHS5+YhAw!1;D}jwoCD{&c$4xReo`4xnlkQvqzGL7K(S@BC{GIxAQV0&CtP+&h=ZNRc<MMukkGact-4otbs0b
@h7CuI4Bm@b_WP<RiX!JNju2@m>91nNMSTi2AA&H8zE$pP5PXZV(H3FE_}&mpt-3Hn?xI(Bi8tAPG!@8ov0tpkF=pny$#??Qn-<e
ch32D>~#JOY2#_p>eRaMotXSQ3&1m@d;K(aS=Mt4M6FNN&7w_*y7h=4Ej6&go#mSa=l~UE_F7b3G+gf8DC5XKTqT`XhZU}r&wOOL
fz`Z!aa<bY=@N7sxg!e?+d%xE7uZQ)8Zp@h$?ol>1IU(~I??Dx{Gf$aJDc#=dyFx9{VM6ek_N-1LjR-62n_XkEU=%5s+-_<Jr6~d
=?uX8Qy5#jdiw8t7yJgaAKlT8t}BUy!>r-U^2tnXPUa53V5mEWg(u^oPY~wAPSFG9Y1ztR6$Wc8B!~$F?(|j;_t<pgTP4CDF?0H4
<dXsQ1WGm2({G2L2T$Fa>$BJYN6bhc#)%}-!LB^J@8K%gD9VM0hb+(NfV7eOC)d)rASaV!Oz*cz?)k2}0k2QDzZGtV?NiRdhkO4z
Meu@zJeb7ew*5pQg9msfnp|bK>V0p^Eq5DOq+BTY5Ko&zRjqpVAhuCXBaQp^4Vhx8#q^%C7l+P3e8CKwNhR2U&X0F~`x!7%Kogys
688>s>BaToo|gZ2YMK%<F7Cs5=pASBwb%&74#Mq5{9Tvnjtdm)Mu%)Peoa+Ar6jxY3lIsmII7;b27g?P(AcmO8W>0eN7JGeaczL1
X0g$QFIzBK;ZEVOXHy&QqQTEbyEBLBcK0zGMaz;V1E9MMyFTMIHdt9QzAH#fv%}TWB`jOo4(O#Tuyvx5;K=6-_u@m{(PGs%T$ft*
K$myPElGRl=X0;hpC*S3*#gj{EWGzb%%H})h0tQc_in>zdWv;;*k)OjD#!O7XzCd}mqap?1Cq*yO;6G3o7;~5%yooG3s;jY%!=>n
68ZBCm;ThO={;=DxaeyxCiI0V?oV+S=o8@tLI`EiP9f8z5kF|Yqh$P-f@t>roMeEFe~%~e`a(1%L(PN8gScJlVIF-;p!T3S18T+O
$O=568o^Q-z$Yf?f^NpiEi?g3BYJjpb184u_sn5$-T|AfyoZ`sb&0rjfRJ0`sJ8}?=Y6EW8U}bFHkqYWax{{VyUjU&H{!wxZD;;D
<rbpO3I9k=P6%$K-@yEQAdb)+a{L2sC^s4VV`Jt(xIj4MEpa4&stqCAo$Jk4ikI}atL(t8z|X!nS@?7CPGKgGMe_8JRo%z%GrICj
CU6e4;VBB-OcMK<67k!*C8u>0NX`H)<rjtzt%0I0iK~O?(uRM5>-pAd<%z)~QN#3q=>vQ`B!89}+|6~*nW^NEfhUgBe=Q%Lgm^4j
c7%QhKgLr>y+M4SB{PBEwF`l#wkn}dxgBh`xBZe&;x`WYDGR7@;bm(@t8`$vsj=p)6%G<orjK|V<j*74;-qEvfuM2}kX{LznBg=?
pk0G!I@GS&F7WIw7}|l+m%Ul&F1J$xw9)P^6hD1gDXftAWnA%zrrj}dc}xThQB5M+ahlIgK#$jMeFwOG^@=(bh<YjQsnpGo43O=G
!ej6x?Zs1=nqfVO#!1>dkG_iUXa2XSnv~tF;{&zqZ0oxD_<!G!=49HUfiP`e<Hs6Tv=LeeOE7_q*nDjsP0mNT<uT2qW}rM`h6w#8
x8E_w3*{R=V5Lht^~SG$>$*P^%f)iik5{iqZsB8-yA*&w#DZ0vJ=acqh?^oF#C|O(i8H{0n*<9fj&>2I9ja|kZzJ1w)x%g^662NL
ntzPLU%SffO<?6JOCROkNOEvykua_j+-xkI<X(7zI&=u}3oJIFsA>x-UT>>G(F>OGE#B7BHHe`l!2&Ty_}~?{GM}xtXQD*^<66et
3g+uCQSAB^bnQszO{ON<HV=!}wzp|zEoq6Y_*@P2iB+E61LsFWDn)AKsfDuU57{WEDR<b6cmwtZw@Ytf$UQ9yDwt=m6!SpVC-+AJ
<HJZ$^U24-`_U~LC|`AS{pC_3IY!=m#6>IDU}K3e=y4)9ChR^awnShb;U(a0>4yj6yU;x!@`A2W?nT@_)xNU440|q!$<j%u&!yUE
Q60-fXkApk7XGJL`gx)a&hyQ6${QxP$(P|knT8MnG&bnm%D#*BQv<E~(5uOTq{r#*KDT!2FLAa;Ul7rc2!`LB`vs8b>xwh{B1Fo@
C;S+`?xMMr$RAcp7=E1k@O#~x$9>qqe%}S#YUim;cZGbY<j-*IZX5BJeh9f1qaKQ9^Pa!M`e-N79aqYfCpbA-%^r|ddMIc4xugn|
R)9*S4{XuJ=lAf7cmY;>bvaD!UVR}bGP(nkMP2mLho~cfMN7l7+335?KPRPk(Oxp*q7{0N%~n0!5!jr;&{AxDwo3O7Vo+&}DR`S>
V8_N3F__dB(G7Yq-SH8sV2pBIt5<Gm0fqC!r=LW90w|kLKO-Kes#tjSE;psFzho;Xq!7t*l*lX1b7|VD&~hmEap$dSN>K|Tg7_tr
tN0?ym&QWhks>BfZr>tc-c2Vmztp`nl!Jct*FA5_?$TaM-zTJu@8sGI0JMaDaw7?pJ(U2>g>j4D>ooD7#rOMkiq?gvZ7?sZJ_VCt
RO%9j*Xw_W`V!FMcT1?N?uMyhO+fH~@QbGNg&n9O7cN=LXQIj>;6&Qt<LxfA6uK=Ri5p>=cJxESMtg2Pgiwt?*{O~yEtKQMqQU<9
#pd+%Y6=evH(<gw3*fRTS>tU+JpXh-{~Kk{KJ7F*1k6JN=+iWCC?{@?xIA4+)|)e$!b`J({VS^THTht5^K*Lr^^q>+D?yX=>r%Ze
BSX~#1Fv*2^g`x^S-Q%dykVJjPu=lb{bPZYI@|{x=zi<)hf#vAllz{8LDADno>Y)Q(vqxJ^Jp5-Wx%wnZxg$86qQc0x0Ue1)==I^
R}UC;>K-0^G<lfqy47viizU^lWca<I!az`GSYwBwe0%v%z)PDETgrc@hGb0<S2+DEr(e3iOLvzQbE6~v$Mu=G%$Synp8me`A=7Vs
GlbD@H-qZ)F4<1sPBJXVuLP&Q;;SPfsidZC>{q>yad*GuFkB|>G~SYEe5FtLQ%n)(l~VwqEFY#j*taDx*YNQL%3VQJ6<ZPrSij+H
FGBBc4yunRGzhQSF{KJ9gUcQ?9zj<TQ44-gsQV>9O05lZV<n7IVV68gBtq{3&IMKkp%Bjg<foo=z*3!>R`?zL*$E^i?Wj+*`n4TE
?YhNTg49}U1f5FA-5LOHZp{o^WK8)V^-I{UOVX3$T$e3Q(kpH3<1ia8dJ_-sCa~zdaRf^u@Y=9*1`LWm9H<R-+gzfRd*oOC1|LXi
Ep+lF%KGvwetpBX;F0<)3tWNfmhboJQ)v%$bl|PpKUca;p8DWh$}8WLyk-G?vutYsn#~mH&mbf>pZ{(OgPj~gJ%DuDXPv*Fu4km(
fo5&9U|f^Z6GqPUg?A!?s7@7fT)x~#l?7B>p(xwo=FV>YJfsb7qwF;j2`jrh_Qh40)n2}dwjs%5-*3xt(SIYwxzyi$fF-f%hAgm>
9UiV|<^t#;EuYD7*j`|0IBjhC^TUl*-61<Qer!zF{eD0>vay$R%x{OGVwSVTK(}_lOb3u{3P6|EmXfJm0?gj5*A{<v2jmw!vly*h
<DiNvOC8>YCKfSEVOlN61WVtc{vPsIAnMP~8Nv*@79BhvEFod>;bl&qDdSzyH@AKZu&5Z3OVj!z^?#><v(Fv)n^)O`5f~na4Qoct
T3r`}pTZ>rkq6XptLa%roW@noNT~-$F(syNgfqb;+i}LJj>HpKy}_MKjQp5We!s`6^g*69o=zIjxwq$YxHr3AtE>nm9lj?ybbQoy
&EB|#l01m{ag=<uG0};lSd^9hPoAwGFr}-F7ox6(^^WVPVVCA+HAy0szQ_)Y=R=tbHjqtrC!A7=(L>t-KhE!bKLaXxafY3q2A{6O
A>`vwwzSiC#?`Cig{nrlxo8abN-|x=oyu|9P8RIyI}=Ps=&kCK&%u$0T2%?RJYsxlBcIC#8OqPq_t>I%#;{sw^PxBO_qyA2xO(La
+|Fj~Za+&sUkt0?w<mLvR5Q8B2~og~(czV<b{*MW(!=Y;lH6d6G#kk}z6Cc|3kMoTDOr{Xdv5)-ekm76Q?8aMaJC5tH#ERZH<!$f
`9iKm7Sr%jI+F&I*e6T%F58-a(he-l!2^8f1@M%?22Q2j&9f$Xcn7#$Ux<_ULlgTR4*AgorJ|Fkda%vJ3E+iwq_E)VATL`n)<c78
EhWGZLyZd~f&(SuQaY#+<OAzpeX0kA%}$i}hUGbmIyd$OkshEYxek1~F+uRK7!eEftEkYD$i(@K#4En7c9c;~r*PIuC(AyD3#tHx
+?opDE$vsdC2$dYF?pV;J1j^g6Co2A2m+acqWpU8qfI!&>Vl|AAy((z{Y`{VOveX7MZwi0A2q6zBcCdis)h=l0?UvGy~G1jR0}<y
WNLw&)rBBFrX#V!RV*^>Sg6!(K5#jcTtsR}0Y#mi@pj`@0AdpGNLOHb;JrU)i-*#SZcDMtlNIT(nH1d!I6K_X@&KJ277Bwi-o-RL
@BdJOL_d0eSA)lh!39nwIVq2{Af+SnV%@Xk*&!i<uXTr1a93_KVgBBoFtMXi*;LV~4I3j8M-Ar!{qp<k3X3>(t4->}nuakB^~uaJ
RmoIrp`n}4O!42K)^@1?fb^#osV_7{649JYkDqlL{8QCmhozf$_^`YUvf2ijlHArY4Pl;$Nl^@Ps0fJ>)*f?xf=ptdUzgcExjz|D
2qFmt!hDt;`oDcMqd*oG16ke6`oLBKs6?+kh;9rSh7DGH6klFX$9s(SJ&UvHwMiiUH9baG?0tI^EVNn$t|qSMZ>LdgZr({DTkv?4
qrwTzJ}+&?6ho5eB<WH#gu<*wDivgXXe{IY*cI!Sj04<pXB{>z2+NDK>+Iz37hXlRP#E*uh2}k=F<#NCzZf^~jf`8O){93X1+NM%
VSkRj8E2uq87Lt3Z1K>a>g0DYH^`v)su)}6Tl4hJ%=T158Md>7MHAdLTWa_y8gI(4JZod<OoAYmf14zlI2KPsdnp1;af_Ai8b|(h
89HhOQ};x2)jriwk5aujN`~JLtqDVBXg{;;Ej~g-H&#=SkDd8?>59Yx8(sakjM3Bqx<fyRMN*J1zRT+2iHAbt)v4b0tcZCXcOP3x
zvlW9>Es#Zvi6&;d*7E9=0ILlFS6gv2nN6079?4HJNyz6E)kTwa@r`L!9Wc!g@j{852>uO=5=jNF{ieR@meYK?fGv%63khWi-(54
(7ypIe2PpbBGjy7ROY0FvF7$CV5kTJCBHJN9yyk0-xaICesMn82>g~d*pIOwg&XWc$nQfi)3+A!?#^#S)>sUz5L*gdY~!6?D+<rE
7xLYnHEK6ifYhAg^*s8N{dT4^rz4T!Kidaw6MfY_AHiRgc4sc9XyyfxkVfNvpkWf&65aJyql0k8{Fgjr>ly$;Ja$SC)wZ3}sl6{d
s)f}UW<$u3<A*EYkEZKQQzGgK9#R4AWtM;>>`Tq^gF><w&u1B<J&X6<9yyH}>AuKpSOh`pDrMeZ?5~oMF_EyQ#Lg-$Y;$jY_lVd9
E-Nt4wJtKOp&#eB%H3~mf+ibX*`t!MfWD9c7fuQLgz$QfE(_Us;K1d_pkQz<M=+SExU}jCPJi9fd_`f{`Mx(TG#N%(!}MMc&RX?^
eE_|tjC2b0Brxf3$f6525MQAcHI+`~5Vfde15ulK+0jmkp2$TM>048L`S+Jj4HOKXCHBS5Zy(ZT*;K;$b!BebIS!X9T`8|!z|LKZ
%!_|Z(5E;fespmskMhi&dCan@j#jxitlh;=xIG4lCWUe*F8RgT3)sf%aR+cpSbA5cp*aYKa=!+RiuEWCxVRD!azYa$ubz(y9Q~4r
27+R6lFB;q4t^$eNJGSX_-$(*e&$@C-CcoXStD?rZ8YaJMA9BLZ4Y}sUVsf^aeSk^cqB{U<bPjI+MRTz(<^>An_++nF2rD<ivrer
S9;e^Uv)$K^zJDSE#j(FK9`bqB+b$)J>~~nId2;xH4RK#_T^#|v`m23e&@zQow^cG<0wo*azeF!W+i!X>Ww6OSIoa3*R+Qn)h;3S
7TY<5`p**il&o6~{6mWXHSR(E2D1!=5Ts$a?jDx{p>jzQ3xa_0dM*P#kC142cu%*Q7EL5x1{l0l8F{UqIR+&J>D*>=X6aP|39PAp
+o?0Xn3k%S0?n2qV*Qv$R!QVXw$A5!4>MV{6iGbfx?gmIA13Rix}<<f+|7Hbwz3NxWkn}bt8#eX@C6Nzo%q*S*yoekI+!8gW$iEo
YaB2jW14h;+YnnypYakw2kxAoE^ZOIiupx9e!88W0jphZRM+4E!QJ_dQbXdIYV1=HBO6kxSA6X2b#wyNtC^7yvp^X^*y^bX-cWaO
06w%}FfgWm%Ewoi(kU!a2EN@m+vBc@!W=rR>}MvrVm^NMp^r!?`ur(SgaBS`V&%e<XDs3xzm{_@litul^rV`%C+Yl3>ZNt`H1Q4B
KcP`7+2sh&ktf6>0`hhirUwf1xg8uUx*e&~&H(6j-ISazV`DYK!dqoLj2aUR-lCkwPcL)IYV5;vp=B`vCua`0<#OUVGWqU1KEPWR
jLsi<0^4IqIOBm3@t;!FSl0!YzPxbmg1o)a(b`Ip2_|onh9@Ew(wxt)Bu|N<fg}N-@f$2cE+trzrJE+~fC!dK@m0Akx5OA9F20<G
roCamF-6Ttt27(n4E7&!{Z<r<{F1po-i(=J$>XeeP>Vp5juFp>bMLy^P3zP%<vp}T#W*KWS<oDByRz$jQHjJ~DX1KEpHykLlp1@h
;r2N9>aXsVcq`RBV^U(^CrAJ*2hOVcM-!MY>ojhM^Lor$E8IvntvO|!d#Gn<D?XZ5bCi3=P2)KzT}6JVDsJ2Sf);HS{|gNLY!m!m
o-35Rp6G_ZKAfJ;<!=GUxP6+W-qvfRrP@^I%$T5WR_Ms7aF%;klDd<R$tGzdU?+s5l#sRl4@0w(-3`cko2RBQjt2{w8^SKNv#8=C
a$S?EPhSVSRh#B_qhGpb^;3jcjgd_RfsN3%LXugv{GO$nT%NSnJYk=tQ%|4@gGh&MZvOWo4T)V*R{{<>J_{dvX{%j+)g;9}T>StG
?J?r`BcR5V?c&7Cdla_0QmXV)6DW8Aw}^e0X<Cc%$c5N|a2za6u~|)-N1AtVLwO`<jHC0xY(>N_RpnL~HwRR@-EL7jPcd8j(*(gT
hqqA<li36f`X+n8-3-uJ<mSzkXh5X9Kj#@{F6uC=Tg3aK2|iLoX^C0sFGR_BcwZv)8Bv~SWUv7M_Zm%Fc7u623G|9o2f8)PiuV0z
AiKVvL6n)MD_bhy!M1=>lbGyJy6N6t8S(Ia_rlt!(5_xzp6n`l3T*<?AxRsJ2sta7pOEJccXF2%^#(C>U72FF_qs^4jN1bA6a&mN
(*}?ufR!I{7E)K32A|kwFRQxs?!tNAS`#`yPv`haI-ds=EapbQKa;<C)l*3t5Saw;`@O8nznB1VU8aR~*ajAKXd$7jXOH&1Ck7j?
RgIiRpt&fEks3U8_k=voJPerWGz&&RRyD3*jT1B;hHw=yz{CFXRT0m4lm2l~^Ww-|mkzRVlu)On$f}O}?16&romVC&uzV|JGo_RE
$bwV6PD}T(0>7`nTY=QOr~0ThgEiNQ*SZRD@48A*Nm>toG6eD5A+W{Jq35-sQ_F)sZ>X+X!)tvB+kqKv?|JD!HS0`vKUdAvBAX*E
fQyX7Fviq~Pg3zcI(4`fg(+;Ja$B<0l<1AxARe}I7h(o+bR0PML=rUg^1YYB+YPKY?+p-#Mm&->Xu40(W2n_Kz}l+N>>3lC&zE9;
nw03-vIA*xU`=wX3-E8>pGWDZJvqdr$T%)4;toahoj7maGd^9>sew~)K<U53%6XqzkD>#GGPUh5Jn1gZkzFR(KIYtu-($hqjxZZ9
iOinXOa<`dHC1N(&&Z4=*W$mS+hw-_OhM+DfW=!2RuS^qd7gBAH3!9uy>Tb-VC11~qkDMn_%e!i^3jrf*rMJv%+z>Dzk|p9hA$Wf
XGvq#fHKv@suf;rckbgt_V2RXRyVlgJ#PZF$5+5ju5p%#U2t{VG$H_1W3!JwG-lwMJMa5}_tCj75WNp8Qu%Q!F-BuR^0l$1gyZ6#
Np{>*Kw$vz2-8^$?>Zz+X6CtyXcr_?nHc~uS6;4-dM|JGon&~tduM%N{j-8=$^f_f=&8Blz$5gnfDpEb+Towy;FU_4O^QZ;`~45<
9Z3k7_EF!B2f(t3JdVUq0f(P%f2^5kDmc?&*2&!|6mwCI3m}5B*R`RkNhqTLA8INoEq)GdylMk7SZ15<%o>^7ORqL>tXr}r#n4<R
k0LCod&d;}R&^r>+a~qEbI{mR@sDnva8)=wxMaD)_cpdYkkVukubRukvzC=p$v+~j+X03zgd!H2`C`a1tr(W`wl0}kiYjO`yY3q!
r%sITlYQKVoBf<Qo95wV6oB!bi;IaMl>Xl7%_moQrX~G`7}Zi0E_%X{6N=B_G_@W%4+A-sC+fvb*O>w0{)B7#cy5BhKCAAZAw{D(
rn;Wbo%rG(g;p2!s8E_sKCqQQhFNSx7Lp023~07=OlLThYJm4bZ>K<R{YS>Ju+i^ALveW-L5cm0QC!eGPb=b7l))r=NdQ~u2NC)p
{^TJOvSy-rtVW3pBi}!wzR*-p%p&-~71d!vX~$EsGI3W%Ni?dCtrquQV*L#qBoxz5d#ufkUwZ&A%6v7uMz0WG<yJC*5A(Ln#a~gm
jP~_mw`o5Q-Jm^$6t)*&Ez4>Tv#1&Pb_46BG23o1&80|90n5A8lDvs?Oy#^$>rq^rGp=1dj6RB~C=p09%qSP98HHq9FfA$cZYG$s
OzZ^inl(qbU|+sq<0cp#@A-Mg9FaP)#)5jMY(KMZ*zkkO<)LWYkjPPK9Tdf~xA|=^CSdB`LhMEFqq`ZpeakY%EGnbTF-BmkJW)`B
0$At~e#&l0x)~LwrMMw-T6Ha5(~LS1D#t(}bX{)gDa?13P|jTxsaUOzA*Ch_5Nuhw^@WoH&YzM6r7s&_X%o2zdw4kolCA*KJ-c-f
Ltrzss)L^MAgMAw2w)<6l34Xz#^n;CZdbM|{LpEqRO+|NHY7SzV&(z`@w<NIV4#Jm9DBI^P4EW6E4s@9!xh=fXwKVl4hHE9O39_G
N4}H?7_)#Y?2#`6&?m_JN%xpUB_@&-T%rDWHW4i8-?rthLnj(9pF*b>Qo%uPh&=sg^}=6YyuMgG;YyieYy$YlJIxe_pC{HFk_Kqh
asxe{I2Fn6yK4Pj%wD{KY$@aKakGiI&UL>fUQl)g`AF4oasyp_wbWGivpr)oy`ofv(hVa<{s9wgBqfar0e93QYTJArkD(w$?2X~@
fM~(s6#i%EbU(07^6c@FvA^(gQCq%jD8KX-i8=)K3LD1D$pS^3@0h-L_AZmy8A{`%BYPo{#SWJK4wqRrdDK7ffP<psCutz`J{gM;
T{O);BO@6Fc>!&TrY@Vik0a#Dq)GDBxN8)tgpGF?FOO7TIk2`=Kfd|muH%NuCgdA5C%tf<&Vfi6pb_kdF4o+Jd{8G{q%&G`B<h~)
(J4OJbg!6u(A}OR{kxRa*$oAy&aw~9mMHWDuhLBL4Sv3ZhJv5Iy~1(f;@iaPPy;^@x59{DnSW%~--C{`hzKN@-V&%*`nOIO$UE~&
uYzo{(}we#iDek}BW|P)dvJxpjGe`ncaIygd+9Go&Ldy!t;86m2{mh=7Je9i^%zcEB*`&>Gl`;SZ7HpofZQn9$%;6fea*xb|IFBS
k>CS1VglxG@f3vacK>Pe)N%zKj~qVp5fnp}XYh_Gwal4Zb+QQC?D;(QyN5<M1?Wm(Uc`P^m_N($m#@~B1a|TwHwn-i|Fro<a=zD#
(6Cw$2^=ZqKSxjL@Gj2mH>u8&zVrwFj+wXd9%Yjukao(gPbNMrJ_76&QW?DyxN0zxZGObC7lm!Rd#zohq<>H37>^+P?ZfTHVnZ@z
Og6#a)JONgg1=?tF_zmo1sb_v|1yZAYuJZ6f5vmh1By_xE1uVQiD-xJ{dz`kN~D24gvTH3^hSsq?rxN`ubZjowMoo}ApRIMiwf(G
Ww|)nZ4s}ElqKUK;%p37M>?4xAX#Lnj3W;4-ktO|SN_tYT($|Prkpb_bky6Ue3$f&Z7owM`|y+(kNjgcVKdTm6;9ERq{*goXtOI%
!%0O|(3I3{FTH5md4koGTu;|K0@TDpV<{#=ggw7OiJ77^pV4Kg==#YZJx}Nh<N<J%xv!hmPUR<wQ)%!nqcTsWVtpPv2zTpR3t88y
|Jo-Dy;29ag_6IT1)di{=#G2}msve2+3qfls9}bY$*-poJe$Y#HPtOy=l$3Q<>VW9rBayF((7iC$O{*O!Dhw7=n@Inm<Ej#fzHt!
+dIO7PDSe!%hpgW>QugD;)qU7AmUP9mkQVbL3M*wjX`z8)bc59NIrrO80J9Xx=R53-lk%>9l)5c!V*`Egd}**uDOV02*7f2-KYso
mTN~#k1%>8&N6q<JvMN|i0)3Zb_2tY=yH`$W-EZ{cp+r7*3^VpUb=5~qs6A?Hmp9awXMh21N8W?ii&>K)Vhnld*8?0uvPRP)AEJB
l>udHN1^x{`TN${AHG+i18L!|*d7dw*2M(w)CUt#(-^b(VWAO1-J7iGNuT&BN$Bz3Ss5G|)J*&5=M`GtH!n2nJ|D3dQRw0NBRcr~
WZ4sSAT0eS7c|xVXda|#Gk;-wp$opK``k5Ams+4+Lt*t*S4zH#04@fv-Z-Jg`?%KCn2E;u*{#m`9B;{zZ_|jM^<3I@$>3={<h-=O
>nD*{AW}E}-x#n2^0@;|W&d(4vDd#=cWKBsGX=5s;Z8!?+!+hU-aD*<cF73+>obQLZ%~DfaeMo4$+=B2@KplFdTuAsKJ`w1m4<=W
18hpV`>)X_3qxM&e~^kkH`tni+_~P3$LfdNX^Q9*A!_tIgFGgeqi%j&a17;4Y)QT-rjD)2;!aD)UfSfPREX+fn`xi*cTM7#IB5W)
hh2xgO1Z!P)>#^RuDYO<E8gV5BQc~A{5e*N<16s;#yR*p`9A>MqbHry{kYBElv8n|SOYl*y+<=R-;#JtiLqNzrxHYfi>e|sg%bwM
jlU_E{~NLi-SoLY!Q&?@sDQ`e8b{%<FRX>JrMp*wkCYz0-af+h;(;BzrO~=YVfp0yw8<JBV$&<@9ITA-x71TZHSB>4Ua)WhD7SQ~
Rdyiq*gxny8v6;`M4Ga$6CfOZ6w7gWvfST@7EOnby8Gcu2Geo!TIiDt)8$Rpwep=Md<@I|6035KEL$`|hW#;$e@__wKH#{6f78q!
Phc{r@fN_Y|A112!m}{@XQYYYZh%H12pK<&^44Fr+>APX{r~Y8ut;}MvePR-UjwomzAsEczsPxsF(j?`Q*g66%a8-bz4q_7FfSiK
7-Cqz_diR4jecMffCwVS`q4PV6`n-sbSU)B^53{Q=@M|8C-V<3iCA@-K>$5iyZQ5FnN61x!T8*=v_=jZSZUa6Vv~O39@*UPuR2gN
19vG$kB_y#J!)MtJAt@zFg8fVJsbhYU3JGQoA{(~2^-^w=M<-|2@Y0I%{7RTHzil-M%!ErTEu1od`#dond(8otR|#JY=TO)WwJE~
zHFY)(&e7gU85u#k_(xTcM2ZTSV61i^z4O$r1D7j4=X{=5Q+3dk2A#8pr&Fq5Qa??Eo-KsWd%m;)=_eL4;}J{$*1POpyDF5^!xqp
aSioI{CJOV-*GLv_a<{T@gImGxgG_p`4k?il&Iasf~#;vJW;Lgy2G5u91L1|@DX94DvrdLI4;|NyVq?VaWv94QPUWbz&a(!g9N{0
O~9Y&S>@FPLgw{lPFhVO1A$ohP{p-SnAJ%b+*6!EfSsW%VeRP-R&!5GO;`LGde6bHeqfCT%~9uKehbi6j9?>XlleoX6s(JOzsq6_
uNMK=vyyqTh4g=+VCKw~>W67pao?VC5Q~m{0S6!8W)4SRZp>kx+hIlju~5<*vGz?q$i!_8z#BB>Sp<#~y3Mq&X5GQ&=7$7tMpQis
meOS#rgwj3+*8P+`Yy_s1dnWP&zW21@TMS-Y>xBTR^OT#LTXPcgx~R#M07T~)6g3RR-OdwYYPp8Pf;1`iXwNO02==<d$A0|jt<yP
k%iRV)z;2n?oN}pr<n7sr)4>Hsgdt{-WrPOT*0>V4{~Ny70Oh7*<^h?-B4em{=L#eMJDR+vX8RaYtzF19XKKX(QrwZ;4}drypGiB
W&=AG5;&=(1zPO_CA1C*U_eg3#eS7T+eSN8q*9TGs8+DYjfEcDg7vkEyyPsyU?Y_?rcCDkgu`1kzGy>XaJXhWl&}6n!b_pw2K8_$
gc7Y4A?_Z8;~WPpUIcpbFe@y<izz@7zSMcCpHD9N+F`Yf+wBP|kx7o^0YjysbC|u)EpeRLcAPn)sMaq0F+LK8*BEsj`ily5sm#%?
q{{a^SV==YB{8Jj2R1qd45*yB1gu9-+q|zOQKJ_^7zz7QzvcGuq8*{<);s9#|Cs<}F#42E1U(24jF7o7pyly)*s=^^67_Q|CNtkN
_H<lvlG}u+0_(aWf5v4}hgnWd(Bd6y*T)}`y!jp+i?EU$ZU#A<?!)I~<MY1(p$!KMd7_CDleDNbk=z4>>D^kShyTf!PxvvIAFEzq
A-FLc73us#W~za#*wFD$AU)d0)#N8hCWnw6pFkJf@bWEVq{0+iqz>?`@V(oJrqcq<$y>HU)ZNBhCJlgAR7`Wfze;TFeR4sDA$Kdf
|HEKPM(x9*Z!`>9^nkvGt|76ShhiQu(VD>BzaZLp0+MQ7JwoIa_<M@7;$q{BUIc%gPJ&4VdnCw@1~0aDKAmb%k*Py>bWSm_sm~z^
C5z>O^hM__?CE6l6ItKsGr3i;X@Uvx3%t~bHgFS+=9q;9g+3dsog3o@jN>neKW!=ru7ebiQpDHJ1{MN4U;jV^n$wz6x!kMn>^m+Y
0t$H_bN5|-zKRd~FUx1m9*4f|0zRQ}F~!^>Pdi#xBlDs%tgQ{a&PTo3^0MsLeX)y3tg~qn3`hOg!IU^3hMk^wv$8&?D-{Mlp11AR
=q-a7^^u<!Y^drKmlP<$d4Cmd7BbhAYrWFl$zr7ILrfwL^pXJ@8KzQ@-xWQVBU})xUsL4Km2T>jg)<94nhp?dM<yGgbMS5I(o45M
4si@9%RR~X=U%eDzQwN<2@MY6wv?DcFIMTt#%>1An$!IOcsiLJX$&Gb*$#V9-z5m=`!Sw^)1;`FInW*A9?KN*YSY_DweDM`bRWXK
+_<Ht*Y0CzXT_o;gTT#Fg)4tvBoqiya}wQpR$S(j+?EJ!ly&&Ct5=VZERc(xL-`<+!3(wloq8+FNGtdY#0Dv-fNpUoN*6@{EJ|nD
*Um=;j0VL`%1nkzBlRe#S2|+Be7g1M)Zk|OP77QDl+K_<`mD936e5);GgST#n#v=c{lOE1`(Zjop~H~B&`XiJyxR?$k<P|+w)r~*
Pqyy1rpmAD^=D#~dg=_pgZE@xeol|SeB#CX)KT8lk;T4E<BXq(%h3?c90gbmV`V0*n~@pBne)+RhRK$0hLvy#Yo8Gs81wgx&$*8*
bBs61ghqFk@@0uq0s{oW4nwCGv~Q-DTny$f<uUVPOp;$f>&LB#IzABis$JtJ%tM4V4{>EUw)khB@@OjL2I&fV;>*+hx=RF}j!Vzz
Ytw*emzIXsnqRYcp}he!xnmJ(Iad_@+z{}W1>AfKwdld|!#V#Wdn3Zdt1L+MR3SQFLZ5j@`o{z1#R|Br`b4B1j{7!&S^^^Xs7VRJ
eVzvA!6n!1xN8s^u<L!r^8GM*xQKyT+q4}a79))*DkMD;v<9*(Rb?Zl{P_j(G4ZiUm*t%7bqm5Ml*-DF*W{G4MkJ_CPHyq|a^M87
b-tS7k!RD~85J_yTQEA9UrH&XZH@s6{Shf}BD2Huj^c^OG(rvC;70PE82^JOp>U+zRyuu4;DqzU>Tds69=@?$#0WbgoodVFHzn7l
vR;h};mC&WM;ha&UkD>Hb~HPpE)<MCaN{TYSASY4qk?)gtCSP&UaS?(Da#IDLK=hov|4y+35f>*IUsF?2MVBCI`YKwDLY49oy7xo
;mQS!*mi(}x_J8`wd4yErI3Aq$lN~t^J$4y=BvorgSk~lOTQI6(N|H(Z!z7EOHyb75uAOT$52;!rSW#$pLBh@z@){B011PmHFbIK
G3|YL67d0}eFaXIcchoC`}AoTNP)<>UU}DGP>{EV3y~&J2v&tVGFv&)UesYIwEuuW7@$9hDBOj>Zai_3<IlUETM!WR@%mo1s3?c;
Mha%hLPoC>zaK?UTQyaEkPBjTLBs#K5eylEe&URlBPuOT)>@6^r*`hcV}l$9;hDil3)=TXIKE){DGN-EQ-J9Yt{e;Mmey>_Q`bP+
kG$FI_H?~VIP9ns#+Efo@*rwPH&7Ksw@D~bGp3L(({gsDgMW-_h7)w%vXUtKRSW*%Vlot1I&1}K4m>2P`#&N;nkCfxW$EzCHnB+;
e9|ovqPG)1d2Sh;lU&=%g<RK`l8y|FHM^Y}75hP${P88~PJdq+gBSFh#g1tL$uaCZXv&_8>?zVH1!^yXxJ1OvmGKm-j@2X<*y#6E
z~jnpCyYjLjxw=<Oc~vzjRMvT&;=z*Vd~lRM;X4qsoxJlUcnzY8*zapC&|{UADfECOnOd#`(xePy~^;dRhF0>AchA5-4Dej4g5+b
1I@Z3=(Uf|#tN=JS|nw53E8&Vb>^qdi~pAtJ&HsfiUNrZQ&l$UO_(3-wlp>eoCd0;msrzFDYRqi!`(AO>ld{I1SDWI?O>Ty$OTPA
TQZA(<)~aylMXhNNSQPN7`gFoAP`W)uR9t{1DCI3ucz_T*mzecMfWjo+Y5Pcnsmrt5<Xi>5MrpqS+-m=!*8%(qoZC$97ewN{&&%u
Qw`PL$5DGor;NI@zcV=@ffTEcPRihH;)_bR^Mn^EIH8Y^jaJ@e6fTwI1~U%76}+T7D>IBI1r_lDzdfEJP{8EcZk5k#nT>7qtZHuG
MR9S(B+PbH5<P~B5~!l$uQoNeaOJCHfvxHz33TgkuwdM6SgW`$LuR7wflXH^3pD@hec%Y-{qpO?5YkjK0TDZcE1{(T|BAe74-ldh
d%@}%YG2KMk&<5C4azU3@{1nLoZs|XFcQe@Sj{8O;OQA@SXxNsuVe-u%x={WjDGs*YuywVA`qjSY+Ss%WJ8`jW)Dp7k930|G6inN
_o>UYn4+WkpKBUz9kiV4g>A*}#&vu)65``lcF8r7@#bK;xd%37z2h1>fG?f;EJ;7`><#}!lW>*%47?s_S`+Wdd=_3dPj|UtN)2_I
_U=W`UrIv+LI~h%quyTdpab!j<O<ln{@BpP+#*x701OZHHWyT}u2L*!5B+T{EK}BWn#l@C@f`aL&QTHWFz;a+_f;#2=I}m>mY&9x
B5Ob`f5h4w8Z4m;OMVb^2f)IsO1`=t89j)~c7g;o{7B(W4@)frvHBgh!-oqocI!R&gv_XwS7Zx>tqPyMKTdQ?MF-SYWZ@u!XZSzG
y*Bx&Gw2+%6sNA6VX&_91+y7H5<JIndGc2H&etqoLg`>7bG~k+-b(Yw%3&x9)nn(xGq#|b1tuz?GyBC#NVc?Jtl172!0I&_52Nf!
r5795di-WY)WBYEb+nOK74hY#<BxcBBh4Qw@q+@7lKg_R2wmnGF+-ay^Ixl}#;(G^TiJgWPq8s(K*Io000Ztk2(MMitwm{3cR#*w
PVqg3p4ZqGi3_~RzjHbxj_K37jPX>=(&qhqti0OvY+(Z|NQa(-T{i&9KI<r+-(<9Ep&tqvLGZq6MzWn=<>{-~<`WqN=rVVKVV~E$
S8!;iVdh})w!(!OLD%|FH2o;saM&+e%0zT1JQfDAQXC0g6BRm?hA&alcYBZ#5(MGq7VBoY2TD{A7*k#A32r>S0oqj#%rpet*#lyL
!HqV|G;IMVEtjTXMvfXzLteV=l*KxoVIvJ=B|rQ<K{N2yY&p-4i)ypig&v(MS&uw7{c&TUiWSg}a`dgn3;fo2plFA1lGdSSXhf=Z
H8bP}<_1wR*N?2`#^&1hvXFg!F&R0^EpuVab9qv73g&|;0Cnz5`;K`kg1W5@S51VB+jm1&keW6o1!ea)B9g@I-0$wQ$r~A%Gfs<4
@MH_AT}>h6`?o-6LbOudAk6RsJkHLWb^fnADv@Pu5ts%6)6I6?CBJ0!nXC}Od3>nYMvF$=+krYTVs1!eyvqFXz7SyJ7R|!h((UdZ
V!*$l796^JV;Ypi=8Lc3;m?(`u!X*-OLNxJkGyyLq}wxoL8tV?MC_>ZZqMzhmS5i}4m3XE8UGJ-I<O&OX0u;4!B>xXgWQiuJM>$U
jR1ffH`flgUp%{m(w7GgbMf|PM)`*>lE#&uo{Y1K!?D-M!XJ*(-v*|@{(vjn{28p#NJl`fhHTW7u~6L85<fc<szH809#O}aaWJcm
DA)zCWc0hD?MbCZj?*8Am;sA7>Std9&*#_L^8&xFJpz%OUwwMeUJfd<zJIE2M<8NC+L7}eO)1kBY~2qG?y*&1T>hyweiekf<`mKa
>5HhEpjWzPv)2oAF9!7Z-sqaF0$V#~%{>8I$gLx%Z3H1Sl~@2#|3zEOhlt7YIQXyx+V;?7Ap#YX5xiZ)!g4~OMMHKk!fjeJ?57w0
$eh}*aJK+e&PTiW$=+#=V%XnhMV}Pb!mFW*kBc21?g;Jz-MDrq|IZFbvdY>?3n$=dav->b{&6-?Z1{XTO#nJ@MrHsur6!nan%8tr
E7bjk0sh#?yaM&2s<$c<qX;f-Vj&R-nv&AD(^n-?U$pyW$5tuN-uIhkKqFQ&R1d*n9Qsq>3*WQ}Kfs#l1kGjBD%trJYlTH}WaVfu
oFRfd_8+~>^{+)Vlg5;q@s61z`)0fKN73edIzDzF6-ydTPx4-yOaM*E_giKdd|4}HKrTS8jsdE+ab+7iJypG8d|`A{u8KNPXV1hj
e2bXDfu+R|xb*RW{8LwH-x1y@IQ3x=jY!8wQ(o!3bS0DVj$R=T%T8CVF&eDzi95ekx9!w!P*JB*Fcl1YOTUS$!=Y$;gblgaBIi*p
TQFT8KyqOMtDdalOXarGf#Il~UuT7xW#=0GG?A<bC@5X1?NH47Pb-t?ZQH-g+=Q}kZ9Z(A|1^W8&lD)cPAt#c!iq~8Hc~~$8?H<5
v3~jS^3l+$h><g@JN|&PxrZ!Fn?NK<z?+Q#cYH2<0RXOxESy{7OO(>58I)GdIby|_kMZ(jHP2Xvkn#o4p8{N>>=|6=w>kr#8>pBG
rG>kAhS6L>(#AAPJ?6oPUj4YGwMhdpo}aL1I8azFcin2|dJW9r(ajV-L>_SM;VnYoYd@6`E@uZwm^^G~jN89ipN@BV_5K9maMdC?
BKsxNb}I6Tr7JieQg=w09DJ%nYO)9_>zFXB-X3bH)!O=$a)BB8ClIiC`28-T5AULaE2?Ev7shn!R8Sj!H9(6?96#s$mrN12>y6dk
xtnQAzm-+x9-4;Nno8TQPpOH^#&sTf2|&j`3}uL%aOMMg;M%2y(v+{ie<amppK=0Gt;epA;KK<kr)L{rhg!c8Dbj!B8}~2nSCN-g
Ky3dC(gSj}H%|L#mMc;)|CMsKBdxYs^CcGN)u^9cSI&=0YFp(Hz=CQ$q4EHj{qi$%nQ)9?ZwP(TbLMwIfF$t15XB@L>W%s@+$^+(
d3)hwh6&%Nx+GcQU>kAX+c;<+X$m)g<C2wNG;oQ(?`x+4RU^5C)H)2B`x_gxa+RsgGW;5|8FD&)^%P`2sF|`6eKh2X;}z?P%2Qy+
b9{VME|yL3Lt-C~4mBj*nURc}IM_}+Vbmyu!E(7h<6?E7j{%6`Uz7q-3<+WUg(`S1dCC>F7%@)f=?rBWmX>7Q#y!FED;@Q3LiUTv
80tdQJ+fcPVxD8F%|*8Uu5`K)2)MxFG4#H{ESI+twv$Cld!o^>wfm1~z0!d&C(UZ*gbP_jTssiY0Pc{bqFsuG3%&q1-9DTGw$WI#
_#a5>l%4hDFb4QATX>Lf3;OF<qz9!!130M2v~i*6J=>fY{i-R|?8pLC0|lzGYb(KC$atnLWhtMK>!(0g3PPZ7on7ef;vmh7JDXV%
Ggh)<UeRdH=b$6~GMs>pkLD|;0Gt(}svyJ<&7q|I>4jfQyQUSX8erQhvyoczHq0ox+;C_J9)GIrRU))h)RTV?fAU+@fofPn@gvux
T*0two9%L&?LW2K5ys!!dSZHSWYFT`vowgXIpd`%tYbT({5`D1MI2&s*RnxlG^01l(Aa6I(wHS+Uo1<<{LNV4>WI7HbGzDHlNgMq
C8Udknza<z<(t-RFAS%;fwG+rh7ZL+;`%6FK-6!J1I{fe(*w}ccr!$JymI5$)#3B|tE(gp|IDQQYW$432kt)(!S##8>qHs9X9ubl
@-qI^E<ao<l;`2;xg0!)j;~G0B!XhKG@>7oW)|=AvY;oDkYak?Q|Z-0$G~SQ^X%HONy8x8&r=!ILh&U_+wkY9zD&a*yNTZ5^aU8g
oLZM=QshM}A|C40;^^ytazjURG+WPic0p7?Y*9o^H128}gIqQ{@6cfnY()wg6hf_&Ws6Pa+32x!JW^q1OOD`#0_kD8Fm%B3cb=Wl
U#ZUsJ82P4dIQV2L7N6&nk5PJoKqfp&O9>_g}Tt|GJ6|nCEAB}`J_*YFme{%kV?Jv4Ih95)?^pX&}9^?D(3LYwq<3vIL?AMX4cSL
bV+Q0Z@rG=bbEl%YR$+b46(lQatdjU3?^wLVR9xs*LBj;=^B@D>RBnp3x7@khDJE6vtRH>^JNP>OC_^LL+k$$vdD+YQDZ}WA@mbg
?vT|iIM_C!e2eoQ7xS=d(s39<Zku|wPCwqOEOw>%L^Xf12$%=TEA`4)eGQEV=Q~PSN=%vFgkP6N{D3Rh(4bcXqhCu8a+F!9_~wA&
IGhdqOZDWtR>~<!$p?*suPqTOz+yvZS^+ysch6K;oE4oFK97r%QCdr0j65W=a^OY**1A|2P#Btxn>5YcrE}ZEM~n{<b98wXqT7xO
TgntMh}$?|uYwzdl_XjZ1;&ahQzBCwG>QQN98F$V5h;#=_U-V$?KW$@;==fB>)-PHpsYbWLsWH6J=aldby|q$%eZRKud7nUdStdY
z6Tp}8af2fMwG3AQDy)_ZIa;Vpym<(DG618(Fy3Sl|XY;-kYjMAStgw&s9n$WDFDb-{F+e(%!e>g#rSRQ!2>aXl+F+m-*Tqo+OTI
2j3oCn`GYSa)#;R-3L*n<5RisX}-VGYPjE9y07Hlv2UzCA(NcxQxLflG#&){#|u_{3Zz!gn7kE0a`00{jRX6*@Um@5Lhe&d#5(g|
dolcR{Gdf@&<Tl`e66Z(e%{TDCc}Wp8Jc$y#mmbr=-#F^ymKj)<X%?Q-fex^DE;T85z&tYN$6UAsi-6bd#np}hv0(j6S=2_eE&S$
Y$0!Cysp!HxS`9i`zVTe;uS3&`N0hl44UCb8MPnzkjZT4I*Ogj+Xc@3Z$6-R67he<*6lGKuYLO%ta&wr!6smOKexENTcl93kt>>&
_=c2E#Uu}*qFordNzvckfNOs5$tzkk7~mRmM2IUn-Y=QV2RYu@i&|E5c=rGt`cV<(N8LzpSjt*5gl^zU#G}9Vx9zl=<NSTaPlF#H
?NziJZHJ?Ve1}`jz2pkeX+bvJNpz|O1+<Q#UaiF6WN-gi2wblPiRM0qruOogWM24-&X2?6_3CB{|A5Obc&#pDlP0lCNwq2nH{Emg
FD~005k5wIIiTgzu}1VfKVf3_Tk!mFBFwAo!U}L~L*?xcOno#3Nn576yMZEqsOpy95mN6|YPOQb9lG<T<Wfzyz9J7yx^k2KW8<Dz
Jbc%2{h(j@Xtw38IpAebPp6p#`BCUjB}kvSdd*)0(RSFf*}Q2OvDA((ycw%4CTKv$-JI9VYQeqgl)zj2tJZ$7ApP2M>p;p^21A%n
GuTEc8LF1TZSfMU6i`wp8wqo@#xHNI+yeO+$(&3wT5bP<nuosd>KTCS2~&b3w{qB{CB95?f1Fz5{DJV5rO`F};_r5}Z=zq{GJ)C1
b8fwn94PdoDw8fDQ!^gFOvt9QmMTnnqAZX{tY-9SRM`eBvfTBzays6y-L~ubts3bk={~*&aqS3YeVR}lt@htX4Y+*)W&VbZFV8V%
Fm3|#b^#qjC=$!5^aNgsb=3cjTVydz_tzQPXhe7XrP}yH(5hPhzR}}rn@8wc0}%l^|3+aiEv>5%2jyyFF+E~_=JJh8^z(PY#Z?TG
{J|YZ7dB4)V0a11yy|J|2~G4oUr%|`umVvjZuqKcU0ETA`Y0C?Kj)NJod2frCR(Bb;xZEQu+cqkyPp*B7m)WP*(MeJLonIarGlc5
Prk9a38egCnCfoi(TpccDHV#cKoaDYTxts4o!FXs?RfS2jel2#Jn>oZw?memn>wWDGmX}w6zaPWUt6KWt^UI=4anw=+Y}b_+a$~Q
m~BMEKk^?Wk4FY0_!#IBWJ^N$uN1f}C7;oo9E_m90y9TEg--IN|7K&xMfk9CW(Mv2y|Z#_H%mcb+2v^p==qA$!DO*&RVVY14-I+e
<3A1z8|?4WYF&-84p*QosM;7=MvsVB5nZ=ho}C(05H&9!Q&XH7dM_P)7%nl{r9XUgoS`C^1p{I4?a1nV%+=_lGGU9~?d&JgGxjw*
8i_nTF*A(3134JOzr4Ft1e1WYBeBCqVuW6Rpk>~CXB|sTm4jWV+yw<wfTv5#>&}(kQSY<pv*?gcOU(smDpJ2-#!{!osk9{a3I4=;
f{mJa#|{iWkB_&0Io|lk$~q*VhP8K>b!gN_=_8Xwa{<85_T-SmV+dz*KONovBM7|4noDS(+b?5NaG#=Ml99J!&Et$I@B|%idmDTC
tI4_uHYyYlTt!}ee|DKe$;?p|w+n|{kdwi{d+c3O+bPrsdVcob9GgIaJeT`QNWnDZ+~tXsagG01;`}f=tf;KQjJ^dnGZaY;Knx}b
8bi@lEzPF!uP?(OjIGA$n5Y$3$F4dUcPBp+<vhQPQ~~~CaCuL?)Byea3_ZlSN(+EpnSC?V`+ZvZSKxZU9meg|>h-OnIW{3=8Y=mY
N?jaSgdSi#Wj^TiXi4^&yfkY5d3f_H?qN6VS{!j+aM3TQ+aZdFHyv{Zb_Z5%1|Pp0^Agc%gB%6-NvzwoAr=@-+<~NA+l#t;mda3Y
-yBB_TX?H%#}P%$w&O!W7O4)X`P=0I&VkJYc+%xS8v(7hqLQGY5tk7!>Z!|vG0dkYxYnKoal>7!*hYxG6^l2Y;!H&1<fVMVoF1;M
%<#5z77an&avoo*ge&MBl5IL76V^JXc86ako@ES|V?I%0iseumdnFpYg?@cLe;X#qV^~&#nT_ZW`|)<gH=3%21U?z+E-{m8uj%M$
+enss+{}2})m@JYW8Q?#F#^BvOgZU3d*>~=PelFqw;I{6$9BVKG}$*ytZq7PRA;dM1w_F);U?>NhuXX(`;~fCdJDC4<m5#F#d5MB
t&9iwf~>2!h{_0muFGc$O!iO`h{_I@ReZ1l+_c_bU>WOBxurjDx4gP3`iVTS<cSErM*m>bGGxd!CDthzA|^|}L+$VxpE^cOxSed<
7jcY)Ke_j&55;|4gMU7KQ0DCGD=Hp67?3o^#4N%Llm3vG9=QNnLU>(ZA475S`E|Jb^oj^cH65+rsMHQ3#*Z6z8>B<h9Q_zuD683&
DgPUf52uG^pI#4+<~L-<lFaVrcUUvsudMJ9|Fpp$Pl66d%#zpkh%LB9><=1I&pu%>Z!|Csm=#xRc*9H*2#rg$>A#m6U=m|$>$N8g
OmX5d|M`4~TQDbe*W#8G8dC}U&Lmt0?NTpesxm{tWM34D^Tm^eH*g8MwzJgFwKqZ0(7M!PIGcRZ$KF+OADT||-I@d%f(o}*Q4R{%
c8y-HK2Iqga$wg2y(F*Arm2LBgS&!S=mJRaBxR=7D7Hu#9cGD&h?sd`0^5tFssAtXGdI@{E#<^9>x-w%YBhjE+BNIX51wxMFjObW
ZLRqkAjjltVD`02Re>(RVaJ)}(h#YZENF8`=SG+orKjtXf-q6vKBX6+4f0MWWfHv#8uquHo$%<Ip$%o@;miwqnD~0Ne{BqwhmN{>
Ws30Z=>xSVld8u(O-_Aw80TxB_F#h6f1s?;aU!%e`Fj9cCyeGL!N))4fAKW<VFJa6M@9DGjq_ozz-V=I%==|lQXFU?dH(z&z85Qx
u!JLhRT(CbnIZ!|#KDW9ok9Odg;hsn3<;Cc@PyTK|M^|)zdbdv?!5A02(~`BaFIl*bQk9i;&FBD8AiaujpzJ^15?1i{VQ9nX3qEW
awAy8+0PcBhX>5vS?}&2F*fu*xL_(itlCb7J>AuaIH3Zc2u)Vp*~Cq<kxMbeG)AhaaT=82@=q8?kyg-nx<@0>aXbT9=lZu&Mkq@G
r**BBjt(Pg9WfqT<CVnQbn<f~)sKyK5aU&H_Vx=eV<f6clu-9E$S0d{p*EIy_M7n`qInwM8XQLs1adn|ps+uEY-zM#`%%X)ghxO2
M9WWrg)ESLF@U=PWVP-pcvTnK8<bcW>6W<j@kP4WtWPUBs`*F<a>brcsIo^d7f%(%BFAB_r@1boApQu-B2gcYFZe{xo$qbu`Mz%r
Wca}=jQQmn?ijFQmfp&aiM$~_J#w6d46baNK~sKSI8i(|S>Up2MKK`8#uk$4UVJS1MvXUg%J$|1GM@LXi;=-stFcNfI%;;9k>m;y
e8j{T>NxEF+0J2Cf9VVtXVMhWH4sVMEhkR&L?g-{n<P@p#yCQ0Jy{*_DjI~t{p{?gRQud7T38^0YkRIh)np=pcbEW<RBkjV-p#!t
+N6)VuX!?;fUKpir_wQ>s#DP9#C_4$iM)8{6`O~z`SDM?cA{Vb&5={>9i6Mi?b*bVoT1E|fSM)^fzk;U#YY{Lkc{qjDN;oB0Q@L*
^xTF@NZL_@ewWdj8z}C)_k<JR#6-}xD5+(VqmQcBMt7b?>-ZiLN|zzIv`R@9^XL#_In()RoT&MZp6mlI_6uJ6YRu!J!IEv)(AhI*
*>0btJTJePz#SoewbbyTBmi89fa>lnQO^RFQ}7A#degJTIm2rmy7qL}8?7_~BKS>~lr|G*!&x<Q1$Nq$_1diKd=}6jP2M2I_~fTe
mIaMd;R{)lgF*c!qeX~YK@5Ck8H4L)$Sp1l^d#%(PY(WqbL-hT6n}x9b1B0gD!9&ktigY_aWsQt3df)4I0?Rs7eSf8!uG<IZF)ns
bK3Y+G$rGUiwBQI`@;?Fw(jy&WbF1x0SXWw5@K3IDSMUt%~Z)W>&nKYbD9+r(0xUz%u*6W4#cT-v??s^$Quz%_?pnP17jR>eRO0$
&LPuyK%$c`IQD~Dy*bQ>L^Qb>S^fz>iPNPjokX3BviBmS1`(&-$ifN}l?aRz&=eFs>evWQ<PlK`b1&BiWceKbX0u_*K>pKc-lfJr
D`fp8uwboR4biIpE4(-jFKr6m)9=W|c%O2S>=aC87vL}6=;qr-{TL)^e?l<Ad8waLM1-ot?m=S@MP|Mdwo{v`DhRfQ%um@Y*wk=j
82lT@)|WTN{0RI=Tj_A9GJexy-}DD@(Lt|;(~?->z&G$$SiaScOy>p4CMLySuUJpHVkagg8tn5m7L%-surHiid$cY{s;y@T2-U3$
Lwz!E#%Y<QQPDp1qe37t9)<^_cfYhITn<y!#oUns#!09Z<!dx>98Z(o+#}VY>qyfc42pwUG!E7|KJ%EmrWxiAO+J%L+$pG#B7SA?
9|<_u+|(a$p2A5CTs}o=x#z~5{|aBNcS3|)wah0WScHMS6D`~Mh2hanx%926K_c;9QolqIFam7QR{R>J*dNUV<1Y!t{>0U_Z(?<a
1on*(0ALSC<^Lo(54A;vayY$6W^*;m#G-?-e$CFQcMJv`(}N+3Iw5ul-xS%z<Opfq?r%<)_ZM+Vi5zxzG@6gI)_h#vXwl-A@iLl0
BWp;izDvux6ZB9v#fIB8?In%a0l9Xb=$@T-+4Ok0m8=KIt!h3Avl57sZ16*g*YQ)ti35Fpxtj-4G`6c!5+jlqN~NWyeF6I~JT?{l
xai?1Gw1itlX1hs=XZ|w$mCAEb@&}>zMYmW-iSMlIgC{W!1Z;zIbT>){W(w_cOVvnbK@TFJ8wu1HwUnSPVs5uXja=&z$2Gl5-DOy
7l@N+%0XoQVsyhWc>TY#-S05D$fmhVs-3mIFRj^%%`cn}Zu+BBel!v?XkeHTWpAZMvh-G4#o&xgvWJq$EAAKn3zV>MsyjQ?e0N*K
sKyOfmL=zyFDP5&p;bTsgM^zyGCn?-_J8ikQubtT273u;Lo6!Q+0PwXMzxbVN%ZdjkFk8>-)L6$>Y(9g^T8wbt)In^legV*df%eU
;U0#Bhk<#_PfmdE_AZ%9FwU`CqLK>KmUJO)(`aL+R8a1A{*)`u8q7JpmiT_}S=B7XD)vn6OGWT#%}lDMO&iAVIH2>@*u6yGeq7@`
pbjzUH|6sIoN{1<;Rl>&DQ#*LdfnGv?Pr=0mdJbVtszVA41dBNhz|=?{P-|DhW0fV2p=1xyEL$d0y6qhd~{PXD|ILY$kTLW4RnE1
gOxTOW~^zpD}w5;kA7HTf+%XAPDkrRugi`g$byrAK?Vtvm5G|VEnn<_yGSY0x}j(7B>Ung2Kfb={Z+WA41_ht9o9QxFC@YhoRS6Y
o68$o;LYCQ&keuGH^?FD?S!PbEd23ofx?a$`#;{R`F(p+L9Ki>46Dy2AvjQTBz=HQ)$-677?$E73KbA{{>SE=l?}ZZDQ_VoPy*nf
2jDQpX|8)nn6V;ksq_MvM2E7}DQrYa58vx>uBy;MJnYQ1;Tm%Ud4*NmvvZHM<2F^zDe1e<c79WlV}HlJ<7_qbuFLLwf~kFvj}dSy
6@}{(*$b>-q+3Ya8gt_A3byVGLJXE+<_{NOna#sy?!@r3O}P{!CR%Z-T?Q9j8isWks*gF=WY_Gt<!1w-V~4!yj%Sl@`nJNUrq&mo
pMEy<m9XGhY}9PWBi+Lj^KGN{_CJIO`2G<5m~$r1U|`s;B;S9DRMXFvVQMBy<?;OYHO?zb9dUI~d}K$gp(vC}$$Al!o|T7kZOQwM
r(<OX7DG*9q+MXD*?A)2Q$*`}2~PzkvpT@Te2UxRG2b6Bc{bV#reZCUhb=`wawz(#_MsM}%yd?&t*EA`6)VY+BD7GG91@mN5SWk|
qSSZb@oNlb^dS0_i16CAP^9<YGxnxG%r2l(*cil`DF#MhGKN)-SO?63uD)7u0W=*mOeaxE$OUNK1v_Yebb!2Qq&OqH_oh0^sZ+^*
F*q=PJ7iN)<OUcMqpRbv%6m3(>*WFMwWSglXCzcuMO#!<j6G2*sy$hM_eK!6liz(_X1^>G=dq}*>_>o?W>>E3ct@P>gY>tucmXeO
Oc51GBkhh7A&h#B@+30gX|A@4qhl*A@>{@DaMa&VdFTntxJr;mbzL)Z*}t`EhT@mrz{^4E4rHic1{%sMe%m~#oeYw-Dd-+)d8dFA
j)t)U6B>uE3_=m*0Lz$OLm;XwX-6OG`Swa6)l6tP|NOnr&Z2+qKIHXQ<^Ahb?{E4Ah}S!$!__oWxFEMfn8-xEm@TLWK1c?|Bx40^
T@NAxN+vtRK&Ld*in8U1m5h(b_;!)YZ$&bt+7qDvlTlu?qf{?+q$Uj)Q|?AHJPfh%JYJ8$V~0g)fJ^-5kM^8~lHi*3jo&;|syZq{
3)OvQG8<EQt_xB{`pAUJw+c@4TzzX-((K)yCzMz3p7X%ElY17(+JAE3tKVk4i4roDXH;_Kxe$OWQmnbWg6C%+A62%>!3tMsO2Xh6
p(<ClhvTrW%|47-7R?*8Kx=wn=Y26{4dz*MX!mg8n-ai!AF4h6Qsm-q6WQbkawwNvL4`ebINpMqm8~XmpGg$SQLTmb);IatUjAme
+F$r@hIDcH4kiAt_mHO)GtLtGO&ncZhWdg}*W$t8m0>$9S0^wX=d-yAL#EO3Sixw@FHW&^^0%s533FN8LgJPxFAF0sKl;zEl0X@T
gCNjK_{ohsNl-&Ad)-Mr!`?rc7DyzU!bd!`=~>_2EcR^B9zcP!_sr@p-}W{E+xH&2nieHBY(y1yJ2mTE8EsGHsum){C+{_#8I*UG
%^;Q{A4dTz)zHM2O{=s~c-os4Eh{L5&RY4iM6nt>f-=K18qr|I$XV7iBPLxuZX5zKr0Ix3yLGeZBMS_6&+m^K-YvngLCX{6Fe|sT
4J*H+)O=qaGU50ULSml&ZYk6sb<1wsb&NY7(+6BT#ouLSVdHZ&55s+-nTo#{`Px7DfcJKSh3t<6->C5;Ge(P&91Uvf0t7-p1DGq^
vQAksHmnfUb?pvrF@T-rQ10X{pAMTlTU<BphyOOCg9Y+QH047`{&oGW3ghHkEdE?~ZojHxj9)f;Y@iDd6g)NR0eqDBy!j%#A!A`=
&3{X}|0-~e^(grVf;mhEROL~%ZeMHVSKkbV=?8>ay1$g^Z;X8%&SJd442fQ4vAY!NlqgMCIGCW6OzBjp^I4MIjJN%6e0hXR@hJ^_
7bssFc01K`4oZ=7<x=61Cuv@j0ixWa*Y)Ae?*5j-7`4*FLvM}`tge8U#N{`>vT?9jXbVN~!WG@%`Yu5Dp#2WiZA0WECx5^4=ksbR
CHi^+T+cZh7P$LXIj{}!qOed^ZcAb_#~=c{s3}Pj4l@36(QjmG10UJe8p^KtccvKmqu6eKbDKQ}cU2gHh%UGO15L^m-eTMa{k|bx
^8rLROQ4|2R4P(hp{b<g_nkIlt4Q;n1NFrCW&^AoNJ&q&$rw}o<5@6-vGy(t+_3bCv|=%lwLD37o<4xX_InYQM1ld=N)+C=`&}<T
HB1xC$ZVKB_4gNlu4XH}Bv)tkzqyo?2N&t^y)r1WBg-8$<xkJ`<#XE&>cQ)F|5z0yS$`9dPMwVMH`!8bSl-o#)<@psimmkk&PDEj
Uory285g2*wkesYSH~#Fg{=WKHuLfuH@=>Ls}F-G^HK_Jxs=6@M;g$@I>E-Q@IUO@ww5zdQs}8kW63CyC@bBbEVLs_`2()nz=vcB
VO~ufHceuR8o|=|ho5EmM`P9rfXeaU$tyqbfR+QYcU0bf50;M~DMHP7LwN0DT-z`vZL9^_vs8%<4RU9=P}@Yc0xN~&)V$*HC~AJV
CI>gW=13t^Kzq$SXcY%_>s2$Bwl<R)Jw5h~mDTodw_fB+i`3oO9<9lMkRz|0qvvz~!Uc%RlZHoQ3BCIB;o;BMF#DroJ42GJDnOW{
|3iv=h0qOab0uLDDT0nkb`q{0n*r|#-e89y61y5JGxwJEK~j%LhD4D4VDI_Z0pEs#J78s#A6yuZ^kO-ihTm`+IEKJ9|A*@S?t=E9
wCqR4rRuG_9pTn=H*$n0gsyy<1|Hrm<buE4IG>5?6Gnxjswzm;Wq~I)O%c%_%kOA}7w;=*(onB#PzPm5;8Am_30X7Ehrl8qh^=6R
O?i57<Ob|0n+zLa9h#3c_j_JH>f4SJ1?d;07?bc{SDo9cwv%=MK&9<@wq*;BVS}=zWzni$XjjpBAc@BPgpJB2sI!~|VP?Y?YF`Kd
f-BE?V&6M#%RNFsvab+ETWJ)7D;iV>4tQt>mR)wb?C(@L2^=(%j(m05LNN0tG8{$BHkI*HyJIjYg<h~x{*H7(wq%Pq-}BAnTQs5c
Ku4xe-k{SyoBxL<2N2~T4FP4dRgvSCw(PpTG<EfCq!&p386Dp!sdf96{7wK}E+!{3rXT%F6&5rX(cn5c8AE-z$aha}L($3x()JC4
R-n$5My5c7nkxW(Y`3DyS1ny@$J1@{39%Rl|4NNbk+R-1de0^BFD33^6j460t)Brn_nB^>@H!nPFp<RQ;ZCKHFr<#JBjbLxTI2AE
ksw~PJtiE1s>bsZ1T%IO0IpYqggRT?AGYsQgy6nB=?hZ(T5$TgH@W@Fx=Dp|@==&Z*XoXZ&}-!UD4q+~Il;y&I%1Rj$A25H!5T7i
A$J*(g@mq-CMBn75$CsWL=bdlBq_YJgau7U6ih3!Jrrj;mBPG6r9<KDs`%mV_q#H1qt6kKGQ!M9dd_N5hE#$&!F<#HOhZ?W>_nwj
+}8yH`r7q37O!atKVMdeSM;_tngp5lq5L#qa#X*T*^<9V+gxtvLLc#T+A1+X#(d!#gIP|h1j4+ecBTzhr6I`WwKPGeGrufSiIUs5
t+SQ+{&*QsJnnMK);(4v%vH(wTF_61tIr6&<Q*}uvClO>DO8Djn7Mgb#Z;zi!vS0}Ob#veZdjP0*XEm5xdx&=4Hta68jpz%c^UQb
lB4-^aaA6#7l$1t$AImO#nT?GAT-6cdhIQc9%p{57^;D6U#-B~2Z>+afJi?;zO5s>SUQw<K+u=jM+8ZBPk9V44H6`vTIPJZiqq>;
_)X?D%*eN8=CX|Yqu?l}iQCb={KP^#H9hq(p=XQ!Tvl?b!!Rqr;Xlv<yovE>#SoN143OdIK-Ir=Y_amlx4g1ObYe;k5eT+10tG%N
;1`ynbyW4nF%~020GuHj*BdJja0H5y_x7ih8Wp&%nZAGDfhzB&I7UX4^zHtfiAkQn?`#HOX#qI2q@1pgProuMC!Z+;X%GU#my#Kl
Z_WkUl&ZXc8)fwhl)prN$|&^af)q-OGWI|+$C59D6bGr|qkT<H4e#WPd;7JvAu90#4sA91@5L0oP|u4b;fe^#68RZ#u5u<k)ihYl
)J<Z=mm(nEUjnRVH9J{k(3W8u(A!{P6L=I6i*wn-ul14Siw1=@!>o2H*{0|QPsHD1N+x?rAI06%IcNadRhRX)1o-qZ1k<%WT0h|9
n*S4Ks5FOIjSay}gnKE|ToBW0a6hk@vwTRW!;Wn8N;fA+^_Yf&NH~}vS~3=e$@(m^`o5QQ!b*;ntIkEY;RjjqLo7h6v0-j=2uv;<
to33kS>or_dahgZms{I3hV4{$O64Wu>pgVgTUE`;t<6zbiau^_vcF&NlEy#CcB1ua^WzyiM)X2QN<;;wo@B=alu=bDhk~7&#EJY(
;ATQLoj(X~npmHy#LcE?eaL?L)m164uTY-HnE%?|pt)H64d}%v3`2H4XolC}wN6=X?>u`f>wXMBC@GHD3prbhT|*7Nd)x6!%_y8{
O?1EL;Q@Rx^I}VpMuPN&{U$S-S9(AR$kNqPJY7BXTQp3WoqDI)fhOwu0-|6gkh6wc5&+hb>qMYD;fh0NB!x-*V=Lw}PeT&+=J22a
TMTH8P!ehL;7<_w02JDt36^KZ;5yv@;Hu}*uGpNsl}k0or_!OA%i0Lbx71aG@2U0tUgt}K)-706r5E#5Bscp)z|TbSdqp?qP-qmv
<A`q;3_h-C(+}IHRbaj@jCs~>J#|L23zc7`R~M|{A3Gy~`&$!`FUApft#G><{OSRdMI+P+>%qC<vI4&ChH|8FRNdvlo3<|fg3h~d
ypXF*QV38`Lx5{YT77#jw0IpR##X+_pgj&kI_UoehSo(0!Y<GqwaV^EAw4biYWDx#qsBK1B83t$T6CZ0xa^d(=DQOw+Tl+h5_3zU
VDw3%Y?2RtU}EFY^vTnjfx7x4s>qxEY+ppHZb5?c01XKkQmn__;jVT5it=!^wqYxh{D_hG@~xj3{7|K{R&(@)pv;+D&umG~W(0(i
baUicD~d!SIY_$?>tGGSXKu>~N#29}PR&Nh*WpGMJy{$Oe2z#WNh-NWZl%)!Wgrt5P7F_~@2<ZL`3~i<UM55#>;2m$ZCwg&>TUH|
iaO0j1s-niAs-|?kmPf5WdK31MsZk1Mkj;TSV5=DnYO<7FM`=#I|LCTQc8P%<dmRE4^yWg{jblFD4AWo+B)1_#S58>L8%vsVFe6j
l(4c(fo2>`(%D-7P&~wfz`&6rZs9Ze>+0M|wQ-9GxoGc|DmUv|&a*QpbR)c9`k@JJAaGR*Jr=n1eJ94GGKHp79-a+X9EJKa^Ihbp
xaxCR<6kSIsN4L6&X!%nr6nN88j8z>&GrAuJae~oZKv<tatP|B$AkhN>_fRzsP75KgOgHJz`IcqKuG};aCL#iEJrolaw(P-v4;7D
<^Lp(eJQ^KV<t^@Z|=e)ZMHlB5Ay3ds=cA|qG1+cM~343M;rN&=n#jl3oMFo0Tu$gGIm?q<O@xWYrjiz4rn_DVh52InyUdo@FsnI
&Z&>t2RC8qfX|tg)7=Ps$si#WMlm@E$$vBLTXn||rueW)RAL{x)ZHVG5@2p^ort2f!Ck6**LNsdVT}|!&K;!S()c{*3*g9;UR5@c
=Q^u?2OS6i><URx$pE*sJ@ze@0>0)rL#;%?aa_+K!>P+|v`oK|+mtcXrbWGUC~J&!D!hwN#;{d&Suj-t&JrSG^txUoy~@Cqa86jC
3zu7Sanf-~@{%%k<bVG$C!kCv5Q~cDSZj2kmr=^TB%X{Tv{r*7_NN<XA07AeVg7pn_i$!M8rO*`6peC2HLqhjm+1%vR&yr$3BE8>
-U3s$>PJwf&;1Ek)H-245j6f5j_P5vuW>ST^X}!Y;s*)H&$Dv~mbLvVb)RV|cjgg=U6`q}AYN)i`6`44^C`h)AalpW{7TFz-ZW&v
bsRpTlqDdzqF0LMMgW!$$e~qQn>JHiyhDYT(Z{|7xBr~y8-LB_wz~gO6+8fjO!^zOssE|--OCyhk1FQ`OV?4hstEsyzD3hh5w-fM
{~H2FRW)IYUlTbdOwrfMp9^W{2}J|y&l63{5GuV<O5U)60aph!*IBU(&*QbI-QoI<JBa35K0MbXyB=mp4by51c;(U-gJS0m<GKA7
3ln%@8D*pCDx;aa_|9F|DlvMch)xU9WylVY6+qgZ{n&v*t2d~7vc?)8|NAnA9b3(;hsOYi_2gh`Q|1&X<Bw^O2q7kJfiBLYA(9!Q
19HLMsI-m9FI)bytO0^qo4SIn|BffvSvcFu`k<<O{aWgy$xX`+ilV$ddHktXq?L5nDda~oTK3yMyR=j&Iq^iuC>f+km`6=S?xwXd
_G)yzT~`~0G(q}x@$P3w4@9r~ilAKuXRgd5oFB%7girdI_%}h?FUzhwb8I&Rt2W+CLCp}y<kCniUO}l|Qwm2?Q<g<jS^e2A&&v{V
OQIzP^Tia!0g&Mf)p#4GZMQqvJ^FE=UEhz)2d^rV`jTh#YUy^J9_z@y-9d-4d)re;3si<?^449jGAUe#I4xF?7iCA>A_`+vVur^<
X+gO@$D%e<(%Co-JwQBC-T8b~zmel}*?gJ^Rw?#*RE^`g=5wIEUiEF=z}{%ZFTRbVK`Z+_#-nsv&d7iq4-e*CA9sab+$oe_)Dgj=
0Jrot*b^sRV8e`@747~0nE9E%vD|mweOg6;>l-*c6%XZ{D7xPUnvHLbj2yOEzQ<pjZ|}|auSDl~0?|o;B6NM~z#qqgWW>{Pv3|fF
62;F+o6HBh>vp~R_Ydvg?+p`>6*W;nC@$(Ctb?TOs|WpMQ9y$S2>nijPwObfvM!rWq0xQV6W;oIGb%v4A9k%QnYprt^M=aVx`JXX
n+@O=5|=^)RQ<zQ+ZYBx;O5ijkopv6$H&AY6o562mPb53#n}TsKbB^2e_3rYJUUN9Z@A8+4GC)9ho=Q&OuT-z+Jn#3(<w6ovrjXd
I}l9tjkC=pW$U@YZL4H2y)=Z?S(+2i(E}YJyXzTQZj<@xY>#nh?G~S6l3S9{&2L}DcK-?8Ub0sa67n^iwBJNm4G6@XS%S{-O;y!I
YS$mpo~@`bpu#p9QGoPyvb0ZeMmND_<(=+43_8=EEZKnO8ttmruepAoZK~*pb}b`I<m_`p`v3XA?E<7&fF$zOA(Enqy1I)|4K5n_
$CcPA1TlA&=HTo+4|}!bm6o7;TxZcDDsL^5$S0}s(*8NO6PIm2f)rnqAdC<NftUP(dj!D>9GX7*XH((8p#-0{my5kE77O5RBD+@Q
0(Ru<zzvp=q<N)^swE(qcK(M%&mkvU9$20XTm9;59;svMtmp@whe3KuEP^tY2gF$~i@Keo(*8Y3&zr|DtxW9aHB1qd0ny>&2#KLA
{R8@8lCar{);&ft_mTaT>z5a2g{KI)jAw0e87z-5WJMRm<lMgUJ6(z(Bd)aSg;`h*l-SYz)?{ua)Xl{Zv;zm%@fGblin$h9C&z6q
EWTpK#(uLr&Nh_^{8Z6_$Hc%OX_=8|QRI*rum*aAcnc88pStClsYf0Wyv!^PLRO{kZ7EltNzU??FNI1^IHum7tww?wp}k4>1V3RS
7!0|bOhNvkFeUE~g6xWBwU3V}1uG#9Gsx8!vE&A8KI{ku&@Upk693bhtcu>5JSx5G-k*LHMBpNVPYW-;R#AsBjVg?TV#bY)fHvt=
U0FLT=Eb2eAB>Y&kg3u2!U}+>fpLx(Vw#l1qF}I_T-eVDZqykCyJP9@F4Lez%kSRx?{6jNA$EC@PYNfXK?{uR59P!<cwuxmT<P$)
f3PW?M%N}ccowo#*2*kP9_qt5CJW4wAVY4doy=9)>-qvKgIB+Skf!!_QdfO|8i(nkiK48`X=VHkEEnt;n{uRSpcYDr_=?l*W-X?G
6nUHvR;o(w;+W%L5Cx)}>^jIwmtKf^_@<`%W&pHfzn|kZ1`ajVqZmj2QK+cWdQi|gzl)3}{sfKK=B=Dp3=>zsqw_Pw=D#%$yv^Mh
iE}Ly7pG@TDELA&>J5SlIxa-S0rk^9@oTG!-P*d7a;)eZbo>w?g@zf(X)A*wQ{kPgv@zX|t)Dz!o*ih<`5$u#m;k3irg9J5uh2gt
5{8GKFtuUtS+nM5X4zb+lR$65e<eU0g7(Z@*FRL$|1-fBJ&XO(m<V9UQCmeBW?l|_ik0=OEK7P6KqzGLnvRL@{%Kk(m!I+4GRD??
_a%^&M0L;oWL979a}phc6%<DoB2yZw`z!x@k9!*CNE?^K;7q-T_Wi+zfABpq;+Knuh9j8(>B`oUtj|pXy-YFtPTmfMQ$oR7EH7!z
C0GN>(nK<ThVIntBC~a3vLx;nA&bgo#@4S?o(<`@c_KYPUbyOFi;YQJCH<PtQtpX#m&l@v9S;I~GdDrO|GgH%V$QVM-xvPZyI)u-
&j@@&g_t<uPp>K~!3i^LgokXz_nAKdCVx`T<#-Z2QM6ZZluazkJSDc1bbVN*k#;CsG16<gdL@P~LUMUlKcHU|dD+q7V9VoVax@Uf
3abi_k(JrZ2Ket{`DSdsPicsIlR9%2l9Gs3iW=-4-&<n|&6Bhs^qT}^B&3p%;O^amVlP@Z-litiQ-jzPR@&c=2v`d!>Zr$2@E9^P
&L$KGoaoH#eU(6*&M{7)tAzdKoki6<0z>fqKb8cNlo|!&OK>TSzuy+1qVapTj7kPW7X6Px)RT&Y%st?`C)FxecDbK8kGHOT<e(&W
-w#8xb))*=Ur|`D1=8?j8Y;*3%qwLZX%P|$@lN(i3d1ySPDvXl0dxummM8V#1*;uSCGcDWSw*Y!zbcxy(}B~W8=2cKQ_pnt|G9(n
`wF&}$f_gPE3YB(7$p)ehN?=bM`^7*G#W3*!F+{YPY#zKNS@<IJC@N9FRupWs6A-RJD5l#H;QzzY6qu|UH``T0M9r=QX9Ab(Lbk>
dA;6n|6NjCA<$g69PkrnRO9TR3yhor`xaTr_%nsrdubDX&U}P5Azdy@9vA#jZ|YG7Ah0Uq?#UU15b?Er5Msrk11{jo8Z7n^6nx4G
Bt3@=?|?W?9OD}O3?W89EvLhh?n`~=Iis^aWZo$5`)Id!VnUYdHFAu<a5%_P5?cxVag#?s%H@FY%v4osehg@nO*t+=C>K#U#e1}6
yB0S6d#c4eT`_Ai!BY=}u(B#perPbV)wB7g8hRBG!o?;_udiC_>c8KC>9c?mLx1+;w*vt?{#+o!p=oirIS<z%ZA1#dq1FhJ1Ah_U
1$K`gK8vmr0M^ABHXW{&|Mhce)RohQT0A17cL_R^M-cM>z)>D+IYH$t#Y5hAFZgPE57lhNSNBE1UUPH8ukurvTsFE^ICPh9dtB$<
yP5@Z1l|I2UTl@Dm4soh54(-l2;haP*UQmBf8t^c$Ml%@cUT-N8&t$o1TT!8aWHLfa0I_gOYB#Qe*n70wn1e@G>-#96cXwYK`_ly
0Y&`ge<RU4&@2!8(1rKw_VbXQ?@WD7;*SjP@+jG@H$SnE=3=n@?_2ci8pSipJVn$Rwbb*jURk37lEG%V0NC1i&5HQEN~!-UQ?)WR
GZZ8M##n4Sry2jN6E>C>n3J<+Fd~Y=8K&eelZ1a=?ntkprKnhlU0ZYgN=!dpb;Rw=t-t=q`1~mWYxMB%T{HPXc~8;JW?JU^l+iMn
7w`Tl7KSZaLoB+`Q}`leoaOL~$7p~xB=pVCY9v8MvhvpcJA1F21Js9Iv0F;<Zmbi7mIh@gy1&M;z({-ej?R@zh7`{Gh(EI?lMjZY
j(q$QF*8tfx^>a`$7j#Jio=1Yr+ds09+Dx#q~DvQ9C+ayvKw;ajEum-l{Vh+y)N8dez+~m%gtF3U@!tF@>YkFR!_aL$uPsJXsz{t
SI#&}6%C)zP*y`wF&(@R>5KC=S3l`}+gez!1(>cojbXy-=Q*y*IYz1!$4VQ;K&qMe@zE)9O#Iyn+0L@o-iblG2vkfCt}u0IS|Z6z
SW<P;-DI8m1ThLo{%tc6kgJMY)YR#i6pMERwX(ZXlo@nuaGL@^S4@3YP%<z@s@-ZIQO2LZER+UORI!t~ZUBLr$G70MDiT2M*ssFR
9ggQNIH4GehG5|TnP5EmtdNiAk6iyqlW=3a%sbO7zBSMZ9lkCql;5EmiXgZi1&_J?`Uq7lny&Aj6DAR_j}moGlo+}17#^mP#R~-_
G8!1^u{_R%3EqF=MlIZM-F@jDj<69$YTMhJA~`8JIH0f^n#bCjd80efv2BfPOkuH`s<!0B9TjoFdsd!nqpJ+}MzN7RDj1V@$esgG
`Ff+r%e^=7(Z3_~Xfwj1IpD48djr(?(&N?{wrU&(%a5IrN<L{vqwqT9v~Z9}1F()Xlt~su#x&k*Zn^gUf<30ET!P#uxIz~dEwB=f
;^aS^`yW_&HL(KOnFd`Q0*%z|yS`EB$3)bATeBsos1-MA-O$x(CF{u9aMXc4lSpqYpU5@+vKtHY=37ycL|di-)$zbxqU~>z*Fr1H
O%x$Uc!@wafnhB_<dNm;jB7m_wz`KrElM&ClM0}cJ6Pp#qS)%!B$n_n2>JvsM_k-a_8&p$b&QOozJ?{^C9#pI2bk6Eg=hrDT4xLn
gF_oMXId{vZti26D%C4EL)LY81biYZ@{o%zkCq6fL5!H?eprWYo9{2%W(N;$h+gI|k7|Jq9Z^-=VxFhf053s~?LD1nwnte|eTT2*
rE50VQ>FL~En`aA^Fx%m%PTX?qvfr4_xCGL+sP}`-T%bkO?kyG=IcSGkxo_RD6AYwsg9K&6)%bSK&gngdiKY4X}el0Qlf1YwQ({N
Nz(%SQz+m%WlNOo5vD8ZZfTno$SfmT5$v!sA&s$opco`ESXPyP`{|Q>m0~5ry8>&5X#03{bS<zmevO`1Bvp(?^0>vXSRBd15ZdB=
ZPo5an;D#v{&y6q#ElM$lGGM^J!oN@;K3D(QK{kH{O;deVXoTTyIb_yIy~PFjYy?6UO8VtJ(}r?NfVc|W>Q5~|IT!#krMIH9t<gH
RYFwHhxIrdyUSZ2tchtrpG$2k&BW)y39N~QYo3D&kcz_7W2u{`Z?HF>K{Yd3+EnOFDC#=wRpVp2W7PA`s94~{Bcmv=z=pbc;h>v*
6_c`K9!DFj>Tt;y!#eq~{QHbgX1@h)Hq>_S^3^?d9&jsca(>*j;!3oXyS3MQXA=u>Ug2Y{+#dtJVk=P8mF*w0kfo@;FWa{<@o3o+
MCu?I6DMWK{NJBWa=Fscj{vXGEYGoWJ+9fiqjy^ijb>^9$7@k!-Kv%)_j*vvBFQHdPvqf2U4In_pi(C{%&E9s!h<07i_6Qbmq<Wa
q?k9dQ}m%;R@&kUJ!2u6AMFQYj;CEpV#jM_{7w@;(ffcA(i!;ohP(4*hS>)DW!)(f@{LhsG0&Zf3xgr@sq&#4KJ_>B!dq$7$zquX
#kU1{Lg<tU#&UxiaPAa>wmp_$BkuaAL)_>3!C>5|XK#8SGVEP2GB1!^dY@s#l^`g#3e&yU4#`BUdy5Z6tOC-UXK+{(<*{55T0?H-
q?<9bKKpMri{tW^2yQLVvj%{$;z>RdmXLUu2sO&mgBQg1+>%Fe9udhyNI%uyahQ&SC80T9o8y~SBbqiS%Fl>|W(a1JCkBP`AS;<+
(UrL_qSD0*L#~yk>4J+2E)p!V^Nd^A{D_tislOD-oTs=^*A{aNJ<u9`0-GGYjeh#~Vd-V^+}@AED`GSoJ9%t;6l9)gz(T-LVA>Y*
TlloU*`w9L?aBZ7G|6f2+h6R7@*U~4OIVjO@4a<}jkdV8Qk^ND<y*L!8RjLQn60SK8aQy}Q|L3nZg(4W4n&~}hN<S6g;}gq&<KPj
fD73x4_mU^o><4nWu=dfkKDWd>X1oDKaswJCNW386_xZ46_sIGvH8IrxghX~5o+!PncrrDo3MW>f966DSu<@NBQ`9`3H9fYDI`R9
7p6^#6JvIo^3U*c03Fd~=AI#8%jOpil<2?BHcq5yC?u#3%eZfH1LKUK_K)0C!?m+sHsr|kAF9|vd6%jAsg4TvbGV<TO}d+`yw}xp
94|32!@kykY4naS;vpX*kpATi#pA*-URF2X9;1i`I+p#PF!o%^GB%5qpk+8yO#7{ks=G#%0e^V~3ct$K*5aK{#BJRnfp>_}LemJT
Q=@I2!e7M&X}}&q^{EhmlARc=t_mhFJ_Spyp*&Fz+(6K~E%=0nkk007%xh%%X22V`hV|zF__as|h4t?;oJ?Vo2u9Y<h*NpP9M}Mh
5`+jB?lRbPOmztb#>Xwv!k*90H0j-?+7=;&3Piku0GUPU)y_k}=gzf`o!6C%fGQw6_|78+(me_)*KFS1{MG+XOl{+qfj*vY=qrN|
^QWsUmaV=&!LbaLNvg#ZxYOK)aP|g<7=%rM<VS5-4tQnCAe@kghe{Fn1EUP1bJ0!NtUnG&{llV0{&p)Dv?%NZxXscy3}TF)On{dK
+XbD@E=jgqMe)#J68J%y0#xG&kLg;QK>HNt{exP1=}g7Yi@7;l`exghLoKzQ43U_i$1-W^7Inv}QLP@$<)Sc|(Hr}VPpUc!9%cTW
qkPueXJ9*GGH%L}`nOB+N%Y*+xg9%E)V?BvRS6nhCZ9dEA0WmH`Ld>CGYLfJoFVz415(jtsf~rbzUB9AoYu<}fiwvCw`Rpz@|<N4
H#eaaT^~w;ILc^$Md0WGh7fpe5^OiOu{*@&mkB9C_hfDNu-c*PtXxej_7u0!pDF#QL4UYaZURxB%YYRUYfN>zCWIModKv;_XU;_!
ZEPtapYx-YT|=pl*zE@8sBTQ00$63hc#HpRn%)>$+wlZAAh!<`*U;1(%!{Bz;Ba3h*}K4Q@8Gn}2*&(aCV3@r=)*AWvF{dvZJi74
u~&8NFjUZs-S)1T(U3hk=GQ^YAJ7jc2&*D-LTcU~BOvhYErF7nV+b@Z2-?RYsn@=YRo2>O&A={d@if`EmUxa})w2|5WDZ`R-zjlN
%5n>pRn`2sJX<~@jRHi(f^smrr2*4L{1~(6#sUSGS+dG8SA<r&!oc{MPav0waFTOig6!Tcih4QQOh-`ymnJgo+jOP42*w7M`b^M>
JF9k1Cq>&hyIT<~3{f%xqB~&+XM@A}S4w*~ckrc2St^kHRp<m++K)qDiE(cyLjN_N?&2ctq9k?%0QQUi$z~n^vEh!@{QDEvk9a01
RK2q#cmZX2@fDuu>7S9&r!|><k-g$z{I>;}{gh45+hRth?8_M%dQdHbO6tL}BvPMkB`Mb*;v}mK%_>)WTtYJ3z2<!69|ZZI*s)F~
o2Cq?%iS*AHYX7|_+D^dw_3Uy0YXUSBmj>sCI7m9Qvum}qBW<f4KQGLuFu>~v|Q?yJn$LG$?($+LGKvS)rWZ%@D^FS93RxOJcHWB
^{x;UYe0OKCyJ2SkeVrAXtef31sA51>l-S4m$Jdz$AWNGu^g6^fxcIzhIA_yj1RhJs4>tcp1?Y6X3;A*Jaqf`;0`)?XKzDul(dh>
mdoZwm`3yn`Y1}oWa(y$<CN{K3r^G7(_0Jn9kOHdL=h@(q$G`g>U71<9wyMpX<k)lkd{7D{9?3FS_|t*^Z~|dx;|tc-!LpKua?g=
oNfh*KovL*0=FydGOfE-cRY?AlZkV2dQr{7L<9*IRa2n!gScsiRkHs1Z)<fw!Q340onQI(!<%OZ2>jqt?+uOWQI)H3gR8{T$1j{E
dvg6cp@{|kilh_l^GdV)5~<(dnAzH&8O`$0Aq?_L#t>hePZpbmvTkD~!xCPd1&eEEwI1MKC&28>0CRGut?@}jmc=KyWr3Mh*j&VJ
rCSeKvz|m{{tOpu?I?pHEKMCI|B6rf?wWJ}iOwfjMknNH6PqR<<^lC6BlXfT6>VVIYVyuz43F|ytBWGpJby&{5>*Ofb0CP}Xt%!E
0Y>PL*`D3;f<WX(+7y27Iz<h5Qg`O)Ify|mi)6U|jX;N51-&fPSd(Gc$|Wyx2Z5<h!%)suvjFvzX)dn(V`ha+g<`X{&cs>BKq+)_
U4QQ`Qei<;3}Oyp!62F-8_+}u#+%!;*q`uTscb>anB>c8j-YQ(2A=pgH+X4+mY3cX#NH9-G>x2*IF3p|$nM>MRt-<Gzi8$M1yqW~
$V@u+V0r<7(mnm4JeBwp>x9r3I)aihok*DgrjQc(V(+b_)BqZ4{`#Oqr$Aq|9PzS-YHL(FjiC%v2fipFZ>)}hDTPmefe*rUBg%qm
;I{TR<~b>%85hk9y&&6Mx!43z6_xo|@qFl)c~RE8ZL2w0JOI?v3Z_<xf;k+Peu;vxK1^HQ!Zs?FjjyHrvU<B)*)rAmC5`O>3XpBH
7m(0U$6tv&XWvM^(c83-w@0e%i=f2o?}sp9_iAhWtLU>M;w&ssA&H{Z&l5q?$)44XG!@YglnSK{4f3C?;koupW$37I@=)qWVfhBY
t6U>m%}p%V<bMhvg>D`%79-MtM;4HO=xa;_pr}WL2!ajypca?QYQB$|Fx+--Far`PY%39g#AAz7jzg6{<Ft%K(VQhT*fmHiu8$fa
pMynpcE2w~e)}So|1Ys3{JU3uvGUZTtFB@T+Giu+v~_ugZq;QcKAc!A)Dfmx4YcKz)CWr63nQewH{U#tUwRhJRJ*(peDQ3#`~h%W
8T9TJv{ov)LIp3t_E~CCO$r8MWmP@}z%dJ6?b3&Lu|Nxp85xCeA<=z-ESY*=_dMwKyh{pi^C8Fh9L>NmqWrSI0|m{!+)atjh4@I@
tzb=rMw}m!rz_gCQ}pMiCN*~??W}arcwcuin@h$fb6_~GI$TuJLs%65?q`o0qXP<EF_YgMFsf9WWgG13C9F*b1W;-706&DX0Xr5u
lR;_k_oqegG7K}-?|V*1B-6C9DPTE~RUQX*lpr$EGh13gm9}b}lV?C3HO%bmpkpkxC0G0u42&xTMh-~gd;24B!LI`0Cx`+N;9ikq
I<%qc0cNE-3UV^TzQ5=bA#r?IqXh2|7<R7ORv;OXr!h~W60KMgOOvDue9TQ!yat1F<DudhWjF^mLK2;d3yR30ft~oHY9%Nv^p;TW
y|8-cR}$(v!@17)2=gH{Uk%>56i`{LBE|(;^v12Un=%ev>5OaektIvjSH^)3<JO^mI6{XWYbx0}1<z`@^Ffo`{C}xoHIl5b6&rZf
9}au}MIg^_nXC%4(X<xP3qukr12_z=(Yg5;N&DxO^f&iQ<$_I@Id#Tv=@D?t&cp=-*7Lt=PelV`B93ELXbUfv@f#fb$Cuu#Yx2A(
MlNyun$^Mc7H{|K$hKP@WD&`<+cNOz+`rp`&Y#7K>OI8@)*;AEoXpfOffXV`k=t4sOq|-ahY%_*_xd5hkf6uQLK49+3E7>y-1DyC
0CG<9PfB`Iqs)h%>4;9|4R#g3@>CpEBOw9IB+J#VwqU<A6a5HXju%Ma4!s_JtEn~<2-Td2Tcfb(ak&Uo36uZo0-rY8Yjhs5`5CBj
pCT61b~~@^Q0XwW(ZIsYDk(l(s>kPLG7%i`|0Ur@eWAU3f{G_cWAlVRg4swaSSFcIF-Fh+bnxh^$4ir}<%+Nd4>(BS7->NceK^_+
@xVnqWu9CKkZJxx`ZYnr1jPTgg*ZYD>A8KdLpxNozC=D`V-)VNFBa~s>?qR=0a!TLtaDZIIZAOjD5Y8S#44GUpILs%Ur2fAUZ9T3
R(#p-(*-*><-2HiKDk>l4zDW|pWPSi8T1B8bMei(ej-QNJoR9%LGdxIxWaNaltJv7*m~(-IrkA*ZJ+Qhe7vMSR_$*lFp|U~ij56k
49^srRVMmH&ZL}iRyg!=m^oO~4Er?%FmoZ~0I#rDl8CimCZz%i_WR~+Ae67WW71z8v`#oQlD8Q=aO00ef`Ky0Y|S9@#qbSddhP!#
I~dF+Cgfq?!iN?!y?+<i9oTTcXt#*p$e!uN@(!WpM;b?L@Y(1iopn{TzDc!2cl0{I-(d%(uT=5t%!0<`(I^l0K<ZyW8;{<%6ggkZ
TVVZ4{A^v#e9F*1t!6F~T|Me>9Y>*jVN`xX{7LTNv-%8{qrr_TG#i_pImNO}>69s@&Rxv#mu7_!s5Dq_I73j8%%N<~?Dbk3so2@?
Dj)g^6#K9xt98?QEG!p4tca3<t(WuAlz@8IDNHZa-Gf}wxzPmRT`Bh{202?qU?G1PQkA?M``5JFf7sU=O!6+F0NQZ@I4?5WcNI^i
|9EtSoBWO#43w;+_Dv!PrqC2rc5aC4D4jRq8gFilMF4v3vYsnydelX}0h6F}R?fDl^Hj~sN$2O=)_hm;IS!=&&hltWK!bpP({EeJ
1yRio5?)T)fv2tkG@?y&BB+H`;EsIjDQ)StR<IQ0ub9Ql;d7edDr)4mYh9+qW88wboz3dX=AH4L+XD}saS=|leR>+-Lr0Y;5xu5?
s(pgNL^?zJOwsU`&mC#W(4K57z815J+(-APR(ZBoG(8{NUn)T*=Vk=Kju(wNj-%WIZ}d5^y`*|o1bc>2^b`Kkb0}TEMXlm8Sx*wg
TmE)lB!9}Y#Yt$ftK=s%8(dyGmq>=6gDJb~f4z*APwD9J9IysKNLj9igh}O;pak;xMyRrzFd8P?7%tDb@o%bqE?e$6sT@><NcF&s
EE6<vG;#APrTP(;`pa2$09OL<>pYiTR};vFSzY$doi(Jd)`W@em$)Gfy0z;m<;nvRF*OCbxy%Y?3}?hJIckMYqjFFJ7Ua`_m{>Xu
(fc%N0O8_|wA;O@-C6R@$r@?<V_)kg*>ae7FSqjg+?*!w=42>?o;X~-Vciv=G4s=8-w{BK0I4>~sCOeVTyh}4*69>=khb~fa8vs{
Ecc@u^mO#Qa-Tag*uC@9qBtw!9&0~y;^jvVb!;J$Q8?xaL4Xp6TAZNC20O))x~tG3&c!6o4k<gqOkcSm0+~wOHE+$i<_%I!&rXxP
PO^&4)DTBGw+Z~EiM%|4^FO_jxw2axy$4;&ngnWn1$9~pkRwC~C>Q5hSp~&m{3%>C%Sy`XxF%W!|L6ysP3Q_1d8u7S$NFl`)2;NG
?wHa(F5DPdtyS$8j$+*YJ^e}ktvRSik;&OJxg&o4#O!j^t1|aBJgmviLm6W@|M4NH0|w(%<-`W1Vhv|C-KO0Zb1uof$IR5c0vWlW
?HNnvgd4z-Y8_jnXpTV2RLj2bN;}PGnOgN1+4?9+M%JU!#pp)u{rybfIZQ!6V2<iQYtYN~TwyoCm`Z`#I|a+fsq?ihDA@f!6FhIw
Q`lFmW3+$#{^3WCaaKTbc}~_y%x4!_V3q?KC=vCPyLgI6EvqtP;DH%Gg$cH!6&ccSUqeVm9j(+wY36X~gPR=YmWHPo<Rag!{V}7f
t8|vhrm9vs20Ju9s~>7J(4nP@qzttYi*zjsZLl*wq|=YaJV_3(FBU1)#2v@gY(!l}T9YG|oX7{-$e5~6Ng{esR_vhFcDwHqv4@=@
<94<vs6=X!J#|8MKkS;79B|1!g_Y&txG5_Szq0S*U@p%k`;^on<$w&GbG71R%}ziCMuPy{Xu1o=S5t(NN`|JU1?D_GA;{}0!0`SI
m)+|kUiE_hPNERBO6qrgS|(^@ct=2|5msSXh8i56A32AjlB!ACPIsi#eWVG^96ad9gnCutEffmCFQxREjbtJQ&79cyg&>AZ1{<Aw
Yfg6o+Mu&Di)xmG3s_grKrb9q<~nJtqF1lVh2lSwfQ~!K0MI-IBc)x8IaCFpJ96SX{JpDr#_<o+0Bc**+m<-+;3@%ZxNk(1#E`!G
v+AXiM6f+IfYBaMupmST1rtGsRCLa5_av6@U<o1~!KI#iGo>tqCcbwULls3@$Ykhtm2)FUh5c#sr}VyhB-C;JS|K^eie#7Nz=AF{
bwqa04$qYSso@mBkx!<Q!|CQ$zs|v!R`7;nomWm7lxcIb`vJeNfIBVbH*5+RSCBX^nAD(;@%Clt(!ol6SI~j?3t;tD^{Ax@2((Q<
wW3T8W6}$#PrMf#T7Md;pM|hRFYY}+zf%~B3Bdm1T+;$MWFfyks3d-;%@U6ZXQc7SCHUO0i8sS9QE~fk?RYuXO!c4@S<&ht=eT_+
je14|8-u!qB~oPbUqVG(XP_FiQIP1Wpc<7s#sd_5V~(gbvlX1H#r$vlssCNZ{eur_v3eGfIw=?QHaoy|pF&|B6+V4>I^Dde1C*_?
CG$oTw0hX>6A>H+p(iA|fG)hFE6Sr=TNq;P(m2rHnl<drw?2K1njQeCtCdvmLN;2#g`GaJCZb;X_0q&W#i#33Zt1x7d=%pI0UtZC
1o{7gMQv33?)<3bit<eC0hDQxtc*V?%=EEH#axm%k@2$QEN%q5UeI2q(zYoq&`E*}o{nq;QDP1Q8}*se<tJu`7eVaD+SW~~9OofT
FL3hT@6CJZcw^ZA5pE*?bF6ignMN3coGGf?6@7)&EWFAIF88HMVR%nxnW;j%e;}+}ei>?^Vs(tyWw$Ta6g?wd?sEG(c4&XlN^OtY
7p{~$@1kMXtJ-?(u18l8#^Rl{6g;lCs3lRsY@_#qO3U}DPd{kJe>>CZV>*vG0)IN@u>m~wmrz5TE)%%VxMqsSLZyziZ#uEN{qN+h
lMUm*gX{CXF7DZw5p<;`(<d-2gsVvlD&Kiyj&(N1*QT;To7C$w*`j?w2dz04k4+8)|G|4z)wHqUXD;3D_x(^Nhq7rn|De@(hX%Y-
Z$wb#aT><LZ0yI<bK8ZAWeg=lTA|ovR3~uvtCV5>?t0#6t!P_#P<^Bm;e*vR?-5Wgukd^+BZaq!jJW~4i7wh_tgx@hR!w+<okpZB
syc^7>DbQ7b4}1Ktrk!A;Luo+xpxVDV!!)7_i{FJCUgP(-oN^cYW<*mqX(hFZ_+?<_mIY$$sgPUBGVP^x?hmo)MR1E0usZmb08@F
i1f0vPw`Vl0OhbaU%IP?NKV9uA3zPlCPOfp2nmIXpaUXs<JNSq+%VGi!%Ah-(4<ZI`2y?Uiu)Io9Tec>SkSPYm`CitF7>e4?V~5f
c%+`o5ntipbr}hj%({<L{Jn0ZTTE-#o}WqnN`xB(;uDy83sZ1T7`&VI7h;VwQb*H?Ba-f~hmr1mBIA;9>^M{?>L@p&_gh$j3ARR$
K!Ijw15U(w#!46<1*q;|%xzmUulqAXYll*LtDNOWq|Y9vG?HlYj?m6`IKMjC$%(RhnoA)E0ws_U&@rZQGEXO~&mCNW89ukR#nYv&
XF@A2o*ow=tRPEc#Q}Y@w-I}rau~b|a3(|+kj`2Uslwb33;lIFB3C&QzJ>3j_CsU;xpD#N6H~;#Y@4(fnzaH*Ild>3Yl=lTQrSW^
0_GdA*}BTq=Mr6?QQP%#0^?c1AD9L+(6So?syeapwbBg2gokn<Up+7g^fh&{N*u)S6vc}%Q^$iE?=jqGTVkSu3F)Hd){Z-TNPjm!
NlEA84uwT60lr5sQ(d(Q=p)8OYEI!|REKP<c;^a1sVrfQ8O~X$1`=vG-16!2-O-CUj~qUTPD%aQ(Kpn5?E%Mcy7;tIXbZZxwcLKa
#r`7QG5e2xPRjVhZ*B>WZ1y(1nxn0IWf9axa7-lcvx$hcv+bcFw=H-r0GNg8@xzYh@Iqq+Fvz*3vA5atF(6O+>58A`J5v^hko<q`
KvU!8e^;_HGq67MO=;bppahIP^WhA}NaU()EX*up9k(k0C7LUWpJkH==0++SME-Yb3f_5^-ug!-e`iJj(*eoM48!(K${s|@Coo8F
)Fh6TXe31W#uu)08f-B(s;C%zvHf|!dkZdlSVX>?b)Dz>QjUSyry9FwM_Tpl6BSS-f8e82G^O4Z$Awh}Z*LD6BW3QJ@x%R3AZxE$
D}RByB76l;5kx6yghLc-aDDMi{ea5)<wQ9F3qn}?#AH-0QYog&FCJUl1hubiy|}Auj$QMnJt(wIVQTF7BRE=De#`Pc1xGC|A<*WH
%co?$7W4$9RTl57KDb(78p#=$Y+A(rK<yoiwQkKWN}QB^(gK2k9^y{#6HRKcL2OPb=|l3QXcoBn5><3eArAt7SdTKJGOcen4P#kJ
UQ$o}VGhF1o!Xt$_jnoCSI}Cd7rgK(^$1EKm{fdmr)6qwVFC=Y_m9Tqj~LscqS)*6^w8aM_bQ9PZ|$n+ai~ZXgGGs5;Ym?*vK&y%
<+<rYwx(-UXf}N`7fbF2?%qF_lrazIzByYne!twN9=}57Q=qpLA|8#v8GrE;+h_rcaDjZp$~X9qj2WYU?j5%jr;szK?VH7;J&SAK
qzGnyM{ZJ*pA7L_^~e6C@%gr9D|+zHK#AEC#EleZbkUk+c-4;!%6FkWgFjIL#nOVTl4c}%3uR4KRz0lYky<P9T3SG?a0VB1HHOZy
)bGkpyciSkoYL!+7*-{npxueu52cB5@Sll1F~>3FDUk>I>TBPp!e1K_I0!l?Y~1`8A+p)|+(dm7E$nE-6q-sOr~ex5=5nMY9G^#)
Bs^~z7Oz(m88&H0sOOqMf-Lwj?Dw8=ULr{6qgnIUEbx+AE7wg1Weu?uS^TM_N&ekC=kBU(>4?(<Klv1F24s$NwXk0as?6IOXc{Vc
(|Sd?z3hchI46V^`;u6SZ4yqiUd|R;7>I=(b_oGzR0_I(F{A^x`Jf>=Y^Ulgh};2frys5QH9Y7lG<88d#tQxm@5mQIcgdlnslm?X
=G-48u;PeZnlEq=^=wav2P0p*nZXpXyqjGE@nl&FZuSqC0E8iTYcw)e5m>@u7^oc3HFCT-&3IVn4lGldYZpSxnT$dtwrh!>rjg_S
nNL9%%lt%3q==#^2pohsd)E;b-|fyhBK~$;5#a9VlKi^oA7!nuFgx@_d=?M}R@yR2;}~^LAOxjQ7p8_k^On+>09WG_2wk`0R&gIH
7=%4JtdKIXTk^D+koTMPDmO(RjwJu&z4D8zruh1p0Hu_M3O2_28_}NSjR%&+%q?&Q`X3|}#`3y>H3AqTlyPcU^{^59^Bd!Ax^6ws
BD}3mwavb%0g;*Ew8L|(3|Hk}psWThG}klX9Qa>+Pd(lF`bS?wfJrlYz36>CcsbR#b;z{VdV#!e@iPHKqW&lG|EmlX*zEe7Z0;)}
a%RUMA9HvWcTHb=nEMqkRkBe495d@#uxB9EjPhO9y@tR-xd~v8Aa<5jGB$yxLHINd{}=DS{xR_DBa7sHIvVWGSNuDnn0#Xk>WMG&
)!jrDCBiBoz7%7v#Psbn*32v5FO<g^w4V8yBAvz-NA-*glHufP?rxRRj-(m-0zlTtb|nq*hy&L>NMsLs6l};hg$r@Pu<ms;tqtmP
hfn`nGOSdY6ln)Qd(ehcrL;AHN@};oG@51M*owOxES~gK<gep)cKTHB=)+9{a3+DOsgd8&cIpex{f*Sbu>e9*4oqxS!`rO|XV?IO
MLH+rf9~wWY!(Xmu6x}P3-1t++BQ#%VwVJ~1Y<<auYZpvCe8h-q3wHAtkLZfRHG$_EH_Wuc1`~e$sK_c4@-5QUozb7UT|XDW~=;z
SZnKotkgl$5}BMrq*(xl_bWK$yB-b47|%B@_@8f=ZQGm2a?u^XdJSiT$X+vD*)x5X*>=k3l0*7U(C6lT*5f;I_{5DoF%vuJ*s&?U
5r@`)#PSV;S6kuRaF~B?%WR;%?9Z?XntsAO;+ZdCjpwEW6+t&wY9N|j1<$VYCP&B=TQi+%?a`&Zn#;wlaEOyj0OA@JXwU?@EthLF
8ZLFn!?9%p4;z|^rQAd4m6K&mdfzXdgy4H@9;}y{-1}~gjjh4nkMk>UbwqkcXjz{;ZxwfBT(c#6oPl~z7tgDN2HS-nKEk~?$P023
KCDO3F84y*VKf1)#WW%VhtI%mNwR<0KU{7GJ6nb`vSooer-n;Yqrfc&*jm(-9pXaBuOgJ-GF4n%#<@$TaurM&it;{&=3UyuiSAaQ
p5zm=%!$RwXb!S!E8|e?c?Ar%&D*Ge`^Ho;zdo)o@1IVsfPeE8c52LqcA2-Or=jbeO2WgYHc%EaA74SsgB`9eA?rSNFKABkUFg>b
(Rl<%5y6#C<P~U2e{qFzY76(pR=|eyp{v-lJMG~CbD!$JFPacMn$ofSkHhqI<pi2x08q(gXwds!np@9TzF<%M_n7S;d=DekK#oGN
&8R4~dYyjyT(*&Ud}l}yijz#S7|({2l}ueFbjR4xaxHeO3rI%`pI~PYv!%*v1C3_7*nvTguqWwP#FxS5C6a9*JW3%2M+1*jmhGHi
G-X^Z`D&=fCSFA<TGD|Qv}w5)7awmP7_)D0Y!%*Za6$VAJLH58`u?L#A49*#4-0c-EJ9H6f7<ExAMBa7%b1s0L6?uWWLx0R@#@f}
Ri9}e@w55KQubv1s;}J8wUr!281B2_#)#7E!KnO&CI$1;j~uW+5Ob?O{KVY_#*&eB&2j=>;fE+`xBxB`YpQ**oG+?J9eYg^xitR%
+}C2zlL$<zMf!yRSUmq>Y_tBMK~usXxIl%O-i?y@M&qmvy&cau0l4JurczIEY6joi_dn4DCB{4R4W+3E<!|wP$hNGqFETmhq0IhQ
`2jF>Imv*vWTEQ5{AQJ7({uu%mJRV%SW{zI6r4z9mf}!49wfb#I@(b!DGC=U%|l2+09Bf4CV)T6yHEcYHH2c2%UKsr?4Pl1%|bpS
;z+;X_(20_N?JYK@9T%QVJyhIIH7mz9VH=X_2Lj)T}x&<IKJ-b8qaXtyjU-yp$OL6-7^u0HZSzt4*1Z9L#JA(z|#6omqC8T+k+|D
rTz3dvHw#c%U%Tm&XN8h1;tXH*5k){Fe6j7?{$HN3&a|dVt1@1x7-K=qM+a^>_OU|WYLd7xO#lG6h%GSoa)55<zV>5c@E2E>X--d
vBC0Rnc$f}-LwI$psto3C$zKEM=qyP%!c1~o|z1r>zV_w#<g_;FUxb+?O>|;2;=}A9(6kW=4`_hH<P?8`%2`~ifs6Pq6A)+jp^X&
yJu**c^f>aUSZxwFmuG6Bdxp(z(i>A2KiQ5kH-3#9%5FQTMXF%wjIOq4?X<DbKOIO1s^ifK<kTyycwENr3X{O%$QF1uviwYW6)9>
b7^Wg_6@6Z5ts&4R}DfL%X<pa+C#e8x^ufZRcY919}mZ1r+9R+*2T4U^U2YHtkd=gz@Li>#+sENKrHPgCJDBF45~apQ@K~uPndT@
ox*I9PjhsS(NXix6uinMQ#BG~@hI|7WkA<t!GdmbDMeOR=fcLN)Lw4?FoQI&O0FQY?Xgxmn@jkoF=}~<Op(8N_AaAcO=Q+34GGA-
e@@l0SA^q--@EVo3s`TFlA1t<<LBvwCcgO42EYBd?T0zxY?m&NnmG1z8^+1j#PmNg5y`Zn9l5d~ftpLLi)l@ZW|9%VH*6HI?l0I=
YF`NTkXLzG2AMUSa9qr&p`GOLj@>@*9YrbkXsJ`38rB`1yx4%XwE>pl02@DGUHJ>yagP#J_(P;uAo+S395cbRgp@~a+uSN=8`;j^
zx(>{9P&>5gZT;FksA8Cm#vm~9^6#<V{oG`<-6#BDCJ+`J2DWn3}BP1=#T<y)G0Z0;62rHGZbP^d|<2WrcL{vd#*<&>rqqC039bX
Ci^2hsliSkPn1UGVInvDPW7Uw-3rdev{!*7R@+dxP!BQ%T{!{GVI+~6fy-|OMn`6D=<kbnCZaYgTh~aIjTZ>Ut$jx{%}8$<f$0aH
Op{@hb_$W6%L4GsCgcp;TmwHu>N%V3RSFjG!wspao~)8Kc^N&>pRvqj7@{p1TMeHffE9Wsf8Fzpp0k{C<x-J2lN`5*8?GTyUv?bq
i*(Gvdt%xKDX7RzO5k_q2bl|%%^yLQt%NR;?U|SRyJO9^9J59Gg=I<FP)~<#@psMAF7BpZ8TRvG3wTB~!`hX&KB~eou<e-C6PF}=
+DphGYe$0Td_%wEPeG+8FSaCpkYroo(TPZjzQELbyWO409^w`sSoR`>ClLNszI~h-7I)^^-RbhLyWd9!b_0>{r^uA<s=fi&iDH&`
WuTAlx+m&&2a@^!@dQ4REU-gRIEyUH3shH~GiqN(^g6&aC@9bW$-I*NUf&}lTx$G6ZwV@l=zUIPEp{)6?jbGGc<7{G?a@YK9Meiy
%?q|BG44~_jMI)XSIZ4<GbYFKKsu3bw4&JYV6_YSv1t=z$Yw+WjrBZ}t(z`g6N44-fJvq7HvdN6u#tmJ#Mj-|9GdAog);yHfkTOX
oRhQyjsBJ8hfBptW4SR;$^9%gQ7y19yKcr|St8rD3udrz-rlNWz=I=zs#P&gSz5`9#2(Jo?;hk??vF8)+D6UeiE^@lU>W#(9-O=t
@r|Zd3h>Ia%>?Z;F$X;)&BtygH&;Di4A+}XNY_E_4}8@jjRwI84#-uZkHkl7or{zQas;sq!rs*J4@6pnY+*oFN=4CXmLmkZQyuMv
#Q>H~&@Ga%kof|V^757u_{nPJTqpGBmG$X$z41=c`=g@{RPH$gcv%YbssiUDD34BtB1E;!Avq!4$TDAp7G+Jw@Dt1!^dh#d7(}h4
jl5fq6by6+LA73GNYnc2IcIQ2YZ8GV!A2X~Eb!RAVl|iZO{_Qvui@XM<KBLQ*kwzW6w57Vn5S)y)XHGJqce}WiotEO5+E5iYdOxA
Z;5?mWftL7X$ysv0XnLUZTfhiAp(dAI$-4xF1O;|mYn#2jmG*n7L-telDkP2f91B?oqRST3PPG%CnjtEtr!YuH^&<g2$pIR*SV8~
3^-+DHhF_w8xZ@yKJHKQMYQ86_pZK1mXx|Br0Vo6mN24sfwP1W&!<^MSs(vMtLA|I(d4>6wKBaqN4iYto&>d)>)h;0o^z1wz3uZ5
;-s0I32iBn|L-P9+}LnrC}KhL!`sNOQiUPaOM)n4;#XMS0)gvY1SQ!$w<1K6{eX0}3<}BvNwa>X*YYMX@0l4EA`uQvmUE=EK_paN
b*NYj6$;A~(qpen8?G<aSssRdSOr#?*(zxxH$pmgBDj@2X_2aP&m{Nw`i1O-2Z=w7AH$Tf37f+I02@5DjOp`Y>9P!binEeS^<niS
GEz-|IkKiSL${yJLWiKuVtz$|f_-j?vilRz`w}nGvM<ce^nNcR6BsaG$cx_+;aOrdG#xo`lxh|p{_mq(<pV}F<R$3q%yWtldBP$p
fJH`|x8tv7b3t~(mmb;VqnvQ*R+bt0{NO)<qyeo|uHjgygtbYhOkeaB2lF~cvWAgP|Lf9Xh~B?LPT#f<Z3g`JZxmwx{}D9Jj*^y>
?_`AnxBE@Df6x?XllX$TPrAl0OL>mK8Fe!71UPFKfAedw#zHfWD4rXzp_JU<B|I_gk<L$@PJ&96i>BJ(aWUus4No(EE3Kz?9FNZz
<)L69Se}u@=N*^4G!9N2UBeH&5wS9+<A?EQ9-0n$XMhTxNJFej{0i|pda;$(*RA0XMwaLe5-CxC%bGU?p>UNwgh=>rHb<QK8eoX_
{5}Hm!bg=L5Dr9S8H)UJY~*AjDx6uDc91L8?^5-<9<-m@^AI4CvA{Sd*gUkm`z_fd;ge6<JG1~fg-*-gq&C~XTm&jDo~I%R!t{9u
PV1R92IXXxC*ZITJWsiE+C-W1-pZ5LUwn}-quAGKo)&^u9(UK(vYk=LV|S50jLpc0wyFgr6@&@bOyuSU_jnT{afSpwL)D;!krzzK
wfZ{}G|-8JoAZ4K0wg<0E>HOv#tImBvC1PFIpT(~3tzZ4+w(HEm)!1hJ?$T;ZNc3yOnAB{+z-4wzIz{pb}tJE?5|fp{T?3!8j@Q<
voViEQo0GPU}}AdL5=Q#T5191N@`5x-+3z=o$7e6c!HE2!a?J3!QeDY$0SXPW}M3-@4yj$B3th4k=H<<!0EOIV;WIbx4tzS)oS#R
BH1=a7%P|{U;EJOxxiVueDl+8X5<ea=liB~gh*U%c+1$g`>Q0EB0i6Q;%V}?V`%K@ljG3t-Jsv09UB(h(WM(qpJB`8z{)k{myUNp
_bTcI*nKY@-czDip!<YT2^<V0u0c`H$7L&-UCR#D``+>S6^9bMfAgVrPxAW1P^&&b3k<rA7Mk3@mB4398byU0ZX!9i0#j_dG$!dN
NESW74Nhx&M1vSbi9b;s>l_x!#|>^v!X7${6S>y~YOSpI?wGyZ5j0;%UOE3u>A*0kSeDLYpCv6JC1c|@I|Fhg%UaM-;siTW?yKv-
PQ&Yu8PsIwgHUeOxUFLJb7Tcv8nWE-+$OS@@4P&dX2mkLw`GmFH6S%Omr7+?U+dTv{`vZov7QOJQvA7{mPbwSf_tDVLm)M0veyZI
ax%3w@LxR0%+ur}zPkGBRnQ+v5#W-iw3QA0-X-Vp{i))MTi*)MI;Xn<$@5rD!KCQ+b#c8Y{pDO5nh^Vhfw_4G*?U{bv>!W0*w7y@
wp^*e+_V{N#ZQ)wci^eiNf*)}wAyLEDEZI*NPY*;s=2}@GVg|&giW6EL03eEr*-q~aq^2sQBf&)lg-p5e_o~NW0Mb03=n;^vQPyf
&a^BVJDGBWtgb4Mv10I?r<4QFw?TPuBafD<e_fKHP*Duc=4Iy7%^;KGVCs9#p3B+d`z&u`Z9{Z?N1Re{A1C=uh*R^Ud{DkrFP>W|
W;8#r6cHWJ^+F+V6@>7QCVu&7b~S4kqL0z^8e)rWKNk-^!)H!0__lFOB39Bn;t?)79tJg0z9}>nU|`3c9LuhZd%n9w1C=LQ1bapS
Ymqwi>vWx4sGVz4x!jd?xun%p6---VE5&={kJZ!?uvwN-=EKbK`UKM89@_q>w}6w85R3BjZL@ZT`|Uf0rwsYoskex4Ke@>!nCzd1
{t-TrAc<2UG^ZC7z9vRUypG@F2-nQwlAR0y8;@V~IYl<xHdb~~pR;Din&<k61y*TTCaM4n?i=S%zbCr&kS_^J=Z7Fcb?4;OrxY5g
FRQ>e-9N`Cu%>B=uSY`eS0>cPb(Y}I50!0Gh5L?(Q4TmFxH>HRd3Gzup`4ju=cZc*ziN0e$pR;xDFk*79ZG`jZ1=9(LBTr*2NQlK
0T48e5R-LUFCTs(Vr8LvRd9hZXWRev;_$uHtP4C~GvFn148*2x-{iCiibEvIn374L_Hmr$p4jbn8)&(zkfI*8l870t23RPaF^$Ri
WF4RE1;8)yX9xwyX~l86w1MgUK~O_$OYcRiA+42qqjr-%;Q61qGkx!!{M<%s*D{=z;V#IQqdX_dJ4qQ9o>Q=f$fHpp0eJna&cz>v
&lc?2R_mq1YAs7Frc31so~s8qC?zfWJ7iw7WnCe%ShihYaV85pDCuWtPwJR>HXcZ@j7N97V9jHGgGw(rZ<!803iKe4W@CPPhGQVZ
3TdMAoV<W^eQTHrp$d7Tf26iyG>>B4p{3;8>VkN-#E9}NDRzRgd$f^n`nbFuNj0g5aWTd2R=ISO0Za?de8%AWXIN)@{Wh3~_SBly
u^pR;pq>%8VOsTDIz+P8!Zg#3{!*iv3@@3fenA~-06QBcyN`m+Nd&^qJ(N}O+CztW#|etQ19crGut$G{_G6J2FLx4pv=6ofg=i5&
6Q4QGt88~139=Nf!aEoYB7O6$_)yLs1!rYz+`_K^oS2d+oR2HRJyf3h9S2<}?!M)vP9CyV1b56zMplHx^sFNHqnE0D$Q8+lv#B&!
Y0J|1<}>4>fiL+0e>ereXr(xS|1Yz~oSxO{*kcoKGMW#Ms<^V=Q@BFD9*=s%Yx*aZDTEJG(9KVQ%_nU+LmgE5y6t_%Pxu7e*<B<X
%~a@M|Adpu@@T?0yB0vyx|H+tJp4j8&iG5b9Y@1r<OY9MyFl~1O4kdv^hG@QeC(F0Q<#3Yq}gW|2L&c`+(k6fz5Q1{A69~xoB6Z(
%2apEEx?IOOn7<LgnvF_eDI?ZV3MDzk2hb_&!~qOV*!Wl#_vv|WNi_$gC(6d2e2{D+cDWNN6W7aE6R-Xmo#Y~aY|WL^B?u`)xwo#
YrCD|7T$d$=!|UmAxb;;hQ`ESZ~<?r#+U>10{;+{4<GM;f7p&k))9O;*)3I(H=;L(eeCP6Hd)n_ASiRjR(P=yHs6^o^6r(IB!?EZ
*2CTbBNGFj=&NzrN5BAHq=oG3#SR|aOB0uo2lJt@#AyGP>oM*<g&$x?#6%XZnetKw29<JOCC*(Pyn!9<EY{wdZqE3UPP1{Y($IGN
VJp_*Oqdy_!I=iH$?Vn-2|=5*pY4$5k0f3XN?!;NfCE2|bH%BJ#LQWODn>A-@LawH<%FdIg|gQ-6MEr>24UdgBLl)7(h2aAJ57A`
bP(VZ-$I0;f&-Ieo5WUcHze<)5z$t*{I4%CS<&d^xF~2yNF^wFY1Xij04C9qA9{wWx~AUohorbb{zvob>C*^+2CQABWe`5P`To}{
`%mtekG{QdR$_CVTuWRCVOX9P_#Bcf8aJ9Ldn~+}W(P}<-<oyYykzy-+<W>XW|DS7I{CQNqbU;NF4tExO@21ot{o|D%-}6<9fib&
irUdBcZqe(bI^~Jos_>o$ZLx1vhLaciL8RABcZ@FH~-2Xjes_{-@B<zO0mVK&2t|&Mwnloj1F_ygQ<n}QR^q6epv>Z{24i3&KCuJ
lFC7Clcc;x#r}3J`eGGFGJ^C~`@*rzCU>lMdDxqRhFB?Bo3=|cel>%voK>*&IVuVXc&7Hs>7!>u<+HlG&M!TbcUB!mDntteWAXdu
V9&KbcnJpi%1j2-kG}@Lh#>q}a(I-5<EhSGfWG;g@XV4?tgLvRc?r)YD7LO1Jtaj|ZaW@w#3yJi=5!iVEgPH44CCI^zh4>nMMRjl
_(wR3r;iX~Xg7oKDy#XImI%`kOQ-616#n00@YTY&va}QM<hKb3fQwai=9u;XPs(Nh_9yCdH<9Yn+~#5?sFbz|@kAnZaKB|4H$LX(
9RR$b_9%g|5%H^`lCi{$Xb)`$48L^1ZNt|-$`Dr$P2qbB*q3&ZItMXc9O!&BA??ARxb(cmEI0z)Ln3~Emv}>pKZ8>9Ll!!Bub=Eq
Iv=Fuzy5FxGvKWQm`#%lK;UUgk<sp_o^yR;ZVLkLyhh<p$)r8E_cm2O72)p>maG6x#k}@tNiKT7j-k3gK$ev1fE%Kpw|h0u523kG
q-AKT;Zw-D6nE4Q{$#Gd2HKhtN5@HxZu~=xHRphOEbaxD@I*S#pQhti7jN{9>#r`M;fXQAZb1Uby(?1Lb+o~cbS0FvMaoux(I+R<
M>}zj@7&dsVPYS;B#egX2F^X9ivOO-qU(_p8eAq*zj18!V)p#;+_{E|t3nIrkVrWyVq;BlpC)UN@m9AyVjeb3in6r1mnsTH)N!FP
vi14rmQjVN*dy|#rR6ipaVF8Yik!!5sQeO>fnXL@B>;i5e%gh+JUX9OYuYccQj-hKY$_ac5gzrr_oz7WB@T8I%14b_ilv(YL}aUa
(yFqZF_@1GGhx2s%PQb|8D?7&X~-nv3pdIAzBkU)lp8LZy;RrN(Z?qhC~T+HB4|{|gi#gRsO;Z*8>E#&&&3ksa<{RPi37<MAs5RH
^pbMrdEJR#^-^oqlU7i7(;_(H)4;IIxnmeNYDZ~W-gW!zc=>5~7HMG<=Rr=R`~1N>MrdnTpE2&o#qXa0z=Z;|VohICeowYCSOSSZ
q#OywLP!3wgk$D%slN&85(pGRoGu+zFNkeq?GBBp8{>}(?0)x6lrYH>aT3q83Vz9~FCq)Y?YcA)z@=6`Gf8{ugz?-02P2-~I8Ttb
+zX+X&EeZfwY~OU47EGwW(_C2Xf@{wwh(}m*y-B!AqKFXW?7Moi=mab*|RRg2g#8Dx0?P^MdZP_ci_ijzlez2a*137`&QJ5h4GO2
bXlXj-ZwENS?5u6sWa*=Sx`7g13B4Jthry9(dFiHmUd=V*_b2Fn8sg@<eR);Ua*SBsj&N?YxR7czu+cavH_UZ5TS9Vm-w^7ia@#y
*IaP(BAWJ*AhB8kuXAIg-|`%WI6tS*WR@#W4we)6l_UCNX&k6R1ELZb2SpwZZ8?r_ER#a&ryftKg0O#MoQQGiP_kGZ=nysz1&7f=
V_f4oj2{0Hb+L^<0fKui&E*+2k7<V~`O#gGapXbUFn<ZDi&sSDYzE*><J^HFRgB4BC_~%;<98i$wZX`(mNXIMq6}63JH~ob$OJ+Z
+4kzf$8eG&Y2bYe%Q>Q4Fd6T-U2ri1iwyoc%B_}Odt{p~8MQ_1H38wvKf(4E=chtSbk{uiGKDWNYSm}5RoRyW@HPGj`<2IqZDT5B
7MOhRG`;>n-&caR*3-7FtQDzhw^R;PQNXCW%__kJ20Fk;ETGc(1LILVryk%n`y!KtQL86*RtjN7!bW3}aSgDB%zqv;;b3IY>p1J!
7Q_l3{Mv#FJND`Fpm#Ou|0NfHEEO3P=7!w_XAsNe(zD`2s?VYoxR2GG#rF?F&!(N>;g|n)o|Rsggf&anNIXcjL!Q~KANgH*7C3vE
5|NK3yVEeF3yWI%`d;%(L-J;Ta#RJlljlM%C0vO3Rgqs-Y$+bY_kOI0nHV4Y!0_Wkg2Fm)(auYfh|-rb89zYYBTkCl=Lj3{_1t;+
wlKQv{CT#F(B<=bC>pcU`~SEFuUntJxEMF#vH+5x)`yF!IlUl6rTuqHFxJdsB1<^6Z-nF~)ZHq66~`SEkfqs$$T>GLss5w`;96#E
waC!IhMctx!pM#s9S5G3jCk}o0A5A{ef!QiV$6JZuDl2#r2_+1doPo=vo660U+Uf+_4GJFB6-m->robg&BkwP4zz0HJR}S5r2p~5
;hK8S0bT*F8}=n^>b%c6u&;ai<6G3=km0vBgQoprR6|R$G0OMsBJzD2sWW-axGt;-Q~n%f2VDli5?ZRx7}r(A;l3z$GB1BdbLv1g
jAJv07tbmt`*4Q}5~q~BSb<;s9RF?I9$8|dQ62A|@9&?Kk-BKrHGj|>`YUAfr}}I$ZPn|BPd>e5BfF9W%ye=mDHaSB=)G6q>=8wy
ts)jAk7ocHZ5IeXRyh|bN>$L)B}RbZr6y_Q<_U(uiI5|2qsoS^NlQR{bnTH$tUOwW0s2>SvtIzmUnGu~3&#s)5^$D{eDUAf%T%80
l_FcI6^p^M<Vq)qBta1j`wC0UtvC^xC>%dy&V6I&ALV8(mbnNd)|4!MsrNH^B=lw2C|qIf%rOg)Y^E^MB?6r~&|o7}`Sr9ITtyWB
K41xTXQP%CyNzQ<D12<6^s7yrA)UNMd7yOH6Qv_WvMx0GnZ2ORF`<t3daEF#TnacaW~vb)vpe8&&FLu#wHnqgmL9gwtoo_$0D1Qc
Eyz%$)OK|?V&TsD*AniEML{+E9lOrv2_(uD@<^){dATxLa%8-kKt#&W69Y(_RFn5{hu%>0!yXpYjDHqea@J%4L$>EHm45DfiUj%b
U*YO%Q#NRDVcbL&N$ftH4y>heR5$4SWyFU1J_X{nhl$)We_4PwkWM-7DCwA~{ZwW5`LF~+S5M~!U4fQMgPRA<{N{Z=+A=-dPnG77
fmCcGEa&=lXClv*M8H`+?h|Hcfd;LID8;6-B@ijgRYE;)pq%G$h6hW9p)kNEaEka4-IQOiiaV9(a5kz;3yIF-x}rOxeKe@2b&K+;
Btd%W8w|E1`aLj6vrG<rag4W(%j!fBDM7KD!rlKjbkHf<DA)L&XDl1xF7GAP#XNdm_I*Wi%%l;&hCs`t{O?s)S2{#m^DSZk{Fl=p
Jv@kAU0ywUfZQr^1q7*?C1I1n0BB^If2q}WL{Iy;(Bf9~G;Q39$X-Ej0-sr8g8fm(^(Oco@JWxG%qD3BTr#<M^`+^G9?ke4RY*{-
hM0#Q@?6!Q+6E<waffuf{ZpJnYJCZJ<(v)c5&qf4ra(7Yfb7O$J3KFU+zm~ZTCKNP&1^TMCAb)j_}v1Pg;H(xSw7$1MYO|<Si)MI
5)DU$qoZq6EXy&LhM&}nvc`zsdMhpB)C_P7T;PtDKI!v_op}=Vmps#AETc|@W+xz->+bFT&8bZtz0+IKW!5HUqzIr#`gU<p8a>VA
H@Q(5j`_bQY0qEpIgI||o67r`%r7eOU5mDBek6Vnig5l?Rox+P>q$KI*IhV=^2<v{8OKjN=+Z={Ol3u^;ekX%;r>Rgh7DGgh&bkY
!aaLhg)SOzMM5?G!#?P9=D^r5yE4mPGdVSp0CnKYzl^RwNVd|8E%9eRt7-lL!zLR@nEI=Uq&bp+k6-{ZOTN=z-v5$5sO#|#2k+^V
HWyI{!!I6^Zu_ADm9?pZoE3mbhCZF*;&Qye@IeL;_R8th(W`Ip2_Mz#8nh{I&NC6UDNaM3ZEw3Y@o&I|V5v=(A@2RMMJzQ0_?CW_
2%Xu@Hv~_X2`YJJlzB_32*;{=Zz5hsVw$Dn+++AM_uZs<j4Tc#E5f6d22b8j9i?z}aBM1HN2ESn<mO3!k<>>p*cFGx{XL4a$sTw!
0wPc`qx3Uk9~Gy8WRkboyztA!Hh)?2h^YcbUnuco%(0HopX!?(n|%bus$U4uSgV>kynU=;+^A!7frBwEeHlU>IVKN62$H9Y@_Uqv
n|J%_8Ppm-%aY^P^x~|uRkr!Hi2v`LTnHxR5aM`W1?qx2=BUHrc0&uzM>kX&S*QO0ebf0o4%%h}6n;lFNo<kBtYUJRao?S`>#VJr
{+#ACCr&OuI2GD(^Lzh0`M?i_<(coDHC@x%d8>6Q6p&yawHa^mJ?{UJ^fhyDNK~9sXfNdxQY|itNCsvzr8qFNc6`yy@23#aF2_d%
HWnQ!=P5=7dHKOGih=q@40raTCc!$k?zlTN((7x(`h@G)voXuu@P;>4LeD_-vU3Xv1+cLLA_Jt7_xA0?qC%8vU_J{EF_q}F{!l{+
Ee*^gw4Ea2dT{@sOEgu@Kx}$3x43_+d1_f9F&8rGeG*V~I74P0n_O{1n_IZC@_J2E6FGtoDyx6KFqcWq3u@Qz+sVrlJhu_B{DG{x
bp_Ok6mP(xzpaGGD)?>H{+IaL=hAvW_2rH+@Es3(l746#dd_P3^01L2_RCB_!T#k>BHJg&>ZBQpTP+3H^o#2GR&&R{yd{ZSLH*)@
p)B|_N<i%2^jV!U2ut%D)uv_sz6ECc#@t>U)YW6)DInq*G@|qbWFE`dIs+VQsgM?oze)scnRf(xiOL4FL}^hvyS_ScQbMJCPN+|r
KW<0Uq*WsCGV9R#F@JETFLG|aG=EkSzbTC8$Bm3bV>AZko%yR7;uJPiq0|li=+KoRYK{UpKI%C-Vvw5?-gxMABz6qNIoTS|b*pji
c7YRc&MV64M?}mkP`<Tz%QM$H@uAEi=YDSpW8`hSL50DAa791mb^f#c13tW57@F-X*ez+tZ$ALrH!0X;{elPh6Y}~-%Ad2PgKI{Q
D62HiwLCg~D*H=3Q<=^wmRl#Lo@u1R>1GjSInQf0Z{I#F8~$PjeX(^8afP!XkhU5F0^GA7$+B@~uJcp@Tp6sqAxIL8>4}5<yuoC6
iBy%2|E9%M2aTnZVJH>(@jYe_2`b#N)QE1FuKCSEoauQs@t!FT36&jCO1A^U=1~tRG=8N-wOU90PGavNJw3|)!?r)L`f@22_Z*WR
0Ged<KN+Oa-h4b(QZA}TXH2cVDf)y!2WE|an^JwwGU?X8tOS0%2!jI>vK-4Ktz%xh-|C8efRiw`V3)L(-v|#GM6r_h*mflLD<Tr_
sPD=N${zaM&yI>#>D80BnZEYfE-?lxtp)Gx4>a-rBB;ky-(ObtBB*^i4K_kBAPwMxX;@r)lR5!lg3oSCw6Ap!!^{lug=$-cD?#Tx
NEEJW;*=jIs5_e4+qWfJQl%;TtHIcI8=)ZUPdyZS`7Q21|Ct7c>dufUfrWM8ldiA%?PHrdS=<M&^r0|P&uSE@8KgJnT3D31mX)3V
`&_;>=9GppYQS1!Z&>T-YuXO7+rVL2e-&m&@C}O9Mkm|1yAeOwZ1zvCA7ReQ<wstSlj1?W{f5#B?AaKv8=9+XF;wzfyt%9Kre}nU
3+d9xM2GQwC~hVWs(wx%wutA4AVRsniL=Pj*sZ@fhNL@@=)E1nF4<_AFxh#nzRJF6%q0hHxWE8z+b*n~yBbi6pU9BkZz7ON&^o75
3Wi$l9a##^BvZ@1EL9%t#UF_Z32)(z$=NnxXUC)rI-7?=wot9FpE<qs(o4RU`QI6)Em>Ss%I~aWja)+4F@9zUD&}C2z8;0mP#TTG
hM&SU*C0t^mr^fahk#-)qkzFGTdAwrZSoA31WO)f)msd7t;0zA9wrzmUX|$<#pED0DwPdMP8O$z??Ue89n^x6I)JO2a*Y-J5-XN<
cbAy=pqA`iK9ER{GG)D-3B1hR>*JR2vw<^4_AOe`BHZnPv<UP4Ael*Qq<IsQ6Tz$Sg_PG&-LzH>AP{WU*Rvm1idoL^y<TPcy2vIo
ERBGe?~X;(CD3#@bn{u?>uCEA4~aNY3q_uk5J@JBjiRyd63+z%a@^$zK@Q+*nt^bwp_WP;pt+Sf`Cwu*%WUQQ(~fGt7oX9OvjO}-
5nu2uptp8O8+GF(0UM`^#Qa@Ht(XGCZA(e)hb^;;YqlxG;2Rgn0SxngrT6A*z}(40IMR%`3LAw)Vxg4I<3pwUH6%~~8uA+f^)sk%
aVmKI9+3PwN`h}X?G2+PibiU^QmBM>^`lzBYvmc(UYH|I`Z-0X6AweRj-ySnWPO$Bo!WXqno)sV&p>2FrD+`AnfX!QvoeYJt#M9T
CID=>E~7a4=m-KUnlyenJ)pdhc;337a9xm&8j>N>W62ugrD5<qy+2=%B~Dtcy^q_wH2PsjVol`W1`<)v7b?iHd_(y#tDEhU?7x67
GpI<!^q1PRz%V}Hf>GP*YztK$fU8PAmsjo4LDg80HB@*EM7JS=UYkBJxiElCU@CriU7aC8q0{H+H=zy!i?Zy)a3Zp$xx!&GP?1+g
^!d?<Jmsy-Bt1DEX=k#J?7XR@$!)I1e=7(bf>rA$Kr#Fu2-y5uiOF&wE}{)-+nxONWpk38IJoU<!wRI+V7T@nHN>jmsF;_*(+5Oa
EYY8P-$-$^aY&CdCgwxI<IBSnpoJ--6mkuHvPpMT=P~9{>FKXQk$akyrlQ_mpE0G3-WoRFTP1OPus<<0VnUQ`)c!@nRDquAtx}N)
w;8#3;fN?Cj@?N7qAha1cG=A`Kdhwn;PzC1!iVH3z64=$Z8f2O3B}7eA)Du@CO|F4U!Vb>&A7qGg}k#M?@y#*tq2&i^uhYfR>*z`
IZKJ5NyH&22RsIQWa>^L5o{K5IVrM{Q|xG^@5^Z%V??x;9nof#i(_N92_=rLrb8Zr#7Gh;>^3LJP(Mg<UR$5$Wv%A0(U-SWpL*Vb
B0%XD#!X;1?AC74CHgr%LH$#cmT1Fxl7A*QzTej`wQTaoxHq&XqHKhWcLH{sQ?adnEC1G3z5iEFr$&xg(Yh0)%YAPMHyrYAq7j0q
lMD6FwBnHwXbB<}9|>NJF?hgvx;4497Dh9UHX>%8V@qpgI*~0`&I#nD0eFL_>amynONO03AJz${S2CPml{cByicOoJ@cLx3FfWMd
?*p7rlW?GkIA-}4>o`Vt?@UA(NKf}bmHT1PS;@q^jfHh{xJZ0|nhF7Jg`b#rl8rI!KSk<g4y1g9r6sdF>EhV%o=O0y#+-7V(_5)!
<)4W7>55n3p@TtKjk3ta0o#(0#(_tu;hjjye;lq&Pp6T{-&&4>=6G(i$=A>JG09Bg&JT@&G~TN*A&CJNSsv#<5WVZa*DQV_HVJ~Y
5F4X#-B0iNE727`Mnv{=cBzI2{1IO)+q6>6QO8I&JD_y-+D6-&Q80p>A`D9+*n-Q<f7PdS;~uBI1lRy+r!ao=Gjdp#F58Gof2*9O
7QP1lyqcE-Y^AXfMSts0*M2oB_5TIX50z~d;(>2|ridW8L!wdjuC(qy=e0|15s<V3E)6YO!G^*0TsinSa~x{JvJ1(jr1i}NWwW5Q
_UHS2ZrUNdHuUA^uHxWEu7@)VcB(lutc^^1xS^#$qq$PhnEQBI<JlFc@vA(C35WQas$u`e6;SkNBgJ8yLoRs|lg&?tR(WZJA_BGV
TK~>FH?Vc|bCbor-&C|#cl&6ttd%8D$$6nxe_if1joyJvp?N-OM7fnAcApiD<r;<nt+CqsIZx#&Taws4L^R~zX_6wQhpQ9dpf=lg
Nw&$ho;;bhy*O3OArz_+;*I0TfOx+V^$n9=F)uP0Ovdd}9DvanRRaY7`1EN_;K8bHk#XPpdLxX71>EJv=lh{V|2Id6^nx6XOZotp
KD$0QnLqo}T)-h}75%*}w)Nz_l_=Czr9%sgD**LBYPF;4QQjd}cWI+f5old1o5e>0{zqj+w0P#UcMRy-^QiR}rBH;NZe^KOopuR+
x!NkPC0psABL|D`#m-a;`$)%2QD0`MCIkGeq`>rSV0QVTq5?io9^!HvA3B|q3_C=_&%hxbbZ!#cdKdB%cjL<FKP%M9hVTXqUjn7Z
9h;XUtONE0{%k3<?WK>IOJH#gtk&oy-yfy4lm5vKvm@?=M%xH!=tSLU-jJ5?Ic(9v?QK`nmkYL(!63R_TTJu+WS;yM1S1$pt}0m(
<gQD)2nC+N!nBrLcteA3L0;9L9>-AIjABf56U!M&NWO9Lu2UdR>oOX0zoVWV&_3k@9qP4q_g3lWU7#puAF-QJk$Kdg&}LDS&E^=&
;s4E4v9c)lheHG^Ao^U7VlStcT6thEKt`HPpaLE6dUY}d=K+{ZhI^HLgYj*{u4y`FnF$wrdp<Lv;YbijjOUt48&PP#?{Q9VyG$Uj
{zN|)CM5$NcsW9~WED>T;`p%7(ie-YG`xjzuzS_}lKnxRh$~fgNO`GcNB{~pyW=XP5tozRLS&zwzU$n?l?Yd^*JK!B02?TyttVT)
T?JcN$QyN(o6+fnU>%P<%zEc6<>31{>V2+?o-fn%QI__E$)6K*Z&1v8hkObLlx`-4!*N&n^k^L8e)Nl*eJ~zt^>d%x*j->!8V|!M
XSL^IIUk*zRB2~8&m%-!O`_*ZE*{|G5qL^gb4_p!0-2W0F{vGvsF<q^UTo~nn$s&0UL|=EQ8c=^MNgKv=-)es{N$-<g-5OBGJgmY
f=;2pFn2leX*mWGq1|96b>c?x*lB_D?0RoZBS_Ay%6jv6Q&3oSxZKw+YcNNjBvYyNej2p&xI62U;hgNW+$H%m>3PH+p}qJ-A15#j
l*0<PZ!ARA$vf1;#b6w;eEwl=wXQV&y<{MWSNN;6D2HNPXC)DSAIH@@y-;L8P^?P8Ghx4~NtAK4A<B40Uf3fXN=vYn8D%#;Sss|_
wwp)vIA-c(gJ4~^8TK0tWTGu%@sW{El6fI2A8|+NhCLnA_S*hj$Lmc#Tajo&qgJFtl?;0_;nHjytT%{PtMn%PKJ}H5SkXQHM`OoC
2VV4n4#qW=a!kfg)T|^x7cbBz*9DlFcCer*^UV3&29UGN9B}qmlhkr8kt2Vn?3o?G*tZ*}XqwAhgL_a%+Q(HXX<FQeC^vk!wa-=Z
i@JbkA&<T!sTR^|7z2Nmxq^vMJ)(w7<)>fI!4rbCH?ss5)L*P;<39k9ZUdU5R}EQ%mJtEP{;-fIruc3pjcQZw*`%Lh-?Uy?S(hgN
DZTVcr!by=O#74JrY>q1dLrhKnjKU(BbGA=9H+=!R#3~amIb*DieCrhMY9UBLUss7fJ^^s4!#KMyrvE}nlebTo<8#)?uZ{X`Yd9P
)kg#SfutZYDdNnk7-et_cES2Anp?+sMAxqJ%7Zl4TAqL6E3Z7rwB{BgggC1J!<3F0>|p0MucqJsp_Z<bQVCZ|FlZP_+0y-6@c~FZ
F|?vu@V3m25O8Y_Hs0t1r{Znbs(*UrJm5DG!+1IU<*rCwYvpm<ik@RYcAIJ;K(+q$V2$EarVGNa@Fkd>Ad7?Ul8|eA&8J0IFXj2x
Cs-!6=ugM2yS1=n0sepdl<9@OHQ)=lClWmsMsa*rvQw!VkApB{7n`p?OREjb3!+26pb=?*XsuxaREt}bkD(@IlRnK$8BUkWxD~K~
*Xp8>($RUN?Ipg3T<HHBVzk1vJ#gsRl{U5$9dwiPwVizb!mSzEXkgiK&h}dK!RqCi*}?~K(cQ}6qF@n)gn94^zYz%(VXk(0KUU)y
xEcV~>#r+5ggoHC&ef8b!(6t^y2*?s2h336I`eXh5q{=(U+>#b`f(N4;R5^e+BP54W4+?#5J^oLj6?Y75hV9~wj)`Dw+;2gM+`Ck
?}s`RA^ZoXFw0HJkKgDcLGQ-e&iYhLJYxER%s7+vt;?T)zi1N-QiN}N+vodG^`=2#w@TuNlhF@kD0)jovE_xWP(<?Y)dxy}1A?~Q
g*<Flx4K3sd?cfh;q#r<UC|f^ctNS-0N?B_vux6{D054}&+2K8l3W~*;yQVS`bYg9jv|Rnxv^_WDZkV#9J9HJkHp}c9Sy|)mIjdE
g6yfF6?<Xd|I8qQj`X3Kt|9$7D|jzJn#I}eQ2KlstJD8r_(EG-+XNj5(kv_-<dKSN(_c$|!ByVWGD6;t`>Iv#MORf^kikFH(7;8n
hJ+hYDUZa8-?XA0G!D@`K|&RG#sX(`mR3b1N2x5HEB8b{QtFRfz*Fa;W#V5s1O54)MZ=0x8sf8)Vd>|B2<Lr2^03Ho{YKA3!nStu
b*ns9^M_z6j>lz*)O|dkuc_!;)99n+o$bGHf!-{=;Cn-0c;D0a7d`|2&dU;SLqTHVEnwPT*gN=6P2uLh6VHcIKVGj&n4&ZlyxL{w
ddD8(w!4%HRmm;kJ@st9uHpp=<u?_~bUfG|+#MjL_{#9O*X%jSw#Q2-0K>eXAwOff784M5{0iu>cW6$zxoh)$;p&|5Cci=zZuN{n
`jfEF({91Fy#eUFhB3y&&^qOdK%_Q?1lJXG7Qfu?(*DZk^-i_K!Ci3dqZ_r`3<YmB*R}6`bFw-=k#@X~z-!>FyAu1V<6R2*N}<+<
D~dYzde=JY?I+BtBr<CO;fYFuj}w^`93uV$8_LFbbm{Ls&Dw4>6gj#Ht_Zv7t%Icu3pg~T9edbVyX(~kV7*R+)PxSk+=nM9HB<+2
xZau8%&X3}E*viBQ{p;)s^SR_APPWsI&vm3a+}SrUz2k@!dQR^M6p7n&IIN_#Ak<XEV*3hdi?c5{0AqV>Y0n;dNEgevv)<tY>oSz
`}p|$wBFx;?X2)5QBKkQrq+<o!Be1Rrt`nA+E50KQ83U~)4d6f*9ywf0f?{^DF+HFdbz(D<E-qE(T?nDc2G+Z<lxHOv5iOC{BXC~
hqdqqyGhUcsQujew$S{#(rw%P6)J$AtVlEce*$nrS^sW>i6@J{b3+5MLz9kDRNAxaM1;}NyTe6`I(TMZQVH3<+9x8Y%lAnxr9@N5
uK5XpcqG)c%&9kOmVmn!bUv1i1ar2s4U0%cHV4R9Ki+maWhafLXA`?FGF$WDk7|6Y4g&&P4L9l|_6m4~=H2Obo4M;#4t2vFK}}{4
vnCfGb|ynZLPL3;6s+X?fI3F~EU;-JwK@sPc-VM#2>_|H^-z$8sl?#Xl&q2uV&(kLJX)7HW`k$|L5^|IL?8pzKAU=?5_mIorDk;}
Kw3vsXs#2_!E)x&7Dgy+Ee}Swddja*R8PT_qj3(Ad?}AD!!IL!=hp0hhE|}tP;m4Gky#2{2Z87xcAHDrdb6tWcB56eLD(ZD$FiLN
u6ID?vT-*YpU^}RqdEguMh3nL^(74-z#&Xe$cd7?dJ4!&**=^#f)S(dO|qESCo2RyE|5Tk@Jql?Ab<V9w50wUxeqm=TNJ4o(AwBB
DWq%)xpvmhctcr?z?}TR=VN&J%Y%zQdOE-UI!cL}hyFP<y#5F*!K18V@v0uiICAV4vRovU=hA{UU4!%H>M#}zz@)juqznTQdsIEb
-9W<p4s3Fm?ulkS07-rqA0P`4WngJ#_E&|{c5GBBVk4J~C6);_t_&GMlwdJuaY8~E-KicWT7@&)@B#XPUk^9#{`1}!szU8JZZDAE
7OZ+s{Y`blX=+Yk=utKW{g5*5^|=_vgi_u|niiRt${Cid2_*07sRwIinifG-0Uxv$q<60jY?(m|ovVM8(Sbz?HDA0?TiPx8#_Tbg
`<^Rsn-y`*{uT#2t+YDlnNi*hMq<xAkP{}GqQD`tJ&J;E?FY1)AK_4z5tT8wWF?=qR|Tz}aybEw?Ht`x6S!c3vEJ90>nVkYO1ZlI
nu9f;DU_5X@#1llFdabz;4_G^ELiKrt^$*STql)Tqn+EA4-gpM$nSeEe@?tv+TYJBs>wp*RlCw=cq9PGY;1^(;(|!%c8t@^WtI&6
j@g4`(*4Uwu6sNo937|FEfAN|>>%*H@N>ikjWRgi8R$)wTZV=5Q1v<gtZh&ywmg=n*$%fx4cG-?Gp>-C>&xP4MZ3#}zLXo;eQFW1
KUA_y84C|@gtwv2s%aXV7?Z7|FI-_SqhMO)lXli#jw#yHA><AH2SW?F!w<Kulf;W_%P26W1V$W=1FViPaIEkg#R+;R(Y9!@BZIoE
M0V|><r^_6nS5{f7ES1{fjf&#b>PE{et3qIi<m`+!T#$U>H1HEb#N?UGV_uxeSGvNJp0&E*{c2>y9ks7C0fv?nmTC~jXOM=ccg`5
oS}sMznH&Gfx{F^2rpXe-Y;hYHOOU^cT@0?AH66(62ZXTssx|yH=cN#MsT#N%{zAUhNCt=MsSrvefzPl*c{-3OiVUt_DUl05CX3z
H`x$lXbf(RP|*F3Qf=Q-HHH2Y_yfBOb}AJaFBM1Z)-wme-mzRM$hFU3O=bvquvP+eWWv3E`u||&fE<gmpC@seFJ<6rKm6d;MyRg3
0y!{7q8bPwDDk=p3UwDg1dL^&JiT^-+nc_?YeN_E_lW&?bA?});)|=~h1s{~#^gaX{oA6PxTtao68uqe+!hVW>L=u0-b$h7;4&e=
A+9PN?kR8Gtca@9)N3p6mh3CKQRm8vVsE~(k1LF@(|^b7<d-rg54jJ<mldzbM<b06*AV*w>ZCnU+$z)&IasD(zfk4uEt@{+JQ?%<
))>%9RZ646*yy~HLI@p)hGktQ!*%!S=G{<}c$)@Os$gSMc?sLhYBfOHs`14D5d~^9gPG?E&X$Cm$`GRGlW4*)^gqEO-BPv{%&tQF
5)a5d*s1nETQnh&d*{o#9}T+ULEbIsupSQ3^he?nlnTsGF@njXH}1i2b-Nk|1bu?MHlYRZG_T0apanw#fn5kA=Xa+S(@q%K>E#U&
KE1{?R9w|@^HnCjo`7pUpwqp03os6bUN+c+3PUJ^e7By{0JgP(>+Pt<XxhtdYrepR{9U;lojdCre`~sxoEGe<W$_1kxqq{Z)sxi2
9G}z`jE+H_tB*y^cU6j(fb1Vix$uFW;~vIYs14U(9US2Gw(4S?**dfXQ7xhxpB()<wRdOWM#sk;I45fukb3bZoaN>EN4Y_mj6||>
kLiPL-*oE2cMIBUfhE{&)ojk<r|^cFgmx;18JvChg}kOZ#hf4Fy0)MI&$V7DzwK6@FBA|<+*#FWG}6)zRkgd<^+n9uQ0`IB#4ch~
LK<w?^&)4jG|z|Tf(WbK-7(k@^Z7!P(O&_0w(fGdC7cibG-TjvC)!??dSL#;1c^L;Z4isv1_m^6f}j#A6q%^N?)<tr!?4?9@+6(Z
*W`{I3Kw=$593=QSDlB8P>AL(Oczj*sGuc@KpUtT2m7WVPN3W#f?EWxkm1iQf{^#yrm#WTx0IJ<m0YhV)kGtGv%~A;z)1xY{){6Q
GeAw_3%6(Sv+vC3Gsf0-&abXY65kU4O3Z32CwU)5BU(J(@OfG`j(EIR1Fff3PRlxlWJS26)VjmJ+YLxWhi<@7uHJoV{h0rizbYW}
g6iD<op$xn6auVwwbO7#0ehVXcLS?P<8CQlt=WUIO6N1(F*-$Bp6dYk*(KtTpbtu0lI-x4pZ@8@sn4CCeTsy~-E&vZ{Wq%UMHZsa
h}&%yWe!tP5(m7##Nh|Uvb%(~<(rjFOO_{zR{Smv$tU6(p`g5%1d#Zn0Og)_<&ACnIZZX%UoszG*b`37l=sfjJtxgve7x(hZ00a1
$Tk6X(I5ab)R)oKrRi2%tJRfd1%ma>CUPQK+=+sArOfq9bNsyteg0<HG@aU|0X&i%Q5>MSN=retR*hM~D(NN|O%Bp0c56<rd_A@T
s<0_$O%63r0mGyj+k!KL{dmFs_h(FKE&<2P{)Ym7uPFNS^Y3%YlkVjmApez3b5vFX+(AxX%4#h1K3elJuHX;_c%Q9C$6;k~#q+W{
u-G>HY`6b0UgA9IH#Top=eq?XtZpFHfK?{z3i3+^FzhFYE_Oemes<XAeYk{?T<ke(RR4D!1jApVsn~NMblgm5J~W%zU8?;<bVRuQ
(^apBay!y?#4=e5+m0M%hc{TUa$m~h<pig#``Dx%Dy}7F&v1}<X9I|b-hy{^eLT{#f2?F0P0JmX1BF4{9})*&&`xogi?szo`mZDR
X^;E%jMi(9r8UQKo6il-B1Dpe5C#N;Q<n1%slb8$&XcFgl?|MSK(dGUE&U5@o{apQN@0vFJq2#_x-^xe0}SSzrGdQ`zU`r+gaxGw
Gfso9y+>Jo-vK<Z8IXD(v7&hkpAU%j1jhn?%1z9$U0J4QER<rs%KtSm$z%TKMygQ)_+2y(_YHyJQdA%cOB%ti0f*3ra-mEeLvZz6
d`*^e1oF$b`*kS}#r3FR*m${Oa7XDR=`E)~^ZsUPla}uAmtj%q=1LEH%0x37h@#JQ8?tpd;#adSWiKlXZn68aIus)!_6qLVr9*}0
LE^#nKdhy=ME5;s0~l%31bA69NSD=H=-4OA1|$4lHa(An{+0{q+e-rD8JoMr1msbf@j4!tY_2EobiXXy>If#zOZA#F!bj6w9DUpB
f_|T(+g5sO#ht6F+f6z_ynf>7r<4~k#P)jrieJyMk{3|id1;4;ap*m~(e~tu<%V9~??W^0=dMG*D<a_*<<?TgD~{=kPwL?NCN7W^
2OWwNb@ZfD33idQh5I?-QQkfhtt=inS^fZ*y)`FP;8QLway}ubMY;W<WuG3?bOCcS63@8pnhGxvh&$rKrzPsne4ibaHu98a7v`q-
;}Sn+=N7FEj_HD04u4;j_yX6PLNr>X#Ri=I;UB2VIjBi0(~?^F32dcqc_>!i^8>S10=WkUKD*pkw-(U0slBG(Z2pzK?UXb4e<a>`
z;phx5WG)9nN!CSL2W0*uTp2!QC{{WS$whSN9l5=H8=tZu~)5-B(phlACV9?raAn|#seKK%GV<?T6XT#!l)2Mk8tS)d`Gk)IrqO%
<?X>U{&5Dfl+d@^nA*^{`moHqx`_{5O_MHfMOdLrO6;>Fm?CxLyfZ#eXE*H0;sejw&?*8mp2S=bAuTzDEEY3!-?2hTfYNAiGEDqm
7LcZM@5ocxislJ-X3E$@dngKY{Cm!KIFtaDAt?h03zY8KKC)HH8k0qrBy3Hx7rET!uObIsei&K#tSfuFkD8}@TNk4}gWWrrMi5;l
*r;olq~xz)jX>NX&UX2N|7{cf9j?i_o^MyOtl?)ep4WngghW?74$<w4LK9QP19?W&>}2)6da?am2;J1a+55TY=ek$x6ICr3O0{0_
<CUoO((-nP;K%Bvop1>b{zvT(^;lbPbL`QAFPR6i(%+&dOdx`6Ye3wD0dbFYB_92&BPYBL>T=Ua`IJDd=>(EP8<{3>G3@2&`@^~a
@;J>$r$cgV5T?I}y6>w>D5$Mm3=)7$rGtPcqKqa=3Wns%8OPE??4>44K5GT?phUD+;k)tPU+@!{5PXxoPW4ZH0=*5JSQnQ>#fHx`
(1iHZI==x`z-i>~Im|Zmcye=NQ@@_i?goYr^KSS}%O)9!ZdU=0(>sPx!eRx{1bgYD6Hti2y<Ea}14^^tNxlRuN<ND4&LM^(X4kfq
qLGtA02Z3#7U_ErW#>z-&&_j7kbY}kC6);U*nyj3bq=n-+Yw3^$MOK9@La4F_-NCP{%0v9$tyG*A4xg@E0x?V)=!hdAX|UJ<p&yh
*)B}=6!fl<`Y0BiB34Mgu`qc)QDC$wG<{;J{vDR`xsQx!?f_L$4wtkkVZ>LL9lpnwFC^~;;K2V45A?<skz9CpF+(M`{TD0xuEywZ
BAJo)uRyj25yHDkyyUS%{Z|l>gd_%g3}p_q7|_xVgvQU*pvfCc4Ba?wxp=*KW6q-P2H<@U=*AVm1%dN{ar;+1vzL;FOm--Ue3v_N
WlnVjr=ri^nzE;+;!D?FoQnby`!Iw6urkt7G&QoOE*hoj@Ul@Om!cN&TSR;$h#^F;krZDP!4%ek6$lG(H2*Su34~`V;KFv4oN(N+
-Dqw8o@MO+Y14H9Qk9wf+<aUuIAz|9$qk$<bgvko<7`B9)G1WpqxVO+`DfZ?`fOFe=7{kAPwg92l~9?GuFM~ex26kf37zDj|E6c(
HtV}jsTkP!KgqNJN%*8&J_r_gXCtgR4EZc|wsP5p?621l>480fuSZGibo8IlAWO|94b-Fd;Pc6gmPjtgW&e78Jmd3OX&~K{XiS5M
y6DAi{#M-+q%|RBQ8@@ss&5H@4Y_L$QKyd)Zp#Ph5AB{s&@nMGW5Jn9ft1{51YZzQU`)!6{b9r02zY(ha_i?|Os`M?!DAya`L26^
Uo&4wEzcOpiH@!SWRU$SrI))F&yF2~gi45NW!jIqiq32(-HUFb+WN27J?Z93{_748l)0fV;E0>_!^D5(3;~N?Vm4UTS>A%`5KpIz
M!eqatx%uZ{B*eMt^1Q-v7f%NLaKvVu@P;2K#P2ppcMVI3O0-L2rSo75!V&=tRx*N`bafpHB_k;+^tMinobX8iP)(G?rg{8cU(sR
Vzb@Q_~QJ0T>}#33sVddTMyvusaGC;;5wxp+HKf)7zJ^8`#BZMiV*FV@8KQmb(VUvk$0z>KuGc<ajTKh1^J7c8?1^FwXn}#&t$fW
(K09p+iD$Oo=kG{X08|U-*kbOhBRyy)!g6M*!of`l0dSMFujcG@dtotKu{oBnPstC<fhY^0&0?dn8gbRRvf8+!q*G)^~wQ6i4@rB
S&<TM6-$t!Ro3%W`kFf*v`V(QfHS8ApQA+ryL{o%qEcKxyW?OuKtsR3?2-itwB0604opu<fm<e~m9tt}BlqXFo~-(*d0TKZOftIJ
6>EPEgusAC_l(~YiW(<otXP$MA1(Y)VsB^-&Cd4wv(`gM&>QW75%Byt$uDsGtXXlz3^y3VK-Kj81<9Ju*bI|qtrT)4JUdl}|9o)w
Y>;Ne(Yv7xYwk9H-s<WgG8$v+2BJ`8@Eec#ir(8w&iaEfq+@6G7|b<aJ+H0qH}Q?$C78=vxcb|7?^?3SD+D(dphgZ1Ftc1qn!y{4
(n_h2CY#*Q9M#!SG^j&NA)Qr0HmrQgeo;6E7I9zl@8GQ}Rr*#iP%LW?gAW{_S7kDrRD6UB?mHKy_@t@m-}A>LVHuCK1-%@1$4|U@
K{aXsmRTwYCM(JY7|YYJ<Z31H@$8d9+y_g|A16}5LY`Fv-3g}@v<8<S*hbeI=`dK<SWigt_GC$X;nkLGoc~hs<nyaTJ7t4r-Ds_N
9T7l&*j`%Rzp_qp7nZ9vF5~8-hY4vVl15?GZH@4oBG1dU5$D|#M0nGV;RYP(nrC2Y6O#+4gAWym9!2ZTxB2Be$@rd&?KgsACI>qD
jm8!{zIGKT%bDy9+;xFx49%UjS~@J*G#Cf%^d&E~Y;5jXk|o?bYKzfa1K>OKdSkX0I3U21IXy!KfVDmv;GFR#Gt3Z;nk(lSkM~w|
6VAvCz&k=OUP;->u?6<rj7(S0O{r!{T&|aTRd#mo#Nk|A<t8S)({yZWI)P!LuEf&|*MB%6VX3!M)|bPR#`RvE%`j+MU1hiUO=*^#
T?7s9Ozaeu=qt`%VfKd<g5Rw9`G0asy9)W@UqXfWSc81<_SF#j3-*%qNKTfo*6zKxx#3+S+3+PZE#KyjFT!o@J=?#tfitq5uMSR~
-S(FWw|<q{e?-V2Lw64mOGv*o$-cSty!xIIH+k11rqXCPr>wVHp$p#G@Snk7<7zQ6R$Ch>9|f>{HkT70gwz29UDnRqiOj|yrwmRG
b4=XP4-$LzUovAx7#*o1^r{3}+g4?$`G6Yqee@3o?`y+daZ9ZLbq3M6<wOZrZW9$`V?Q2TS%+K%yZ3Ja?n*3ho4ysNX5|_XP%~w9
hy@Rnx!Q>%0L7EWwz*stNIH#5>Ah`?PM2mr9v7Xw9x7WF`qKzn7Dw}rEKPIXGlj^I3;U1j(A!z&FOx~eb*VoO%T53*xYU}{TZPLE
X&8Y}t2zK^0LarBXbJ7Q81Os1IG)_cE8(;}V7trxWYT69@v~(+r0u{E9aEbAhgSA}7q<c(e=?dFCw1>Jjv1d{g}aQFj`Kdfi-_g6
TY$Y)NtA2D`Afvuc)~?N>|Flh9-kYtL$Mg7vK;!X$s@ny&9RQz^mM|kt1`*(@2128wYJBM`mh1+NoZf*J@4`IY(_-Bftyg3UAOxR
ClcM@4M#nU-4KpwGM00D!A2{^bF2YUVU52=6A(Gmj4Chx_%IFOvN0!*C<xL7GB-H1zf_d}&)}Y9btJ^~2X6^sw|wvE*QRS{mj0R4
W#Y;QprA+ELaS<^(gS9g+@P*6m@C}1CyX=u`P1;Me0_Cy;nNBNR~Y=`9!@Ce|Mu{&2x}E1z+8CC@!mz!(Jh`H%>DrH;?#IfE2ME2
X`(1^F?Ci^37#np2&snRGZNwYy`NvJOSamV=9Lpp?*^ieev$jZ8THn7mse)zUxd~#YqC<?v4b9Pah-qIPmNT`Z<Yw%Zz2nAOU+od
kIF_>WY9^@x7eqmdy;=_{NX<^UdZ7q)@n&Z_wQD5ZF`W{^7NR0m->N}9l-8p)=H?-Df<H-N5mbZDY5;6^l0x0m&!Vd&nW+i*6rz)
x4lO}0I+^&WrM4GVh)Jl|HZ5b^x$vrSyVpLHq!<(TPEnpr|>+JYjjqzIxFmwj-H=_Jb*G4NIysRE2bFv++qU>GG3o5L|Qh80mzWz
`M=x0GzS#2Y#|}21D5viLj9c)@0z>lz&LN@?WOya5%ePGf4>sPobArOJnB_9ac9dln^B26v=ZAoUr`B--o?VW{|r0Wjxn`)jvggK
@ICoOnr+GsN|*o~$7)JDvGwTuUQ8812Kz~U(B}6gI@R$N-M^lC#TTB=wQx_sTw(Zl;CK;vimt;0-qtcwV3yl!9xu>k&ruJ#=GZ(`
t=5l=5cc%$N>2pIN(z&D^Gv&9uH4rZ;4<UPnkNe*(8{MCw=VPYIhe{n!wqio!cr2VWlq55v$fPv12hdnaL={YKYy&8O^<`@&(T%=
8w}z+0xh{sF$w(6Xoh9xP{)=TK^Z@TK`*MGu^)@##<Dp2sO{Sq7Is-}1uZ=@H|7GZssn@>L8_o6`e}}1`!}8jOmVFX^%Ovg*WhTy
H*}iO_Cs-Hf`7?RJYSvNet`0urSA04)qJ?KLmd1y6z7_Kc02{(nD?e}bG+I+vrZChg4&bSkj&?4jH808uz$8#@wVZp8gQ)*C?x8c
%^HK^X*l?T>%LZB7b+;G48ID=(^>TneLvc<{#JaJhXB6f<vmugd;=I@WYYHA)fgr$x;;o=BVkRSjH|iDkOX@Q^s4u1IH(dw3VM8X
auIvwWKY2{xE~p01?{RlSIjG2Z!IS@2p;7r`@{`&vKwF!5-5XMzPI{Aw~7>_48VG+1Dx#E^QH<7pxQJ0&oY@F)9$~}`W>o*kinj6
m(J0_&YPYuaF({c3fO6LnNZl>Isbe7cDFWkYy9VqH4l3G$6@#WTdcQ5!@!1YCjdoT<6@qVlXR@^tN9LBl^C(}D6^DkEd6F`KGZkH
L^;!J30{mod_-ph%dR=zAs8e=P6C{D?D&fGffYwqzxiTX??xEw`)2OaFFRH}R+m-Ts~?oNPGO;R2k(Cb6NFru2=DQ)I#xp}Ru?8k
nxLQzOm$Fn6zh)J4ydcW3Tpx#-NHNO9+=^)UqZJq*kv=$Ac_`{<mKOesgK8OD!}N5FsE$^0XKE2o&#Zq!y2|xz8C5?+5$0_QGuui
f?OOQVI>MKs1zO&OePq^2J85yD1SET40Is-$Bo@qUtBgLepZmt(g$gu>X75_+XoCq%B&2H#Eb`>dwF?rZ3{w4xO0z(RtSLqId9)0
x@5{-c0*{nkv@S7dVXomA8r5Y8@4@dzUSDu*QnDefjqkC=na{L<<dG&b|OcVw3gRN4#nrM_Cu<H{JZZ6-{4oo4K{6`Utjwa=}Bcw
oDv&r?^L9sN>Z|(iHI<Z7B{T^ZDJzuQd$*pu;amNnI(%pmFcq&s>*oJc9oxYMX`yT&9pY!Zc44FB?f7X5gw0A&0u0N$*I_ZiN_9$
HdS+fXba8m+J*xqfgZ4y7nNnyLf(#@eAYCxjZ!m6U#QlRi0#X3-W*@~R*Zz_h?@N-Cb!%l-Z`nB?7|h`Or~qijjcLSrXe_U&gh_;
gVXWLwvNcFIkNc!XnuuHt^!J%b*kL84(&ZGH#{JgOjdGERVZA4_K4_Xa8hLblPnX-=(JFfN2Y=YFwFf-HW4UG)--7`UlwIL$N#Yt
MQ=LnvtDj*^K86h5fk(*3x&;_p`=Y=VNTMv=mFdDW))6!wq^gN%S-Jfa0ra0^udQjxzxCx^Zm5^+13O&DleY+l`VqmmY7Q$WdR*0
@8DFz`jLjO4N>;-bRdd%Pn!&``781xugaK?BoL_lWoY8n1U{^h_+#QxrW(i4|3!j@R65_upf%6jrqh9t@sj!$oT=vN_OzQ~tj=R9
{WUPH0%wp3TcGRwmm9|0fDI+r(#pRkQHfT^ShgQFg6lNXh8rL|kDy&D$hbrVmI!wJTV1E}8S?BSUJSE{H^Dk(N^I2#lZD(Dft_Rp
7~nLECX$T7GuCdF+QYc9ymP};G&kve8#zab7h{nk{qW+*vMBfZI6fxig3ukcACD==q4N@OmKfk@C)iE2E_+lHwSNbpeu?62jYQt0
Nor$=H3Qhd)Zd=biQDdn1tn8M*R>sJIq4Wb*($6`s#R_)5K0eO@R!34*RDrCN0;twS{o-KRkJs52V3-EpO<iO1rDwc-$b;d);J^y
f5y%7C4tw~OO*a}MrI}tL!Fc(;F0QjzDq%JHM^2h3ZGKO1IdcGy}wv@mixDQR@k2bYcj<I-#_FaZ1w8HdNoh<EbMY2;z+-enY|Lw
HQM~>*sAO*{rb=1xSnyS5Ch$TUeyP>W-mg2%91h=B81*N`QKVtK-Js8z1Xf9agl%ug_st5_opjI2&=q4<SS%Ts>T9>LP1gRc+!~w
sLPBiCN45Q)Mj8==6m4Xxe_`vri={Bmye-&YL2W0HM<K}4ucKRY&AT(jF88d)y&~A28n=B(aD(kFj3{Va(WYqr7Ytlp$F%VPKqMI
L5{XUy0eHw2LkA|Hcum{+so5m(|d<j6DY)uL0zNmsCj*<Jf|X>`9V8@N0Oi-g0}1RJxCaa(JocHiWY<2ERm&b{_ik@VNWd)($V1`
P|bf0^BhIzJr(k+G{IyRUr-EqR;bMy45rRu($q)D)PUu5E~%I~LQ<nT(hw^|Y@6{{D87zqCVsPOZ7f$Z*xa#>iwK2zIw!;;-Q)(y
A;=2<q&s|$pilaAGs#Uvye1^K^Xk7wU%srjOh=NEkJbH<d}GY0S!N#>FwWqY_%jo%8(Ea(4LQeh4XS|y$Ea63W!7LNYjUF#(-}k3
u!Zk=iAC<9at~5?7xb|Se`}i5FNK|P{_TmHzyRL>w8%@XpjhN*)^?45fMDJ2;Q=$wKOdWj(4`7^30a_jKzBO9!=<?3TxNLtYWt#j
5kC7)&Eok@V%6KZvXiN7&6__;ITV(vK0Rlu&ce&2z+v9&SkZ!pNyVb-Bb0YoD(mYt1fMX41s&)m7AB$g&o|dPL7ckpzzDP0`Vb9z
MbRo*wU74$RtlM_TBIxw-!c9$D7=!9Y>ltaskIzq>j?zHRQ%vJ;j6K2SGmRqC#_A7*WaOeN4p_v&jgi&*Y4~E%XVv|UxdG9Xme$!
a!o>A7CxYs@nzYzP?sP5jiO)K@1*Jc2-cL;B5Hh$FmrqY1ZNQ89%NrdRrXe1bX!rMw+6?ENYpD=<jiluBDRG3)`J}63E8PovEtO-
eegJ!ol()0#0cA4E?Pv8cV%_d9Ks=6h-3>Q!RwhR#VT>_yw{1n60Pu+9uz^=kKrl43A~nmW;kA0eWG^D#H1%yO!I{|2uduBOM@MK
{WeOp0#<byI2@5LIQ6*3$OorRI>=Qd3D~W^36DuTAdy)ZiS5Q>bQYiOb9akzp>+{^se)Mg#gJ5}qFpPJeBQ8#?_TpFA^?2xwF8s7
E$|>ueeY!i#__E+SpudFPPqaH;Y=6~?b1!*xB>O$RkS*1!FpS>ywOqS&&bFEu?)-k&9nu{qV~PEq!sL@tVbAHtLHP+U^qUhUKz~L
XJp9-QS2MyO%BCW=88I1F6JD@;42t@OPC4u?s9h|3wY@vHBHf63u9rb7N_ZI<V(}XAs5$EJH+}Q`6<WNqdQn#rH#GxcFEThrW@pw
WAq^9Um{p8PMN@>bDbmp+^Wa5H7pY;=g+9q?5?BAPO@VdS&U3H-fgE=WwGdimH8$dv{pJnwumd(NF5TvtZ3oHid*T*o11}&XORRF
je}F@A%vz={};69^KccIr`pAl*PehbY;6Hs%SG3Lm6|@HVREFdn;r|W2l=SrEQbB9#9YyR^)2AVHy>3eaYf9|u9290`&9qsydJDe
ov#0NotHqQL)|f9)FBJ}aV?9?Qo0r-Hd_F)5$k3o9BJs2++`9cvQQi?1eQ_mQANrdB1A;!42_<9Y-5Rk3s+lg9gqP>kg^lZAw5+j
zOu+%D#+B4pn<Qjw)qIn@P{y}g?&hW^XIu8n?;m5v*(54QIeiKbTdRhSJfz|y5Z^E>?MVs^VBOy`F&PGDD=<XorTx~@@$9rG0lSg
Qo5yt*{=90HK~DgVy+{s2*q!B1-|2dgpZRI!s5E^M$znS?`!IJp@ni*?Tw_RZD0$J>a{ZXMj6Yu6peo+_J(s+ctntPx*TNxaY$M7
7|PNsbZ02%Y3l%i9MZixxL$>^e+cY@vHR61`wst`Jgpg@nNyh?+i{~5glnT~`*iO(9@D>5%Iu!(hhPIb57YQRT?Afr2pzMe0}f`N
I3Zu*>~drUbxrxcD1{_H`CHgXyDgiRaqKn|;C3InAB=p|%mlbpOMNTlsD3w8C9L{c_+ZzPoHqlOrO6iT*ni)<SXZvSXL*ag-6Y;2
nIJENs0eCbvmRoIOgQWddB4T}9Ad7@j>kE+jyFI%s0g0%`2F@vQeda?#HY#KN-(3k?f%Wmm!81<PK`cLb*{2?M2kzq4C<nDSj;rR
|KLgo>N{q*9O!m;?z*zOQsr7I-R%SBenzT2mEuZ@7hHfz7#Ux+VEC1_qOGfuJQ(Q6CqIb1S$E!G0G%@FUV{;M_uTE&)6VG?^>;it
!aWl=sy6nb-YT3S<LL)jW;pKQr!IgdFS057<8(nyJ?2_*wU5s4xE<VF3WEX<b^N_t1~*(f4tZuY@$Zdt3sjR6K=n*G>~A+G0QLOc
Op=>!c58eKTIIYQO@teeBT(e%`{b_c!4j<Z5i>ZI5iphth`HGzs{i(Sj51uzK_Do0<H;OfJ6WfbI++_XBFWFdm?x@kywd4CZQ1_%
)QO4yMha&O2<c)1*V;u8EaBL2M|QYJNThP^mD3yoGKpv<Fzlgf3&Ok}@$&eF<H=K{^fM-Ga^!@ytNt>F6v(Eh{(w4=(7uJcwE<Gs
$Ens}rX-e`Z>z&E^n-=9oUZ=b?F96I>4Q`>#6(uY1y0t|ZfU1E;eu&!Lk)AdrG+q!h572{b%f_sWxUKL01ydJJ&({URzA^oXVcxN
PL?PY#2SBM(mWzJJN6C4ycJ2o#C52P?cdbmTjnU}CfoAqE(vr>^+=g&z4S9FVKZK>Qil!l)tpg(Yyy^Wa7J;ryv-F*O3^tM8!bG{
A)?Y4$AR{NwYEaW_4J=|fP0xyA1}6$U6_<8d)K>HcW7Q{VHs8I8PZk(bF+6%0y>Jhoi;WPb^$!jZ8Vb|E>PlH3kXU3iSebFW_u^W
EoflprEz+jN|Vh`bC&M6k=SF5II#o}I2t3(^6n~0B3}-<Z|`?JzpC{Nnk0JC<tgJXopV`_GwJ!4Y>Y|jF1QEWmZ>~EH6|@1TI-^s
#JC&tNPKyU!r24{ZBKO^bLMo!4#3w<C-h=f6{%41IX_c_fY)TAHnm+*UNou`PQY=COSe9>5t||yYHnStURF+6Ro*1Sa`P@o{`Qh&
{lacN+g$(*?rng<x0~SF-Ln#&#)Ohd1z)Dh<K7AE5xj{$KE3(|#|)>3+OZ4MUa}Pv@4^qam}f+YeikPDSIl2GZ^7$X7jYFIk?PTe
nIJVr6>Opd#GI@JDDz-1=idlr`eZMBz#4p~;4{__2zEBSe5-ot;L|}gV04Co5khjRKViA7<vBH_QSMKr!YEQF!JXpX^q6tJ7jVkw
qDDT_ejfkU0}`>mau0}$u6^@b*{}OG$~e@@9jn*yvo0jJ6aIOu6OW&_AJX{9kIYHpCvlkc|Iiu@=}8&3ZT}iiYLX}xb}nrUn|efs
No_BEkd&}M@*F5X&XGKVwj6sel;Nt;2ADE#6uB_k|5mCo<O~pC0z9ddrjNuhF&Gje+K>>+<W{+D5HFbw{(6*gwIkJQ=4Yq~JZS+d
qtrHlUx8zZ=7P0O!JQnGYL~>Bor8XF)yX8bo^<v!wiw}OW;?8DOd%Mw)-;$wTI9Ls(iwKHC|-_le+}H%4fYN92iJVntpy9U8Lbyp
$7fj_-nj6H3dLp}D6Bb3;jL(}M#D<YIE~@r+J>6AkUt#qQ*eWn%Mt-=>BMwpom3LVxnvm|s?>Wh6M~7$v1O)2wzXGDx*kB#H@`??
Uyd|$rSVH5JYzGC_fGcOcmO)&5nQ6T1p29nVTtAmQK9{^qE`1Vz4RRre~2~j_J0v!Y(~zPfXVsF5yjzNdQ)JJ(nk!m>WlzO1&_Hn
F@-<QSGLCILg-64^8sFSxd66j$CG^eeg!Q|0=Dq17s)l$gTb0B1v}yCbXhw$G9C}EeO#O2f2>Zq((^xSyhlLig~^mco-uAxT2P@L
3XWZ^a3bD(d`j*|IFcGNCRTY`MtMI0L44>Gqma`j2nR&&5Au9D#Be!m$4lKpy#DW6cbXW3s2n3ltwFq$L^H9~Tw_XUQCEINU}IKe
bU-kujc1_ap=YW>^tUwSXR-$5EU->jX~zT*&Q)3(-21^9L;Zcb6y1Fk$w#%$epZQkKtS^^v8kJRzBDTPOq0uB1tm#6FmNdYi#i12
s2telj01qc&`%shj3#iDdExT&J{bLoo&S2+<TXXd*D`<2kC<lBJ)B5cYfTMKxn5Q?_c9+^U7jV}dfm-cBwCAYIvgHnPa(h5yhn`$
VM}E0wG<LxyOSmeEi2uV`RQxs$#Y7t+k!os0VrzH@z5h_k3%H^VXBGy(aq_%3wiYkdE~%tCClKNbqbu`02h?1jm%J=3os5H{x040
mLiQ+@r$w;NR7O^$^}r`F7cNiOv<ctmPU%h@rxC50rqx1^ZCzPmloUsqqS-W#?P>A6HVC?cbI#h)A*BusU^MK756)26qel3N}K{F
B8wy7j0#_Fg<+A?d-eT&@t;?lneEaX4O&e)X^aT%G*uFfBH4Aash)VW>KnI7U)lxW;(81s-W-p_c2*+<aHMeN7!xljs4L0kbjZ@0
KR_|guaDh1%v(H&o6BhFsLY~t%=H719x;hv<h8Vi<Infeu9O#>u0j>&)8aMLjxj=?TXI6$R%ngvfl+kmCzU(i+Qkb^6tb*H{+|uV
K#ozq>}c2ii<u_QA9*{<t&E#@PV9^NHJp63jY+`@xA|=^d`5@k^n9-9r;c;_bHaxcp7#pDuDJ}Pgi)aSg>fDkB=3?!yq}+rZtqC!
s<Dq4;!58!WUCask7bvcZjo>76o8&59#o+?*Qt16(y##O_N|Ck%Sn+9(HD_ckmjqjlR2HNnHG<d9=N1L5+t)IV3^6ZCOojX1eHGY
%c^BiLBtRdx+{fNb5>eKnO|eTvGNUmW4`h*tlNv^gp*llo3+0~C-O@<i4HL4!^mo&b|UX2924j-kBBT-;_GFVJSysVZIgirOZZoh
r~IbCU1OuUIlyUolH}5dzf4j`_4^)G^6}L*Juw|jqz=w*Gos~Y0<>7Mo+~eP0My5~Qyf_U?qc%v<0*bUGawhzdN+@6709;2Gjh(p
WiH3xaw?kL%1l}C*>?t@mhUB|FGthL6ot!%@E?=7^y58y6(&XT#XqE?Zni6E0CLA8uj;%he%;T-#0NngVW-aShj|OitKpIuy(R}Y
3~!AageB%)A!ZIF&h+5i?6P3C?$N*GiW$O-;}31FzBcbhbDk}oCaqj@JqJ;?BKZZtLwsH~$#}XdI@3wxsiI*NNREo>NI=Rvg<&c5
N?qQXT3{!l-vsgj<5%N}sLtzkGTF>clC)>5Fjm?cPd?W?Ln#5>!|~dzH}v(n0w*IM3p{tUQYNA6AWAbQe%;@oxdd^^EoPMY9abo1
=tnSe7>dUp->_mGvrg$}onDUKLN$<naD@y^gQY}9Bv?=4{=}_i7D0;-DzB7K;9s$BK=>Ll;X(Lru)#8|mi-{(zTr^=sBiBD{$Ejt
yCd$XC6zZ7<vCM-5kTq-Ym3)0r%qW~cfFy5iMH@{S)S*oEybs*`r;Ruvox@6wVn8>X7uW9q;2L3zydSTm|*;FI`$J%`=Tt_mQdKq
qAK#ne;ZGsM@v2eM;GuU2Yl5cG<ML*2dz%u=LwX#Y*$wD3jlTKOadjxL`YBv=}}Q!DGY-=cQfP&_-GRFr|9b}Q^$cJ{lH<<ctkcx
_3b!ow#1$Z`nQAIL$(is^8hB<t`mrPeVGC>h6q}|WCMUX7)Hx$*J$>o;DpprqW8<S#HZbRl#(4)WFA{-zpxOJnH2!z3k@Cue~}vE
);U`?M#T@Bs!uF&X6y}Ck|i@Qfkh0xuEcj??KL-K(h+Jt-%X@P=+PBudobG4PO7L!3USZ^t*@J;*JHr;KDAJL3qz$HhIQK1D4Ybx
9(J*6M-Cvy@u<D8L&MRzlTedQLA$pJit+&rw5o+C{HROc#an*rd&^GKn=L*&g*QygO;AE+ASWapY>`nauKD%)(0FST&@F@t2gXyp
<DJ6l^0pp6;Jq_cJnuCk>Xuzq`RP4H`V72^3kJ4ep!~dKC;4l63UK9DYAj164bA~>TWeJ1<f;l{iHZg@AY;2J#IbW!L}+yLWp6wo
sh5{aw^<Arjd5T2%Wk`Jm=M!bLB0iGUAdsO5<g*J&<))#7EL|$b#*j6RIa_EJZj=WJt2r0BeTx4F)O0yYXu*K;8NlAG5QgP0ijf7
I57<IFZqQ)0^e#rtcf8h@+}v%C06MUoSm`-n<CGy5*(nzme_Uo-(0?er>cGBzI4$9nRg$*21yzCVmg=%;K(?kU!YrIf4NcYV^(Tk
eL{aUOFpNZJMIYag1)I^BvY$}LwD>qDBthGRH(ofca}4kLq5Pqqha2aZx?C8Lz)aj6Yk9qvoZ%&Jf}>Ra&F>@n@>+~vFe%Rv-*31
K5^5&hpnaWrl;cO-;Np@q%%UF&La@_-f@K=Slz{!`Kq7@ss~Gzsi7EVP`BAYTOZ_Dl)yaC+}{C{sHHPnD^3IpiG&uW<SO(j^x=yQ
Xg0u|RUe)iUa1hfQlcj3@SLk<K~`-UGpCxt^uLK^v?)f8^aH?(hS~yKPT+P2FcpzvPkW-tdMpEcv2yHEg+Sj9W5D8{Of}dal$GS6
GV`C6M@XlMm5XY-Jmno#DKJ@VGN3XRM;dxBDI6BVBq)+Y3_Y-?hUG#nu=PPY!Bp0AAk<s?+zC}ASwPwRis5CEod;QcuaS4s$qJ-p
tPkxd98%Y}b=nwMdX_`6BSXi1?Gat=(RQNiQ%5A^(}6C++P%;r#DZb8l7Z&QqZ;tBq?bhJ&GZCQ)%DGcln^i(Hi%1|kEE%hc4ExX
xxkCtlT={BTvg!wfN6}hcWJp1m->}D#vojYr{S>fQD=80<(pS;r@dLk*Quw@t}|BF4b9c};o_3z76?m>nTze+W}vt+|J=c@g9Q=7
KcbyxcYaEeHq|WU>!Nm$0oMMR;$zH-tW#&t`-R%H!0BNNqXgR~opReGMRi3hoxI~wK=F@KT~yK#ci_{NYwwrqWKQcUU?dAO0Q1)R
PN>?PJJF4hy;e+p;%mFHv_&oCcnWydd$7DuJEfZ?F#<py&r3F{X;B}ogTS~gVb%k^$&J^?k?cX5lkXPuYqS2+*pXlUiJ--P{4#HH
Q6)f;VlJalU=o|=+O~C(4(B2jMc>UmtZVEZo!v#z{2~M8FNZ3ULPVQ}D4MeP&TaE?Vl9#5y?sZs<`dOefu743c})XI$QoVHvt6)6
RZ+5d|8{=!8d|3m6lEDp=Y#&IAr;++2&-~zjuvzOMf0?`;zlkqU0@yBuiaU-{PE7;1ZrZ|LblrB2PAi0?2u5h`dJBP*z98Jr2Znp
ddzVr(eHp2;heLEMtCQ5=4m917khx)!xOViA%duBo$+}xhrx&L9tKZKL)19`bks+6$=KeEN%a`dn*!CGf77j_<4-fv!oyAq+l{;n
;3}qzEA*h%b9IkTnVIP3bKe}A_O$<es~hr`TyTF|1A4)6Sk{cfu<0{#Bhi`-QAyxY3-pBMv~2XKsIyRR*=qDokOdLs&$OrK9`&!?
v8hePQulsi7yl?f>PWy@vMjg~?w#zK=7@1W0)On4{xxR~mPiBVb^vq-+clqIzIuk*0ZanBsKj@LF<g$-VH=<}*lF5|(Na{0e#p$j
45jTeDWO~Gvpta~Kd;_{hgKFS&t`LFi68`cG5wyzDm&b@nEQcWrQXK4EsXP;joJ*6Muhr_{lsW;PITpeVqnIijH1R8yDuT#{;~PS
+A1gvs9L~bU(U0X6S`S$12bQPot3i3LVhh0{xUHgRYRBFYk&Oa0~+&52Gqsr8>YZ1_2aR;oZ|?B358TH<O%v7=x_>(=7&-A+{b+5
zVkt`-LvKXcjg7+LFNP0qRWgd1#jGyAk#q;_VV;DC*zTNQ)`H!NhKvA{peOoY?YKiDNmT)UVYAd$zj7X)SH00-4OZEk<sMW)h0ty
QC*Y4#lb0WZD6Hg8nR2VHSkqb=)c$;cAAlGzMH)MGio9`aKDXG79LJ`;=3?JZ~(B4v<zY;9UjL|<HKMju^OCVZsxs7!IM}agG%F|
+Osi?Q{{9B9}2q)#)723+t^Bl4~BKDBrJP7W@ZbgI@MKGao^za>|AKQ3jd{>O_WGXWcqD>^nY^Wv)04J1Mn0ndqWo{-t2H7f%e@l
O)K#20|fy;)JOfEOfFA$T1<X`&8lsq#g9!{iHxr^vC++CwRqJ|a|T>cs8p=?f1L7Dxz%q623rcLH7_sj#3CGPU9%jOL#g&dO=Cgb
kq)C23*{}D!)bK?PDP6b$vTXll%zLX^|gbbEg}=MjRx)q4o365(a)ZJ36O!sV76{dYIfdV^P(SnONI?3I4ugXC?wbB)`?HJxtGC%
{+O>LU@~j%2i@$q>%I5KXW3H%gXFr(3SxK)IsVO<r9+a`WHi>BA5fi9Bquved1tBqa(NacHp*;UjkChNbvKbvn4HqgA1u?s!%Rix
6nd=?o{G&2RZfi>vQK@FVFZ+tG<`##)_;ARm3gF1Bv;+3E}-V$;aN#_Ai*G<#FBUEJ2!JJo;yLpNq~_$6$k7xi^iBtxJ)irFS98>
%FW-%H)rYK*O-M`m|kcJsN$UU2o*(qfYGyD*x{c+VNk1IyQ}hX)EBQbA{<^Sx*B4X83yv=ANg2oE<MzVVK;88w||nwWo+;c+n)7>
qNi~6-dXLlGA?ecI#>(4$H8u-5$Bgf@`{!Nb*S^+WMW)uU2tmHF3yJ8hkuiW{MrM{SlWHAL%eOtzTBCjG_W}6fTK?H;9v-+9<lF0
U?C$vsP_4(&4Qs{c3_Z)ZWu5hOw7`(nAhyjT<a6Bgoo>uji0^qPdUQ_+c`{2mqD8~q1PC;qZT18Wa%$%z7wgZ@9Xusa;FELM%;}5
>sp0ChwrY+m7WrEHokCQ|1g@@D1`(&fJ3q4aiafzg~=?YF6hq&N$j$W$JCBN9ft8nxX_T@w^dYoFTvO@;`;fpoLHRKG@6{WLdCY*
=!X!n{;lb!Bh-~-Lm<N8nMaNhaVY>MHTF^A;|Dmrq_(c)?RRN)r*(I=6g~RG<8>xD3&&RmY2?sRyP-ovnkt)g9@g2I??hcQtxT}o
ym(=4U$(?Vo>7g(3p<};<lXnV3_Xqa0DrZ<ZJC1M3N%?#?r{M`uAflWr+mb3Cs<Q@?V=#iv5b$ODA*X-a~cUd54U1UV`YPq2}eG`
@laz85MNe!B_knQOW24Yj+XtmF@KK)wD@pISb?ZpE#Qsi!Qjn8Fi8IX9u+LUc;{1J$+OqUTzppTHJ(gG0OFm|Ed86Pm)S!AH(4EN
5ms}gL@YFp^PK_?8ArOQ)5-fV>lU>p$eRHPy*4?~FEbL&*GUbh0BV+J&d#%I?1;v07*~^$tJ^blt+ySh|2(cwVAH{JTxp-vn=A6c
&Sd%4qM8Jh09G<_85c$MmX+0BFV#6ze+bG^SQ>@G9&qof)H&Mks;`afhSt{dY)~5e03D^kR61o~%O0zaUoBo+Ro3-_c~k1ATHj}p
#0!W&i$)7oJo~=oW&ovLG>I!}_@X)g9$+low&k`2DH0(0U-Qfg6w$+ecCPFT1;W%yd@Xws&f~r$Q`9d`vZ+6`k4NI(<Q7d;W@?FE
y`gdkIMN#DYi`N65KC(M;UtK+XVeC`M1jP2-j7JUIsh8z2M@|(Q-yCzf;0HY>y@Ski#^PIeNGq429Jv{P41A3l)V~FdIrqS7YBbu
EQB$xmmc$umlfrcb~_mT;(l#@TFhQ8bK@hHFkGh0D>SKI(8LFR9hMyXM0kO{s@bV->i;YqIC&bwGhj@`y0X~>TfFz6W%5^tV~FO>
;`_i_xcB}zP~)ObfnGUFQEcqeAndqjm?<%qvn`I}X*{*Zc3;`+?ak)!8%-PkR&0zUKP*wc34RP0V@)O_79nTVhD!Q+Ew!l}vm0{h
yTF^Lov05ILHpXrg!zG@0Ob)cI)ugSM0KLOx$3OaCqmj-DZu(2xC>@SJaD<0R_eHi=!gCnf0-DLyZ3$749mzlnoqS`LO76{6x`WU
$Bxf%npJ2_Y?d6%$fMK=(O%XQ^h24Nr32My8lDXRsK?y_MPwK8K}Ln8ipBerPB7|YGZ2nI9iPM@t631B9d!SNrs>Rrjx=r1PjE`A
fikN9WTF>S9m8Vn-f<oe?PI4e;OXr^UlnT<XFCQFPw1RID@k)Zni>ea!6V0mo$XImL`E1dPg#)CR||gD&Q{vPZTV3pqAv_A=mq@4
aeD(%MEQy6Rt~K6A$`HHpnIO9lw}XUst!J97y~mdC~xpXnods&)amb3qE;mQnHL5F%3R7l1Z3Tupolh*RUY|DPExY10%5aUZRwc-
EI{HH!*k{pGu|qOS7@{ZWZt(=Sf(BkwQZe^U)M@DXEnhmH;T-%dl!K1!&7X|j1AO|U&st6o!%Wi{A8DumCI1K1Yv0U@W*G9+-=^r
!8a}_-78MDgrA_tDM#-U6^Ghx{gSmjMVWN<vLB6K6ycSD^M;Fmc6~hH{U@DZF#N2TnlU`D$65Lk2EKteZg=4X^FPRs(tN>~0<9GD
>wz#b*8+2Y<sLi`*i9OA9RyY8+JQ$D0Q9vg4eE?@NDbK%Aal9EpV!yp=+i!b+M!45OSO)6yoyoz*|$wBOYEPIVo7|+vbiUu+6W8@
p_wnqq^A#l;u0)$JMkc{V=k2#Cf0=-#2ZEJk7i-b?e(8WH7w6}HcZ_iCoP{di3`F+ptdd|aipBk!Hr5AmZb=`&F;ihYZ-LZZEDTb
WtMB)*$2|Jx8`9Bjw$?UX(y(<97#=yKaKGG<R-Wg4Qi75IZ=1UD;d@#6U)UL?hyp&tLPHdnGv&AHzXo<LQ5$u;jsyYPp>79{-{^o
TMBib4tT?05K#(G=R)-lq{d?Rz3d&;`+X_4bY;ZQ!b_HBJ)w~3Ok;u-6o3-uGEh<Nhl$$e?)-E61s8*JF(;9CJ+|*tKq;TlGZ~kL
Y8Br_p+O+Yd?!m27^Xv;%XJvOEu`}097yt7vHxZL-)4cQPmnevz3e|TppPmirSApNi4cz=jiV>Gs{k^b%`HoBL}wZy*z_CBPhMf3
wD89JX$7n&SI#4f=6mWiX1S=vE2OsXWV6c++@)PhQ$@Vr5Lacg5m<7cZeb}iSQ2>Ksf|_HdS`a=?<Bpo%K*`T1Q|nTGZPAD_y2g#
-P5SY*YaD}E&q~BqpZ0xW69AuyGR2lgP0?(DAPSl!w^^O;aC_A9kuPMvdEH2X^$n!r5qnl{lXTD+FojUh&gpwUuB5z+ishH9zfe5
jQyifNbwoIat&NVj7P{DIxfkA4Rj%HJ<Y^`d%X0aq!@-gNT)5OuO&;haV+d_UbhddoTh14%wmdSq<IehMyd3{mZT}hfdz-<h`d}l
?eyoPA0y5i>Vl9^YcXCj($#v_*L$NB9&{IK`GFrhZF8%mQj#bNLxZTi!RhT+>KOhV3nG`wba$TcJpO+hA)4~cKDBaw3SW&(VVra#
^YFW{8hzAq-hn9mkdXlmKDByl4-hMM<vY@JnxlLPtxJnq!-j5_EvnKk%~S|{$3<!kmtFdZNd@!<If_u|%Ii|+02IgVoq<{QtR3=X
CS_{7XtRFWR@4!S&>Yr^SD-$psD;^5{qt<dAk7GMB@bGVv{^VpYsVtX{Uider_hwQXWzJd&>Z<gIw~!lJtu6Vbs5(q9hKLR-0T+)
<8xMGJU~4Xj#o=M-cbux_?j@W<9qKSi#WsZL#;@)RJ{+O_&{U+0mQphWG0r_8OBLtw6J;+fQ1+Q0VizY({wcGhCDuUkDoOhS-Q7<
lHo30s}IfytlgkU=HGH+MaMx&bmAOoT3woZ=-?DyH9*-(();O0Bm+&J^2<c&oP7=7M47gLWJibpu7lx|k~)PaNT;MM`AJY$)=h??
ma!gW&ZYP>UK~_O!(%PyH8yyA<Jye%C|K)4TE~RG@cFr06e{oH#jHLK0`v4)be8II3BmW09G5d1#wheM0v&=O0j`6BW(&;f4#AB1
SYVxHe081)zM64SxB$TyK2J1~^y<B)Z$Ztc0l@0A-SCq@=A-MzI?1RFDw;V;h+%XBy$~{7P1(SxP>f(^k%aqNq-cFSEVF{j#$Mm+
6j+4RO~|7OW<pBHsl8J0<$_LSVpv2@;0KcYmuemUJA0g7etOCDzB3@a8C80z9gxnPWsm4wCjIE!4deQ#X_!+Q8q{;ji;`ktgmO}t
Njt#<rA8XP-POT~ssum~$JO(BvMw^c@s!=gfI!dhixyhK3~?JvZ3H*u(UasZkfa68aZwXw&38|LR<ZgHGjM*I$MfiLkbWoV0Nya4
zC}Wq|3t<CoB~KNk+E-hBx3K^B;6*SVK#t6sel%mfPr*3RSaxHQes-N(Uovu^(G~sjF=nt(64)~2SKDHxD3g@gVYSo`LA<KQZjy9
sa{YhCasK<dKS@3V*%|Rl4(4oXHNtujneCU8H^o!Pa5)I<;MeTI1GkPI;ZNcw^|8{h}UTJWmrXTgRU-#(G3dLdJ=(OTF;xgIr&lf
XQB>$$dFXD(pgm+r30O@G4bpG+QKGpHW2svm}YIG;QfOQ?bU)kp`zyys@{(OE}|L^I|3mWlm}e<ucY;w%4-Jz$&VyS|4InhV8Kh}
ui1#szUOG;Yh7uZ?KN^%&5M|^gZ`P)GpMJ(PiY^w#{ti6k?pNx8n5uuqMw}`=rtAL-I3%mJoWD|d3t-Hm4;q(gvoSX@DKPBtH>$O
6NbL_W35RI#`PbwsQwKd(-X}`R&&`y1?5zh()ug29JU8H3$9`CL?J<O$d+R*wUw!<N)anvAuvfXJp)d_6f{U+v^ghZ4K1XV!y`p!
8o+ifcT%T0%w~bB)Vj5og`uOvd}H4f0mMI{LBhAhNKn`$_#pYqMRL`LcBWiM9oFiMQ96g$;>!V0zOCH#3L4{*O0!!-HfL;qOG`%L
CjNwjB29GS&CecASqM5<sM3I1k$_8BOjQwoi)WwkCMG>452P5IB`Wm~;>A)Ox(D!OF=8TT<_rSHnrvbexH;%W4KjaZX4tJ7P3my)
vSrG%ym}2nPPT~-d#~@~u-rD|kVj)G=!^xHrNNe<Fcp^)Yp0<2zKm$WOe0$sh?DVWgQ2M=L{>bAV1F2UwZm!Xbb8tUt5VaLnJLap
BhNs#ISAzoLkZlH)FUtj#}L2Vg>VCFDBrw60De!VeJc#@Dcp%g`?nNg5e2b%ef_pB;J-h6a>V>YhLvZ-k*d{ea&srynrLJqerqqG
$Lq_J2A2Y#v|ouIp_ut6<#6+PP?-eM*l!x?&D912XH8<iH1!cH^G};aMD(D5XEpsQ))N_?(`Q=8z5_0LC9plHWAeyC_fK9tp5|?v
@dSZ!7!$dBzs{f@T=XL8#om#X+^)N49|<UA2F525wzvAQNn8O;6-LY-t52(lStox_0t&8qbIw7L4%9Ez_ktz8V?uxKa{k#v<X^A@
*WVd-7FgFc=STXf2By0$1`3IO*i%EulULuxK!uzF_e4C(pzZ(6aEjV;T_*0iy>WWS4@TM>&UtSvYqV&vmH~N6yOq|e$0?mkRX}|<
xJoa3EUaRN_dt0Vl^}wpUkb;-Pkr_+KfD|W=rD0WJ94zxY~u44ra)JnN&g+(^>2n(ce>;ofj&||!bLq3ii2LfDG~Nph~$CRs*~tZ
$2;1RKe;~-dqJ5u@Ps!@Q*WGrUqH;aTT<LmPldOnA3Trx)uQ+Sd7v1K{;0)zBH0HK27t(Va-*$uen<D3<)s8B(0CtYUYdFMNKaJ>
F*e{2j1?(Eq{J9ToO$PV_7(kDNU7w@IL4nXsgp54)GXAF51FEYP(_O5-lsvn+z)_!Q|AqzYYYJRQkz`ZCgIf4H>47$4~=KdpN<s#
LDK4gAvjUgjQ<E);Y7~@(c*w7(9j)UD{HY283491Y%Rh8fcU~m<EGXWa_%r6VudOZW4hgIz>?+HR`P`Wx>R>_yD$R}>riw(LzT{{
Zx<Y$R2_8xbsKkcING68O7tDJn>KJJXuKNa^wke9?toGJzkPG;zG~o3GRm~#)pgxrT*hl)zlw2NA{x&?LaW17Xn~?%xTs~c9%<5%
B~4o^n;I#cfLgUcrYfA|cXKpOBEs#Ai&KrPv8kT+U?ISSYzK{oVQ@10Z%#$FL~uuCP~RiIuIVq>8J*u^2LiEh+&3wCT`MpSN;hr-
;@flPUXNF?aFn$H5Koq%b917#(&AnOcW%_`40v?Dg{M7>5?ucZZeJEgU^#M;|MP@A94au};cS<g&GJ&JRU(pRAqSVL_zjDRwV>&W
)`5hIzD?CjwqXXSOnQPnpWto{w5dkLnnV2Td%fAl2W+nv!zi)mmP0hp_?5;D{JKl|qAe`qBcWkylCvCYu0i6(k(yeaSvEPg9)czl
2AF%&LYgx~TT?k0G0_;rq3euTJ>7C)m>W@MO4_$n$*8=$KE`r96V|Ry1qHNTdv{KsHK=&Ti_F%o*n0D-@xL_P@CrN0A+O(Z_N^SG
<&9@SCDS&kPczYIHic<o&m*FpEpgoL0l=KaF&k-$%()0s&ZEf0s<u+aRf|{+8r5UqYqQKqo|W~Ub^S8OeA?oO+XUb+G{iiS^h!Fl
h%rFK0oD3!Dy42f#i-*c>8^e8y95LCwsed&n`x@Fse$BTvo2%fOpsy+aGOzah~tm3RK(pB(xLqvx)(R%=a#!v!!p3Ta+TS?LRGv=
W+UYFs7sWG6?jD`o<vbD3*@}ad-q0e>yT&EivkAh=5r|jdvs@z^gFai2nV2kh_;S1-7pj9BcDUN2vVaNj=5U0FzfJUK)WSh`k>6+
$;``=g22skjOQ-0Pg#}bf*o~&gTH)9G^M_oQa%CYs0%eN#FfkAC2G*9nffc9!B&iTL9qxMw=Fm+zk-0Ic50_9?PIQp(pl=E#@F6D
K59SvaW-Z^@-x`@K>7={0GocoSh*G86n3Us3nAxuXlVipl>99-GXEwsjhV3D!S0?N3KNDU+S?u1p{M)ahvoKj8Yh1razHW)vQO#>
JzYJ4ZUM%rA>Embc)hQ=_<m~?QsAQ|0mh`ktUPym0R-Cdhn_^*xb4n41$vUhv~XUihn6<P0f&O+s*FYPtxiFS5pZ%O6!YlZ*$+r(
vCxS|#1%LLxQm3bUaCzwR{S?c`B343yiWQHcg87wsCn>-tJ#i1)b{t(OjXIK(t1+-1wM+pj-ajg3mW_6X%g~x+|!}e6O-)(qVvN5
^+-+DSl?1D^be>Tr{uHUSOPM=cf;>zY=$WThPx6L0scAFIJv*KsB-H<T1#*4h9!Zwcm!CLrieRj4C%DQN62OhS!PfWa3-%)_k%NL
6!^aEn4xub9IjbP2Pi4YOa8*a^&Z)r7PWOriiH%-+2#R~1g`_er!136?CgA2Q(qy@t6kViaW!U)$|d~~SF0Z;mo+RH<;)V}!@N>s
Tu8|6Xhs>erVa^Y10buL>k0USco=vmz$WmDjhv?fD?K|5ggeWOVg}h{V`#8+hmFst5JMe9D-BT~q(Mu5BUy>Rh9|vJh9elPFdL{?
>-?HaC_%62jJ$V>rgUHB7KtFHq;!PO3K7D<pa1Sga4R@(#ISgdizr4jb`U{c-E7<d$15F_>tUFf7aj=ZByuF%J@z6hX>=P_MSyGf
Ml(HqQcZFq=rpELWuh)$x1KizsjJO*T{#m6X@3Z4R_z?cI8;~EWv*uLm!fF4PZXA-5fI=jbZ-N)h8h<}cB+V`^}3BB#2A1RX69SV
lWtQ_#}ZH`xUt?M!TgO=UO%-JzO}fHO8Z{ZxhvhEZvIR~Vxyg>kCfHdwls9!bhi6EVwKfmM?_?9t9AB)iyP7k-85~<EfePE6uyUI
1ItsENl^gj_$B3@V-KA6EZPLB_ZdpV{C3+Tq%fjme~!VJf?#cey?Lmhv5-~d!D3NH0~GYiPOjANad1*GY^;G3SM641X<Zn6XocS@
g*{u*ngz(RKUS7V62T9^^zBba(NsGq5t@X>pNsOsx3@$ANJ!~MZRqX;bw{r2^BBDb0N*D<r?-isq))rreX|FkUcgO%QfA&8o(n3b
YeiP=;=jql&|O)4{g5W(=?R<#ij2`E_p=~HpEMA>hc5P25#}oin5}OUW=GQAB1k`rLF)d0=28XQ{!_V~>ij(i9Om4MWfLfthfx)x
yYy-OuOT2EGSfz8f?p%eL4=1E7%*0^-_xV`hpDUcJ49^&*9><lN#qNUPWb456?3%3LN&g7bA>p@<@Zd(x1SO6S2FyH7OoW<xsIp-
jnQ_gx>M-{U$0|Zl$8=Tsb+K6-q_Z^Ui|pe*47a4-{x1+H3Tm1o!QMZqVREU{onrOYbo&iOMdD=u&7Fo0jZfn2N+$IaHTZHYAX?l
QT3lcfHn<UtDFS$R*0c1wks?04p=vUF}`NAu14+c&wcbE9e0S8cx;zqDKdmcIBD?uS~eB#PuynU?bhCrJ6q)Nw7y!BfOR8c!2q7D
t=+Wc7vqsN^?h$2Bctqv(}5~i|3M%f{q!G-7o)AiJpS?74WvB{FlrTlyJ{APh)EhTGADmDS+FpCybK{e<40}4Qok~u(Oh}Ea0$CT
yBL@AS_F(5O)>i_h$u}UY=cK}3GcK}u#wk>8zg+U5!IXu^v=V2QwcMOCA&NR60fh6wn*>D)OUwBM7gf2?;4w%f$>*NJNI_RXY_-g
*zea3%T?#`?V_m8cxkskNnTIy^oOz7ldTpBlnr;yfOq5?bB(kgg;t=G+CsB{zOUeu31Br4JLz2s#evLYxA48zQpq)n<QX~r#_l+n
4GKx`j(}_rlQ+iv_ZZ==TIRz!s6iIjTb^R(qc`{8quW)vt8;cse`ZAoPWAdW)Y07H)Yz%9JGNvS-Y=2m7-HN%KkHV7Nn)qfM3K(D
vHEpnD<~@8*^>gohcaAyD^r8NqPMnEI3@rV%t@_z=HpJlv+dFklQ@e0bmS&=IS+P5@<nm$Z*<-PJVpp9M&RPo6&=M*8>fU--Qd|x
GD}sE(&m|Lv!5az;83puJL;~!>B6{Zuk&48YEVo;V|>5Kl~1dp-vMAHw&o&W><9qag>seUm`7JDx=FGM5YZDXpbqyC0}3x38-tSR
FyW7+=356sdDae@p%I?@V%?4bzx<|Ss_cTRj#u%Fc8NcEkNHb9VHpI}2Ydo?ZouF9@aZF^J<Pifyo)E7%}}E`ZO*{Iy*-;wSqS2z
ui<%2<SlGN^jqc;w*lpaGe&sZ;@tE?ga_!>I)83t%eW%7pjs30SR=i5a4dW@{sT~5c`934mQBOQ(kOkPjvQL7f!@F1!}za0Bmdum
!^_(}_fR6W4(>h}FQ<-PmmjLf4R&Fq$H14sj4NfOcD9ak*f$<2$tGXZ2H&cpv10`NcKI$ymVxP5e32T33946*o$ksi+Yu@J9tuF^
{m-3hY$$<9`aGvDLT3wAvf$cOU0Ox^Ib$%ZTd%+>1}?IKu<}j7gVwHZM?w$mxKob}w5z@CxZx6m#rxCRX_|#?P^^oj)Yc;ZkRk)~
46ImHFwldAtL3ff<!?yU+Ng2L&_|kl>Z+1Oa7kws$`Pe}P&qgLZFt0XUd1-eHfJ6V(nB$wL=v<>*4p#wq(Vnz@kzC1KosypUK?i@
Eo(^H!KwP0<J9;UWlcXh7$xn|7KqDRj_;@cPC`sjT7^)iZH{aVoj#`|3hB!0a=9XdVTF*@(-!B6ou!v$p!PE&s7$sBYK!1tgX>F}
)}LS29Pk3zb<crFnT&usShQfZVw3yahY5qgV`Tf63?m>X7#=|2;mEj<Q2ap`(yb4B(Wy2tf`bw@Sq?t;t46McI!a_jw5L>F8R6Xm
C);$`_!omocY(zU1021ZN~Dgz;{kT00LTV?R~2@AORBMqo4I)9-7W-<aUKVU6Ddu(Yz%n_%h!08br%*ksq+5TEFue+xD^VZeLP5)
VF3aU-}UcSmV}o1xPH$VIcp1Io#QSu9U$Q~tckveSv&|z)nGF*SrkDO!07ak(W}*;UR3ZFRPWHo>~gw(-gKxA@i)48r*r~(OqWKp
vF=oaHC$XY2t<!Ll@K~X0jhzk<^gh_mu-bz;1timhuvgocZ@dQ%jptiB-Wi^e9i9DNmOZ3#)jIo(uw8rN<lIJl<m=s#1&h{ly7+S
)Q7yw&7;CURBbbYmosQ>u%=(`@3{%6bFrV2p@AkbwZJU-&jQrrc;@2+3m}iCJ(Ps);E8npLooC%E6U(-mGG%eL+>44q6miNFr(V5
u>gJFEdZq<SS7X>Ez+9LyOBcrVxTqWs|e#&RU1m%5C#YseJu=~TkO&yb}o4sF5(Q3aOLsS>Or``#tjF%6VOAo0%&YU@p)U;*%h7a
3Ar3_*8g(6FBfW$ujgq1L<~Z8^gE2e(z3EN*Q~yG?NakmQ1wzjy90c81@tk_wQcy;2j}e{fT$G^;ZEgUYdSh=f3~E3=wT{i$1Db6
Sv=pXUH0ZcrJ@olRJ#2qNEJ>O|6w!O^ajhPhZMyt<k>?`g|;JSPR}p~*^M={Xz}i5iX<>sKMzf~U@|Vcbe2=~d6(eFUn{7xp-KBx
=NEM==tNI@#^RgnA*FvRj0iFJTckt~&s`0w7uwgQ(NEygr{`on6dy$QE`r@du&x!$7XfJ$|C*&c6i_~ba0@l@v0ps!phG=)f+*?P
U~N#S*(8P@FuBFtO79eY1({NYjn9@x^Z8n;>^e%;%ss;SYyv-nN`QIQmAg6^SaMJn8a%3|B-Ym?oo|gP)YUs;Zod4%4m&P53D`@e
@9KSCA1X8m;sFSi%m%pYs&w!qJE5Plv~@KyUu!uy=*)n_0KBeB!+DJ8bmApu!L?xX6U;3BAk0`|&)+M4$ec12oFb7MOXqtmy&?TE
jiL;P+z2yFt}nT8>Ch+n9Gu2uA-z?WYut4hTd#=!aapePN4{@_VhMW*ZmEjswv39-L!!jf$rPFSbM|^YtwcAqnu2t*U+~tl+@hMP
IhKmcbJ%lOLelRA{cZw4xImR1T^<toX{O;Hed%yL`u1JIUnr%KFh&yrRwbBTO4>Im6+u(>2*qan#pob64saum#sx}|Xw9~+Ca-!x
nKf6o*!iG|+66FO8IZjo0uTNQ?>DDl!fI|-zwzjoVz@&$K?3?c2?DH{>5>N7D~pni8t88?A#|M?&v-Q^UkPrP=wFwuOn5Af7OHL4
WmsyUx0qfydj~AElp5fmW~h~jm_Zf0FiwQOun`CD8mdZ}o=1v6U9`{Vp3{D-d(|HdC)5<SULYe#)!4R1H;dFeXe6_(+umVpm2qxj
7%N&?>9h!}Esu)SIl*r4<rfkNspTDf$V_?YDaq~glHS`eOAxzR?r89WYBVs2s=I@f*Zv-WAQ&D=@I$~FbDPznq6ZE-I$8EF{g_aI
HCqO!2r7?bO1x=7nrfM6p<TZmadJ77@`WT$B@R-nYl?H0eD~HX0H_?*>>;qS5-}78g|rBtgi;SB6Tv&tA4jO8f!_=s+8;*KWtgMi
cyOIFc8{$@d+aVgSKV(-map84lwTde$IB#=Y2Us24nui0rHk2cR?~Ien={>{5Hws=w0>LSbfPhB-5b+XeNrxKy;zm<JOglZwg#f1
e;}INRI+6vA;-_k-UcRRG9Cr@+Bn;uD7+#gYahH!#!*t)!t0N93^!x+(HYpupPo5O8Z>YE$id*#L{HQMwG!71k<TW^#6%__*SIe7
)RszYlZ^OGvN!=ecSeV{#(Y14_*TF1dr~SFQ}nP7JXNZ8YO)=D=_(EpFT`N~8tfKFLE`?p`1B>fo=YlR{3uoLBY#%$sFvoaCbLGT
y9svz1fEc7hF{}I)491DK9*$mR<zSv7{(2Z8zPwrMR&cydOZ$K<iK^rF9;7liJ6&jsfxyf6Tm23_D>Hbi5p$TjOp^H#B&&6^TO0y
XtA`ZeU$i+@_XXqmhe_Oe|j6*A`Uq*lHJ#==QN)`6f#^CC%Fap5k9)+Nfqe24%lgc^dC!2a$I={zt4k&v02;}C|2IoJwd+YT5`WR
Q0O}*bQNo{s9Fit37taF7L{mjFTE7sIBh&q+o?@8cJnn&OH?XS*{dK?PtIOu=>G9i?mt?FK*6-Jt<k8ZVW3;~P!e7RbQZv1L{yrZ
Sr+8{9;jloxrHqDoSLn$x%S#2vyga*O25=JM)&fU#zR%W2^z|IwlfU_*B4kG1P)pFLw^67*fa-f=<_#1GoWkru%6egrlW24cxarN
n&}JfkS_DsCVZ=-2D&<2rHKe81Hn;a({Apn{aqZ4hCtnpbjq^-*rxe!C_iAa15HZEYrfRzFLh|Cc|G05AK<aK6LjX1|IAagR-V#_
#HE1Dlia!jQ+Q8W;uUwIQ`4<~MTTDZ&}JTw`kUU3M!9*_T%ukThNJZ~pR=SWAR)M4Ja%Qtj=3p1!EcXbICn?sV>#cnN}zF-;3$WO
Cfxy7glsFmyh5Os9gMs~1H++njIfmqpaOU(f2f@5ZBRM$N`$Hhx=3sSbJ)R$bw1@x>*HIv&scb7P3BXg0uBJE<oRGk>2*p+X^Vq3
B@rs`?lOe`EDT(TgoyIt<Ojd;`uwfoz??blJ>A~vz7h*@N(ewJN9sxY;1yejN_jqw$F+#mp8FLlf`xkj)GNbJ85963`>g(Jm+M;n
KV#qJIT~k%^nveghX5IzYfPNqmInr=K))5fOVh?)rvb84#fyZnNos>zv{^eK4)Z3UZdFkD4@C(;g%OB$GA9^li#~gLu+X0zbDeJj
M7k{Om{<;OYu5FbxQ^3tMh4_|BZZw=?WWgnk$C^jFte}xTL%tJ{&V)o?vv{cQFAy|SBKn%LIcnx>20Yh4Yt_+ewC8iZ~24O-h*8f
W};qb5NbT26wc%v#Zd}Z-;q4;NnXD=S*8RiUa!?CaHqRFMB6^|R<=|(%zgfllkzI;OstxE=lpH#DNYG>7kQAOe5*0(^<1J6xZ=}e
N*EP2(8h9q%G_;+lM>2Cr9Kp#5>AOl?osoPEdUJuTTQqx&L;=$VZT0$x4I7i>(8F`eD;+4{RSPM@4Te>8q$3PjP^8PXn;gS_h@&P
^-D1)4QNiRcTmAIJ0)$tOLUy!SSA+tijk~0D#i7ci9faTACF4ebK`an4SriCo!;^J7DBodaLQ(hgD!Ok%&RTxw3cbP6dYKoQUY>1
dTOMdt&dL6a-#wU$rJBmhwDVRLr80?y&l!JR*^Wg(X}tdmgyv7YwxS-DIFat35w6=^=cDZS7*#N0w)|`E)1|5wz1F!gONiuE?2V<
J=xT3In`pn`2FQ61pnE9*5$NgjMwLc{lGFMxfe2orVp&S>gCL^N2(fQunB^pnmr;IoiVq5$+E<cNPblaQ*xA}HYJC`GVB4t1>UpN
wslp}GwLVcJmFi&qmkA7tMCk3Tl*y-FmA%xosvW(hA-#vpSb2Du<1tjn@JTr+wDi>O>wg}u_<cbmk|e)%M7F>&<kb$aW)x|ohg{`
n}>TA-6J(`ZgQsE@FibIY_@m94mp>N_3J^zszx#4<#&$fbvrjybhcIp@JOw1PgJM5JJeKsGe2p}B;=3M#^*1pv^@yZwIJ;IP0bHI
YbW<-f)eID!~e}3IU-DynJ+8_i9J&aqoV!AOtDhBoQBp+rL|Kst3;hec(i)nH8!Ihw296uu!#`xRp)i=iVMBlT^-^QN>sWDa2_(k
;E-bwoXVatjD-m~p+KW!nO$w2RIda8b&;eGiqH%g)TbOWXwIFSr?%PjDXMM^scHelJ$Px9o5sr%QU8mS%7U<0?8R*U)1Jv3r_`Rr
>C{ud^b=++#6%93b+DV51Bxs6*nnr;R<1DPV&sicP6-c~@M4CEbFAwV9N({S|1fN$8&PSEuV@|lDZ>Mh`+xVmUAAX&=@Eo_L^0P+
HZNqELQfoWDNCWR0wBq80av58Ome*%N=?3}_kcp5;Hav1z9gnWkk$>@kn}En{!@x=ySBsu151)@`~~{UFPfG;)}hm!WMc#ChS?cR
KWLuB5CgO@W&LMv)+efzCEL8NnP_qK3VQ4L!nb_br1!9V-%qVcmNd8ALUXII(t13+=ZaJ%!-?56it5hfdUMb<b|pQx0hUo!D2q--
4=c(TEuja=oIyvFhbMuVkgCQgh}F6yF2Z+NNnBrT^-2uyOJKkCa*bDt6~iq;C`Zm+7b+sekQ?^G-eTMek|U^|x1-s}Yd!;dtRxN1
ad&CB_=b8Qo^;{gVPYV*%_(K`!SIxZU#;1=|LGkOwn8OjG-(G;T8>Bim!ncB)sg%zjnCa(jloySi3LP+yqIDLtR$_FNFgg5gkqwu
*A;9!`G7C#HmITDK#co`-$u=M_OwcINEY&ht2pS3QcbkOyf`L0$`?tFW0_P}OkM{Mc4WJviYvmlher#k1q}P&X--!e=#*kGJg#-I
Gv-c>nU<I`?u!tNOYQoQH{bsjQp_h0>>qB-G*$)<e%X{$@x3n+Lfl2KT_wLmdfp<{_cc5rrqyu+t*6eQTn`{j>CEk+8Thy9caOfZ
NMz^mFJUUUOmn7Hqw?&h2+Q|2P9IV{0ei1YkZW_uEDe;s^o9`c(G;XwEKJXtfD*;N^gS<7Kv4&?ic(YGGq0>?0|D@>EtrKJquVXh
BHn3Ay{fBms?b=8oE9FwTBsI*S)h_CT$ki7d=FOSVlbc`rS1PA*#uu>R+a9bp+9CMqTGXr&8t=4xFAPXAfN4i)lS9Aw^>u*0%2Rp
F2cCCuxm*H&Tv5yJCcJj<?)w6c?VvJsX?tZbx@0s!0eI(Xut^pW~)=%{LV9B45o#2H!_&RfX@!$*>={@u*9dxgSO|b-BIfRHKzt+
*Cc+jJF4D-v^A`T-~9BvhtZ<x5Ifa|yp0#T8n7%PFyzm~+HCdM3~utj11Oc%WEuoQYyY?^EPPcP%%PO_9zN>|tIdIW1&jgsna>hx
w#H_}@XUITo26AE!dfq8a{m*ktSZmg)?b+ZxXn0nru-~YOu8J1u%CmEm9s-*qjv7it9W=Yk+@sX$gg!N;)TP$g*5Fti6LT#CORY?
zqrywRaPJ@jIv8nIpWvKMSgYk@^Z>D(A9^>zI0L8j6|@!E3PF24}p8i6qw`kOLQc`sJcZxCZh`Yv~jswv&^~YiE2U*|1f=KSLqH$
7ne_$m#(j^6SDY>{219?MJg|fVXp)z#cmc)6*jr$k6L(mj7t6296#XYRT6x`x^?$yFj&|<Nz0=4`ak)xSg=xYB0;*N<6^B2Oq`JJ
mRLRxB!8wL1NSdM#{-9uq;%t_AHw0D<iLG!L!%zzU57`@w|w+&n=4Xcc1qC|&iC2?7N=okRI@Sw;tT6gxow=4FsaPuvDAB&nmar~
7+Zcv*Bt&-l<Usy&bO5Eq=EIbQr*fMVF}G%zwMAnMg^*V<k8_9OvcAzjQRxM$l2cPfz*$cKk*?-G$Uy<4PX;gDkI+uJ-6rdscR5^
Ot(D^{|{Ze+%`wSrNBf{h94;T{5TFQuW_qZ`uyX<ezvONpKwdV;<ux|dnssxGA6@_+@<Nb>|u<UW?YojMb(=C`&!e;N?|Es%Wk?Q
{4{c|fOD8wdNH_G>4@o0P)m#GyiWD#+?xO{uQA-DXt~Qv#K_z~e*`u`fI7DrnYdXf#2ugMb#px~jX20+ZRycRDqMQ8-U(QUc>_|I
X%!mM;}6!HQ>vD6mzvXfo7yZ)Nw}bs+O=u`)<C9L-JE8R-cF};+>TC)z4vxlqT-|vG3wpnY<caLzi7GVT2Tdx=^UHby#Bj=G!n;~
sy{(v&LlZ*31@=P*Gp3O#F5$*kq1JzOzI~n9Y|IsH^sYc*!QHBnq2Ly9~vgzlZI0lKXSP35uFk)h?IK2-q!ay0rek4t3RM;OYz?4
CLv%Z6rT78?$hP9o@i{2H|g4VPiFrp9)#kX_3`pzFiH>`*5F>Z{InGki~<EG>i%g}f&K!ljqVB#@xQn00OE@A2*2*6kaEe>?VIru
ElztYBc4C;{k2ki8|alFe@{<s#`8DWwTcR#kfB|b(|2*39D3mF0lT88lE@-idg|NJDA<7Fbv73Y!vYx;l3`2HjmE4)8l(2iLd1Xd
u9*NO$Dx@OM#&fiY42MgQvJ)GO_B65K?EXgdasHW6bx^TB>!8~QOI=Cdi!nDzx!;u1-WBentZ$9>#ybNpN<bF>~KM&YO@K??wVx4
`KA)e0LH^oli?F_0!-+)oSMT~&9^+x1r`hCT2_VqzO~u^>`objij1chQc5G&tM~01N;@0zkC8XMeEjeRx-6k|jA!RBqPu`1o)kjC
VN}`sVFW8&XRq)lz;ENg4i4x00>gGEL+-!Xy3>B{z1$pU;z_cwbHZT`87w?lWu0r$)$t%Ze=MU<nLt8&PBmAkoucN_U7z#DZTS=o
jbBE~aAXY8?n-B@7qsMk6nv9-uw^|DN}7i7b~K`%rJG|i%qqTM@KCWX63J$9i*%Es9ffu0dxc6>5<Oe^s!cB&&r_OU9zXVDIKtDZ
7hXC{bDLZ7)-;pst@O@k9^H*d9CQpK+1-+YyW^Qc+lyJ19<<4naF`Qp;O=#hUhZBAH?xfNL%Clc>d0V`C^wpeWE-$vdM&Np!G*7H
^nanp<RMj6#8~$tuQu7KEZ>nV{hPn<omOEM?3gT?&dF-n#|+#=5~BJj*Rzsvpw{!&J4d(cZ&k6N<Xq^w@G3wgJ)7WubRzsK{uc-C
7?(mY`t}6HNSsOA5q~T3M$)~Sbv=v-L<tL9Gu(={3&G&}{WBD%U9cum`*C8RiI{v4M8cI9fIA~26F9$$9>c}5Dkm5$4u30Ys{IB@
8j+2JeEWp*uTe%08`&66{BG$RTN>c??TB--1<uoC%@6fw|FXV?9jhvq0j|{|mLz=tod~8%HBM9<gC_7+F-0Ec5GxErV7B~oM`|4p
P0%)${xhS+Jgj8`>2$)0ki?jUhYzkTV)4;`yN`IA*vx*ufvtT&0|Ea4Oes6%bxcoA$-=8#LNFPeDkm4nH4&9XU7=?5J@D#yXi#3f
$uTn0ICALt&qQa-@-iK%r9^`;Y6K9_KhFx(G>MA8LX@C*(OR+wb1F?2(E=16iMZweO>mG?Nc>Nq`0mb&T5aI}QkW9d!us4J(MFn3
4}IK+ds<n%jw;jAHk3Wrnf1x-ZKMt>yGZs4wmJaBTV!FD6i|2FusWN5$226TP2FirXazLRj_s*-o@J40iij|;c9_F|4z+Q4A>8GA
wV$Uv{<6G&A^3di>Wo?gU<=HL{F&>pT0y!wK{mE~eFO}F_>dFa$HlmdXzRzC(QEMn2Je;E(B%x(OO`yvz(Wz8s5LG!+ti$9X$m$8
oTcySY<gY76f1Un^0E#L%fvO8Wpc=b=aE?gkEn?+<8uaLtmsM~H_08k6HkjuCRQv8_Dg&zw%QrY68Xp`g))vYeOZwY>)@{+Nk}#C
Z}>hMiLu(is;osfG%m#n{pycOsYkkq0{fD_FjC`*l0Tb`EklV2WZPinIc!z!G4VWJ@lFR$`p6rmn%Zzt;1tej3)2<Qix#RFOdWzx
TEC`YZDL3tOPql|U&J5C$-%=JrtJ4!&q87FF3RREJ}}x`Q{Z=%|I4&l(*jgokfUPcP4aBJ+Qxw`4nk&obG+SOrvF*=Vo64Ec(m~_
NvW#8GGVtVw}>7G2Weo~k$cSn*CmDGZx`Ive^IPNMuSi_RXJbGFiY^lMI!&SK>w@f(V^q+sd4r+5)K?2c;?RPn{gsqS(DD)wNvpJ
Ea?id7QmFh|BC@wfujo<MFk5%#+x(3CaHLUs8hek+0}4h&1*1~U+~&$8XICdk8Yrl7Ur=+?L{k;IAAd9sy#jd1ares2;&M?C4Cg)
{?$k0P!l#1TKTJuGSF@Xe1fGcwjM3aGu7^6--4^f%Gu`7>8}xQKsRePjp3t<*FJzxN*g<Ml*=n~I{%rmmlp_*`l-{>gW1{lp_;a(
%&W&KgXB3jd&M85;&hC3c~&6Nx*TqK!-@#~8Mjuut-4^YIfHtgkFwLIIQ}G*Be<mmWKR?Q-bZsNfq01Hj=v{wX0&ARlHH=h6qgfe
C&|D}Y%RASR>Ep%jA5yHKM?%6ZRr44&N-}><v6C9T+Y3Fns<&Ga+bk~=DR{Zqmm48a?7>?#F#MKFc0w}H}!VE-!-=EN#&#NyQ(3L
3|YyTr$POPDUo6$j`eM6Zl^AR>%L$HWWq+`<BUp_oxc6grpoi;t;ABMMSuQ>)_7ELm5vdCad_G>jvLNmPatgz+{9?t{W(;1i`*C%
EhoV9Sc@y`2!!dhO`gp>AaJN|pmuAj?MveR9Pf|vgA2Cw_+9#J&+Re`IPe`@eqT=7YwHxHdaTd8I<iePV#jnIsDI-Z?WT&!p+$V(
&>jWUNP1f=G&NI_W`JgW!BD%A`|x?0H$!hhG21NgW|4kMZh|3xWHPNKry4$FQ;cEc82YU;lcRS4{W>+YBE>VT+Dw{1BF-?@{%Vry
oil0}_4NzcMlu5mLoI+^zsNA=2FwT%()FxIUg%%{o8xUxvQs8J%bmz8;{WuhZ5^>Zxtejf-$R!Ob#`|K_q<GockDm~#!P#Rn?|a7
Xey4cqtarYu?*<aGyfV^<n?P&R0eyrN#AX@31ZT^&|!gc*x}LB`Ij{did51*8J(Tp?zgqT--dtDOacj}o(7nxzdV?bZ#24S`2R}j
NE!BR_Iky~M8kyOk;r$oB?~7|)O<!}P$odnXUNF%EyH=6_p11YGsU08+)`asvzmR1sX-h>9(U9L1muhXTAh7Loa(i0yb`30n<m=P
>SRVH@v(lPt>!^oc53O_Nl3OuCXwQorOEo!D}))0=oN5z2se&{Fe$ixJe4LHvV_oj&>J7wngMN4^fD4%ST8WJOoDN#LeiGE$B=<k
*~t^`B|Y{wKSe8>R+oYEPY0H86I(#q1j#mW0%%0-qnw~d;wM~bcc=M-DRXN35!$$2Z)NayKKE-3rs2rc8W{l*3?3;!ob-$LQrCXS
^^I~5IwAI+tO)9k(4lFbOksLa?t+KeW@THfFY=~B)6z6@Za7+d?GCA|48AsZj2z)7opN?Z@}D(G2RYPp3CPCp$(s?Q9Gm+hB*acA
BgMDbXfQ!V`hfwkDYq~OATEp;+BV_~U}_*HKF98|3Ml3^<|r~hIG12cNU$X_c8FJ+URns6U^MS;^e%`FnW4=2FO9<QIfJ~WQIN!*
n&K)Tk$-&XqJeNBflN%rInQ#0Y;pncQ41DRm~2GIfYP>WnhYqEF^UlzUWw)W)rk{o92ntqY^t4;ko#>vJ&J`Jl_1Yf?R%E}eA>)g
34P_1C>3T39><)E*N2ZvQju^6Z&dg;Ao+)GR4)J^<Y$bZWRvNzcvln7H?XwLP!dD>->Wt~WAl4U&uYJa`uC?-KVixR74I9JQY*1I
#><<iUs^3<l=<cb>ylM6r=XNW;6M{f@p|!z2s2>EW-m8zT+@JsdjuaQ7;qxkIecw^n+NQj1U)-|P*WET@%ao%nTJn^UJD)KdC`4@
tpiRAKCb<@2iv%1fwF}0nzXng8klOW5%qD)VjlVyTKJN9txG!#6`w&t^YCZ;mb|hkv&jv+2=3L8QBApz_v0Xb8?2gO&z$_P8O{z&
=v*=Y%g+^u|2M&{Won60bbKRSBmCtPfc=Ncy-l2+Tz(ucdGYYOCvqxSc=P{Q#1JxQ1t!9aq8vze%oIgtU@@fVmN&DY8AIXymO7($
Hw~~bEPFk_2&wLj;@l@pL4%+OC=~q!)fuT9A}1BD*#sKvuy%q_#UnQRP9K$eu@;!o{nbvkdCg-`+X|`}0WaC+nxu~EBw$`<bm5|q
EeZkeJ5$h0jQi#}`0kJF_UfbI+59E>BO>oU6H~P9Wfx^axM8ZyK1djW4-(Ct{uGE#)QuoSH21R59mA@Y+3tMok>O>E+^xU|vrkd<
C)n-nBl_Qyr*;aDdMxyjMWzx+bl7P^Gxtj<H@4_8kpT0|SYm8H3_t^;Y;&4>jRKy6Ik|ElO*qsJ4}h3S!*&W07Qh{-JmKyw;(9ZQ
e^mhQ2<&583-kIb%~sd1M)11x-^vOrLdg*45!0%Ub-&Vt=sT-X^AD&iSmwKhSl`@fmHDxC6ofWT|7!ah$=UhV%7$0gw5OB=OwLkQ
<ld07PB)ExKmydJmkaSa(aK%eeQ?WYaFP(#&x6lB08BA}Jzg(6FJUJTU&Rp%tllorjDaK=g|`=%v+v#Ev*Ns~7Ug~92f1$7&dJhF
-3@<hfj2?NXTD;U*azJ62DiQ#3?%nC$T;W_m^`W{Q*(=<bB0jAS>c`{Zf2$AsFnY@aRlQXto@p$b*Al}2Qxw5w86kX|MJ;{;GuIA
*jLT^5NvgaE0h}dIE{v7+L>y0^C6;@d;Q&{0KIx%XL=c_sa_<<(^cr~u8FK7Yj?>H<eW2Z(=ap=J;{o)b|2tqJdI9mMjV(^SlNnd
^)I;9KLIFI#~_rn6asJik1s=T0m-F`;WjeODh2riIc_6_tu(hRvcO6ki>WraDvjz-zY&NZS7bV}#l9HoehR?hVO~+fU`(kVaaf9E
>#@)si=MF@3J3G)66m<?cWZ%a8?ytDu)|+J{wrH;Z=d1V7dh1ej{L1}m6#2n73*0Q8yZ^da2PkB)fa>sqh8s=f#$L{9w8#(2k>8#
mS6g>4#-P!YaPTU8zP*ZwNU1SN74jL^Dy7GL<K=bG>gZlkOdr<{DlJvm&p`SVtm4>DvYV|;W3&kNCFNOXH5h2RA1?dX(Z2Q{F-XJ
3oK<IQrXfyukzdI#HDXL8nXqX8*d{Lk%mdqbr)bnh{W8hw=qEu%}#IFDQ2)#vLY+<`jdOr%&cV}^EyuMKq9+2{dhYw%~nEbR*lBF
hRpE2wtLxW5EyhIOKCBTq<3pn4MWeS2=vrv<$nw@xhxQbNsm+sK_mN@v@BfWtGkR>x!d3$685=K(hxK;%LPSvo5stu!g*V+ei4~*
ER^RM-zR&$x?kx7s?u^NiC<YH-5PsoTlvCf_h>+?uA<GPI<u$^6Pmrb!Zk^RBR*|*PEO!I<SlXC4>lnEpg|Hi#|><1bNJf}W5K9^
aMNt9;vUN<|5Aq^Fh@Wb)sf^fD`yo~D42wz*tH-!RniZo=aItn6TCo(xUUEKO9OwwcL~{NP{V#5sXf0F;*vlvVV9;j8$3imR@hRe
klVq?WmBcmIQv?!X1I!7(2MCSDWxt)uTCH=NB-;iUyf*%UMt?M$-l5CLwZ6c+=8>QcyW&`mRqOE$-OU56`6A%Y~IKw$sf9OPQwFB
ae^B$lgs*ul@NlDP{f?D{^M3_^Z=?bFW($z3ZSpBaRui`fxo@$rU??SVjRMV<+xn^s^uGK%V@vCPSXh_$*1G}%??{l==YQi&X0SE
S^crFrTJicZS#o7*D#jZDqJWuX^pxODQ7E5dGWovLq-(1I*=M;4+x@mzf$Jj8Uv@Lqi~FzH3DRV6!&KcClAW<TQ`RC!jdBNy0UJM
M8f^k$r$@s#-xfw)_IY8Gz)}MKxbP6j8=QPhxuiUBylQunJZkTF|c?+uj;aDHIP7Ral_SJ1{<AKlURgYCetre@gxZK8JO602}V<6
J%?3lm6&FewZWF%i?MK-a<2ZP9(|(WR|>XvHm?x~M{7h`2BaOe^W?S9V(sITQ#xqzG4AXg5LE|1#z}L!mx0;o4Hg$OkKn;5oyrbS
qnTz<Ipf8!m+B5rb_Ve=V5K*6QKuyDvzCR(Z?Y8^1<H+NNJ)a?5D+F}D_%YXBI+fSSbjPD2n9|4>iKjHnnvlPmJ~0Q&NZ!70p}5h
{;h}EnatEdo_x>|d`uANmQGG(qY>i^K3CMe$gLD*bYd;6`$H+($DZ5|LN@??A|yFl-w1}**xN1I?pRB@Ja^u=9)5(UDqyNfE~0B2
$bI2RJNeW~47p3(X-*HEm?GXdBbi~8e>1xYTjEvy;At&iE7_^!^pa<sF{J6yFak!d2X5oj3H7D;E+!~$FLvLQ4g~?Cc+xqlC76W5
Fks)E{}8i+bv3}2uqlUa{)9TQkcUJ3))PeM_{H>b=!^fVls#jtb#9DlBY5K<pHWoZpmp{|Paq@gMOBDg?t)WHBBhK$wnihpFoN-`
KQ6WMqBW*Y<4T_ir4a;yF@|dsZ+`c4Hk_<_<k|k}j&i^#aH!FKzDic#d!CaQ<b*lL4GF5J<g^|(CToep1ur|)3y3z>g)(qyDK&HC
n=kY65?RC)5o9SqIKgLg@v*BQ(=^yMK&I9I)sj#7+rnF9RDy#LD%0#)two=OdXXd<bx#S<n)~1AlNOP*#7wlmVutORKSqimcOLB1
YzOh)6NpEm43OH^XkB{p0v>RObI;adW%fi&3qA)0COeRdD>kKing~IZUaQwFy+&xZ6zH!vS;Vmwn2Xz-iEe0ns_qHT&e8+tJ)+r)
NWq~3kw`Fu;hj376jnC&zgVQ-shJv@#$?XjYx_-m`)flW+Bv~}_xlKvVAY0Pj=a^KK{elq-pTS{5HA!-1M~7HF(z?DlE##|wQC;F
pQ4oY{#EEK5fLBwOA8|eN4fkjN;s5J)>sMn4hK9sNZ1J<fJAxtrywg1>lFT7s%Clq^E@g}#Rcx-Yp+f(t|T}u5g>9pf@K*0U)V>b
?BRU9$f8C=5UP4$;=6Vh{A)w9i(WdqYnGjMJc++I&syrsj0$F^oj5GZAzOpn9tIVeXdXch3ahW4ZmVc}&2EKR_7`E&Ws(rwHU>Ob
;KOp*#%C-#Y-DA?0c~?R?^iOONe}aDel)LR@yyt(bq<l?jz3_GmGFIWrwK`s1f<@S18=?6@}TZVjAGa+y9Qw)z3a35gteO*$yRbO
E8rGpaxfsWLQTMQT2{>)eF+NpXz%wsr4&`2nH={9b)Z>nrJ}yjk`u)a!HVgiV<YU!A(lM$u}EC6J$_u-XLA*KBS$)XSts0h>UGOU
_I~iP%U52aE?!X^hui(#7+|Ak;z-&(I5K7^$I6&j!wS%JnB8DDjopdCZ%}y}JjvEY?{tH$R7e1|Yga_Z@%-P3@#-iE?%Y_?4b50Q
P4uB;?T#;ToIcc;xGFNl&i0yU1Y_Q;Gg=e+sxxYrfVZQX!$Kdy40zgZZ3?1b+8G?wfZ`|}l49WR$x5XW?rzHUTk%qJr_>T(c}}34
q89)W?5Uv$z+#iULblqUr^`xI>Vp#+b2tMZ#p2-I#~pJmYk%lx5HSq2G(njBM0a%B^7dVSf<L$Nnu~S($zYpR^U}Zo1%d@LM)Pn3
)c=w?EXcW!W1%i446K$F&w1)Y6pplPInBpeOKAGpJ97=&Iy>L0y74JhO#x#o6SNAvPS)%-W;W-~mRNqtTam(6>Knzu;DDqO%^G{v
Rt%DV9Y6TeRmt#YZ7x;D6HO<9{yevK`>U7jYljU_X(z)g&-!I^sBrpTY_kJ>G9zQ^1s#HWR#`4psew@q?FRl*K=v#wKwJK7JiS~E
OTUp^6=4fDZW5Yc1Qnss2g!U?|KMEsQgt-M|Gz;CIeLW0Wniu3W>7Q&K>*Yh$rN1~3x86l#WaRlL6?;dA+Qg;ZhzsHLk7gv!8udU
6rT$k%oOZErx@a9m{&s5$k*jOr<JRg6(pIlJiy@<%EJGj8e$z-=wp@;*^Bnarn^?!qT^n-&nVZ=JJ29cM4$Icn_AQM;FFuZgN5F+
Ipp~m(%#PPC3@xA430LdIy!cfu?paixME%kPDBvLmUQ#4K!%5FGRwrF9?=lulQ5C*l_~r+ptOS{l@F6AO{)xRf9V$<u1r3E)v!=J
nZACt1MqHdZ$q`DLCBY~?6qknJve<Z;jVlrj_|n9>!Lc{y4kI)g>z!}uy@Kx*We^AGL=!HGm1vk3~3nDE*LwZ^vHgc3{q*%%Cd*j
SmmbvkO}OSffnW;vuCwrsX*<u@u41(s<_GGUch5nncmD!S2mkK1pRA5{i!2wN@L|OSgA$tm&ucF-mXYI%V7xeo#YBTHL6;m6JnyS
NQ-(YI%-pyoLiT3XO?-6A5-XlEXyuDV5NOy)0OQ%-eCknmroCq0&pObtDYvM!{68-b&?8e;ppEp7Q><;&3oRCVI|2lzG6Zm_N~yP
ejL%eWT2;VAyb-F`VT#hDJ5{onc!mIzLiu{9`}P>4o^tpF+U;FCYe~bsP`M2CGSidZH_IK)ruJe=laH;;i5fJ%ZZ)-o(CacfLd)V
V`HHD`)!%X-K}hE4!^K{&8wvT_i!z){g}hYN^1cFfaJAfbG8|JHJrG$@sA{w$WwO2n`(cWkVAp(-Ngx$?gxA@AKL#4nCz#N5W{)B
kF&y{4DrKUTP6^<J-Y+V?4Wy<=|WzQikO>X8Y5$RyBd`ZS5`h7?Ppc5?pA(<>54+=d+%+?7g0w^7#zEo_+d*$F>~9E1|86hTCC$o
KQ00PB_5`dA<&;LX>~s#Ss+_X@_I*<1(h=KpP>+*9w}N6XVt}}kaBzXUx!7>FYX@~tZ&Gb-jo&SVOkr-tP?#`GKmcbSYhji9Zv*|
dih?zd;98gg>Y<%2XWe3gq>1Mp$?nt-d4kCp*@8pS2x0*(UG$SCd8A-okdiHWt<fec`kBYMJu{9bC<6{*QUG3FZ`yaXSaShu}4X2
n<V=KCF1P1ND|hRt<SpKkw%yp%!OeeP%DfH+<*VXSRcs;cw(NAd;-1S+jaQ12}+kM2PB!z`J4k0hNPnp{1P<%(HO$j3*U^JdOJdk
F$KnOj@V0PI$P^2waf%S5aM%Bc4e-sNnNoZATUc_#tUCQd=c%!8=ksq7kEKhlmlTI(&q=N=Dh@tot!S=92Ce)2FUrDmtmPrN37lk
b)7{s4u_eY@oHndy6o8^Jly`jRv}dG<sh$+-LLzBZq3ilLaQOGF<H`Rs<UasIvz4wCT>Hat(WVt>^9@I*`*zoa*GO`7^RAM{N$aL
128~ePM8m1eSWT6DCQA~XisOe%b`lPp-lWLodd<ye15}mP@aA1-ZBk=KrDPkOk{P3MqK|SSMv~0Hc6dU%wJDM(Kj0u*Zz_{=J#7+
C;$N)9q0UkQ(S?MN&QRj=%o3WTeT6VPPtmPN4b!oWm3?k@Np8quJ5*`{%F84d@Rb@F8cj^-X08+f(UW%W4?#CHnXZ;pCd2BHf4b(
?cgunrj7aV{n&yYCNrSA@igO0);w1;0z%q+^<IZC9GfsaDhs-P?j!9ijr9RXU34Q*41#SWs=8cuJFYB_IECJRUcgmyK(`7*xQKG#
yi>EB?K3qWl~KfdYCd6i(a79TKvcvCwyV^byf-e<cN`stBSfTD55fW=@Nn4AKH|z{b987Pk5qe(n!0^*y2ZH+J-~a+Nw$dLibDL0
bof?_C_Jage<KXs<KEC8$Al2R52<Wm$!R$JWBr}JOXj0+TTs6!w+;+x){6Fl&1AYQSz+fKu*C_Z*xypU%xcO_dM_WS=1az##hs~5
^FEDd&-<o%#1kT`e`KQtM0G~^tJ<~I+S2X)%|U^maQYX#gRU0$M_L+68vmh&zU(DNlN{P-y?{tu;idHq)#(Ys%>kO=F#Z{pnAn8Y
88GCrB4A>J6Aue1)!dm`Xc89Bp32Vs7~Ik_O+SrJDJImK+i~x2C)jbH%X=|Gs-w$hepPE600w%=hl+q7r1?s3fq-RG#uW0z%PHKA
Lm^>0_c|<J(O;9hxIJf87VpkbBJic1(H%7*z)rCOUM=e$Ar_gnf)IJHkiU6b`Y>+o>DX)x&gA^%QXrRlcI510pHN?Lv>LJhzU{4=
?B!ytPQKbXHVA%vYI^-v*x~lmF++QFM^{+%UZ}grl{`x5!0Kgcp2SMnUhNLM;j-Z7Kh;*04XI=vsNR79v_aYVq%8{d&itDny5|r!
TU(c90rBaMRczjwio^rP3>E?h2!ioA7u9dPKvlD59n`Bs6#crhz*h<;CcKoOM!orwd{#-}eAvAJ^Um`gf^{UcvyGJ5McM$*+7%U<
93LYNtkb&5K*=udta=WxyWPtm8hK1kfpmVLJ#ZU13nY3h=fRl?9AL0tEBst72XQ4mfg=-`E?$76H1u|7IOLx!=NGowRCyLe+YIAM
_Ee)5djRteLn50%HpL$|RAsHH=X<tg3GN~MC0m{qN$d}S=JpdVc9pjORHY)fmHS<OYahjJzUJkQ#@np&$N+{NCWpQ@NkZ6S=?%tW
m%+huVcLB(v8X$y-EVqDcQUCsJrD*sTK-QH+xZL{gnrW67~EVo+pg}l`<O-d7a}!U7Pt$>5Nrf>{jh?2-J(jkU|`k}207G;A`9`G
m&7EA(7k3C>!gUZsNF0bo}EBdWNiQ7&5r?aBuE_CUuivn`KoE-s5Oc_(<y8hdADX*BZ_sJWCK@=l{21_9$!vN_g2o%FP9d+wH2~P
L#GzWCVgB@4*a@Z=;4J5)^8Z%xin{8{NE(hvDt|;hAPhS<heFOenzXg$S)njPA`6sue}|iSnCZx!zapr3pe{F{-V*MN@cikk2jY*
h)o4n{kkpT7In2e>=edF2NDWg$D9ebSF`I!jOMj}sc~yu=LfjbHt#W5@UNn(ytDVc^t*aAf$$)Y5be$yT9nHeN2pOja$E9C*PUN`
3Z}akQt1C5G?UrRKQW1WyQO*pKgu(bmrV=84I1en6``EN-Q0DZA<K51Y0r)naqHLCQ3ceI)0eTxup&binJK$l-48@ho_+gHqHE74
I|Nh>Uxm1OWq6DQ637tNmOX0q>~y<<Os>bPa#{y<`OsXs!~X*8MA+H_Voi^TLD5(rNYALN0fR4`)U$kBFLQ(+msYaFEIYaDzOmPJ
>@z||r<1oa2DhkBE8|K_8XMVSo=>qU+*F8aL<bApvV78|S-U=Qua<Zuer*3lNF3!J+6+aha-b}dBOH$@UCMYe)RR&k#XucELwkSK
Gg`exh$3-oTq<x6FK%$*^55HL?Ui)MdFL>*q3PmSEN+>M;yWp-l)c3E%wFG@ZlTdjQ{Aw{wV*<i+Lk|ef_eT(hl<s9mFtnH8X{96
U3Es%y`U(PRXlUsMy=m5ZKG;&vOM=5Zmi31D-NJ%)Qc(u`}FYTr(9|~*Qtbp<l6&O!P8nn$27?OJdHU8HHSz6%ZsTInl?C%>F!xn
v!!L=M6am4&eMQs?Jah!Rb3EvaAfR^5Ryx6ZOnF4mJ!D;NZ1bQ`7ilHI>L4sdVTWJ3ZK6(^9nN>gN@d|IN!2(0wU$XhgPInnx(m5
&~UzkabVYR2+M)U{@&#&*#Ql=D`0=(LNS3MQUi`C`$hUwMbXz0WhyW`QKYxx#;#-0lLp*CPGl0M$u_iho$+@Aq*<|5qGqDs-Q^6=
H{N=B#Hl`tZt>msUqWw{UM>&)psA%dQU}BQedO0yI%q>~BB$$AG{RPzT<99|JiP>(w4q67DVD+u$N!FE()9xF#45!6`M@h6@k}4$
KKbVkdbk=qhUD1ClXZnV;yTF4aXRc##JpJN3h>C4?O$X};v6^RdtZW+oe?Sa!&M6BZp$lg(4E}bmY@_6cR5XaDG44|kIybrf)caD
%R4&LYTFXPvQl1pcUTc=!y~G8>(V@J@v)94k=pO^%=qQ;JwE-=909F!(QR<{qNQ9tFY@&rjz^6A9%%kW8vUvp0dxM1;5QLV&p2gB
l>^`V4lTAnB6#m<cbqOQOS`OWre16{lL(XM2|uqHK|Bn%c9m4y?#oQVBLkvICe)rrYeL8{d#ehWR{(CX)U3v@ft4)rH$4ZO8d>m%
j+Uo~lO>M&PrxzD+2?+8L%RzDBKx1CtV$z;q;RU$)V*^(imcA)sjC7ax)usxuqrC~uo3&Me{BBaIWsiZ5Gx{R$>xjMNUL4{Z_f7P
59;-vBC_NMfsA52a}q+{Y~o5BE$;X8#AM8a*)h#qHm3O>x2gaDj4Wco)^FZ~8E#vkKbCg%sb60~>6L2?tjYtnko)+lD*IkkyK;Pc
_4=8M!e}8IR?@lUcx($oxgfW=T@*RX*l7;)7S9${w!I~#O-<8|Sp=9LO?qGXQ*-lLy*Cg~4Q(nZ(GC(4i?rk=73=JKQ=w8_sK~o*
A*lQ^(wx0&M$|%8JH)cmr;L}TX*Y@#iCGXePE?)xxRY;euP5*_U{IY0(Y=$6h|zrteJyBkT7cr8&f!<q7Zi&&5AWFWQc?u!#^rX+
OL}D-?QyI!Af>V=ks)+_ob;tFrHd`Tb@3q;(gKJdf8(f@&ZHVONs7}+PK^Sy0r~C<Wi=8EZ{OMDhxchje@OQL+;9L<T$lx@1u8^z
Rdi$ZoJ7V?I}4KmvMIFUFV=sDw$Nelxv0X{!51p-n}Es;y}gqK?vO=$M4_XYf(qC;haWh58>hW?zV2_XpPU(-0Cn`@SY-vJe%8YG
3o#>!%H^E2nQFfJ2w~4*gEkOS1RRSs<0i>{&szYop@+KYnTvnxp(FZ5#8^G4IUUuj9<Se5ZWQ>HX^??ViF?$*wXF?5KQV?a$C!_s
7ck3*1HAU!#p^{SUycVhAcMLg1YpDqycMa+zHM3L;G+-8>C-z&4^!8f>Bn7T(6G26h)?P0^HU5f_yYZ+TP{D!72Ly0x;q}JM!&VW
i|g)OO~q?33((1a&$`T@@?h-jtOpb0<5S$2-ie)tHs~F5-|%USvFLE!YWe|QFmriCdl*)6*iWrQRKLL$I0A=V2Y_=?ntvz2LirpP
21X1NZkMpz^L#8JA*W8-828vAKIU+_(2dZZ)a91_j7-!gXp#gEkwOl^0hvOFWn#6^wkE&v5|EB!Bxb$C%y>dN)Kp+8!mOi(*wx-n
RcRD=Aj%nOKP$h&Y9#!lIB}Sr-7(08`0U1z5pm@FyGMMh&xbUFQiQG;zgB)4TEMXeq!~?<l$^i2X+`^zStn{hepZ6)0daN!{uBox
yKu@zLtb_8#H5^0Koh3x0~dMg@$hXz=R;TqZq?)lfqwe!hFTf~4$E)5oOyVL1m{@AN378;%LEp6F}EK;dH?@tkw^Qp`|=`3W9Dzb
hH@tMAM`e1%|5pUF#zoccG#AkD9k^$@+yI<f>!e1xeoWNbiQYkhUtJA&Z&w;;kO$c@b0;YOIVb0=p7PK?L|qg9ihCe%H7@05ra;(
0rNTnZI)9@^<};Ijy;U3#Ps@7*mqvVvugtaIkk3<wx$XDAr;O<PUD&N=-++nd=p7ot3lkNbTmMIonkD*pa;HH^=<?`o0gGpa=(n~
UHzts88-b}P^NiNpoB4t`9X{k*F6x{uY!g)-*bYPBQ)An=A6r>olTX#T^-vml`jDj+)9<vTuPM+j^t7c&tvqs%jj_<mWdWi4{Smn
$*wK!l@}vlcv!$!>oU8*x-Vh=(XP~n<he4ev};hmBcF!zZpRv3b`Mr3s(qn3#!eVTP<b+T4XuF@7d*us-;e0MWm$B;8J8<&rIIaU
x%{bFQj+W_J&reWleh7^Zki*KYz8E2?59e@21P6bHgWB_De*^E6~U(5v;loe9s}B)EwX6+K)1DXBA6cJjcUZb-X!qAQypFd?SN)X
X1WuPFaJ?!9?g~)Hyt!Wi6`v{=9?hRi8h5&TDW$K_gQf-xik}HTLAC$5K~q>R0Z2KdvwGw7ZnRA3f!Gh98}^yLU|_K;PBvcg&Yvv
N73FF<$w7=H#BOJ4)-Cl@8Ed|d<4p60Zkhj6W{~Cr%to6w_$9QmN750)++tOVGzJCrQ9l3==J!%x)n+hCm2YW`grOFLt~42Tx-iY
LgntjC-RpkBXTlW4y4p#-Ugt$Uk%|P=Y0}?D19)dSkjb`e{+5tm)3@b2tD5#EB?C7(kfN*<Mo4fut>LtJJxTjG6VR+$~a69thp`b
BvL~KrZ?ZUDc<hUnC7Bt9Rox({_Zc;>tpW`vcFQFUucWi3A)ZLpjG3Z$8DLAFoSuO9DhMr)KQ3Bq@*Fr)XMnNCT<XMp^i`71NE&c
IW)F<_?X`dM}zfUWfd@4=4{e=Hl&vJBh=()bmO%+MZk1|)tc;1lwQVIc#I@Zewr60t_Dm+R_4Bo>^b`>+eVWDAeZy3BeEUsb~kDG
>L|h`>CEllX?EahEhbk9edm4n{Fkv&ZNU?PI-|*MBZc=@rH20%StpfM7}FZEUfkJ8f2D{vVzvm$kBIm9A+NDeUGJfN$H9d>__kfC
Fvej-d^QV9x^TYRQZHZHDAef4!4-WbR}UTuP%aj7&1w7UB~YD7W_CJZ3&d$Giv$9C-%rQGSSC;{A8yXe{ANQI?tSF4I%kV@V0M0=
$5&3&<2pwfD`gLcb7zPu2PtpbbE-2Z;fc;LCSneB5*k9Rc<$oZd0i?mb)}<jYAqV_>dEeofuu1<T!Q(YIPDQ7S;8O&*TDK{AB5BA
GPFMPRuKZymi)}!!?DDDecNL4!Iyb!K7G4<DP>dPgV{1YaH#NZDgQ=vw;M=L1p?A70tJ%bPfT`Zjj`JrYqk9fpDQB=cyx!M8u9t@
f|iNpnZWy5d{Bt14<x_2YyoLrX}0NIg8BN5awV|d8YGTyXM4fsSFiCW+;eRYt=a`dG`N7p;bxbI23An<Vif>NU2G|Gwa)$xf^_F+
1WS`JH_@qf5|8Sz*d^;!ctU>gEZ-LF&wFgZ{wKhKYG<#kHIvveLvvp;D-|^y9vCV(PMP8rspD-!15^U0GXxy|EF<MEs`M_W(VHLm
?1yHC&Fc4Ci3J0Gse2%8!j;ohs3IHa1|YZwzq<dDF;srWm<@tC?#x1HzN=UKM3oLo8+7f3%wj4#6tBbl_13O;jWhtVm2Cq`kN%FD
F^@dQ`I6BPrqgS<Ay%eJZasla(@;;V%yiTX37?zCi)slGIh^}7&OWW#c>OebZssz8(a7?QePGF%4ruS(3@rvK@J@}5Qs@_*o6Maz
;E6jjrtX$0i1=TI_s~z(SbDTj4n8>x?ibOn=I?xX1d?MY84hSCX~ERPO&PLc!26>vbLAhC^0d)jMJXycknGLYaJFr=*Xss_O}=IS
P?x04CJ-Jd6`nJ4#gGrs>k-eV7I@Poh6=O$B~QkOtB6~*KTXi2Q(TV);m_8i(;>E>+miMGK{7OM)L}JSM>VT88EJTN&_(3*n4<nz
1_`7cL0;|UZWE9utKTTKU#thFoz*G>>Dc2KVOs(3waL}YKu9#mj=4BZcts4i=-So(L~ifB4s|_buGW^6{9s6_*rG#707<GZZI|j8
^mGs=kY<xp?wWP4K2)Q=kzhSTJYnbV{EcFSB@yAJg;D~Eyqw@9XpKC+oy?H4`OOXB;~+@1sk3^w`0?Ok(K+VNU?P5AA?d~KYdk=r
8B(X|XDPLZ*TVvy$n^-KOeVm7U~tCXkQHWv`WITtj|KtcnefYYtu})(zbg`YTvADA|ERFme+!vJ=@+pT!jl~RJAQf%*ebae|DGbk
<TJkR2{9i<y!%sK=S3q#8k8NpSDS<z5-x4MgTh@{f?NgcQ<AmgbxkVbXpq1=b~pP=U`zml-Ns-itry5dC{T3pPv971yzJb5NGppF
d5g&ZWOZ}|ut+xn;lp<z*mWCi>cSU;fEz-$Xp<AYhJ)Y6aH3G?XP5YS;sx1o9w|*!xTgW#c;#g+%u`%SV{0=GW!Lq2)9usreCyju
#$gMihaWS8wf0HT1S|FOrwU|1BU5LhU$W7lZ91|RX>ahL5&QHH7j!_!F5Xq<qwI=Z+VreagK$NorNdgN#@aa#lvPk#FjbHfxW6O`
V8py_m7U^X<$AXt!)(C@1H=NJe|UU6pX3!;l`HiD5shp014jH}@+98i+^`VJtz~BwV$!&vr@OiDU<L@fiCbj4#qDUB>GUczpULe%
c#N^R43N)KWo5IAxv<~YW-4FdB2qTs)Rp(&`@-Ymf~u+YELR!h&i}B{pz$aUZQzL<{vCX?6xle7f?5G6Hv(dt4^QZv5PJBxFbmem
wI=w9ilrfvalrIh7q^H<6zIXp9kOE!VNyO;*6ZDy0ue(5q5aZD>5Gg=XfIoO)vocwj%nKTF0<pEl3rrzV&&&X<*rv+0r?ec$RVbz
&HS2v6^$WwV!3G34@f7@Jn&4f0iwhV8qC}j5-Fp!F3Vc|iCZwf@jVbIVw$OC`Ks5=8A$tEH^l7UGtFJ@ae_3Ka6KK_HG}}?RbKH;
Xv{iQVWmJ)HUys`+7CQBe5$(F;~zJyypzxp^=jyCOC`I48IS|l9M`g~dWo*8pd5ij4!WJ*-iiZV>s7-JpA;XOPu$ap-nmQ?RWP&@
ddMHyY1^Dc{gya8#joO98Xg!kJ+9Acl?QHb0Zu@1mv@$@-Hqu)snO7eMg|<8Pju$6a#ym*aw@rY8b8*<=keN!r3dR&^!M4$;9|SY
!yfz8yeD8mw^?_=AI%aX+TJ(ZEy@y?57jbZ*JO_A#dNWO0Iam%wW9Hrrw|4`qYn<whxHBSet_|gVGvbO`n8xktLkO9xQTjMQQ<3$
*Z~{bKx^gY3dtD+OnMA^>Q8BR2VZ_f@)%Ydf!!^NGG7(0uf6jtc@cS(5r&0krsBg71oMxw_r%XdjmJB*Wh7JY*GAxLFvl*!XS8C;
LRRz=V1v=*Nf~AdqVmjQ2-@~YpMpEe{#^fS?jXCS<~IGelgI<VfBPDXTSIbkUE`p|*;#&=LjVk^%AI5>x~w*m)IUK4>@pi^SYz!u
pPGgYbG(}s-n^(xO8>>UdZWJ?&H`<eZBv2`eOvBW%`apE7bQ%wIqydm+Hsm|ih%m7nKohJ71FiKX97O;Ta@G!c_qReUzoe33QY`b
5?K&soMLa_D~5`Ah#=+5tlXAYUyHKu1jAZEHz;rg@HTO($F1nzvfKur5G3`l1b^8}y)=`S)X}qo&s5p_bFpWUB3uZVj+TA<fZziN
3e#lGK=0v-@_8a&i#VyF(?p0vDQwW*GCqB0Lqu5px4{EU%-U|L>Q?BziTnctA8@r6VV4HO$V^cZXLVquu^Yp}kO4}4FsxjQpAKRQ
IXa1vJXF}kSW2#2UiY$ewf+%5xyd3=@3%~s>ETfz1?HvIxR(~;fAHMog9GG;ihmo+SiZV`4e>(kY41w&6I9Pzo&DzI^O!bX>QeL!
M<hn*&|g}T5E_SOJl5aQ;iShNjLO+4f~awEej;Fb96)EY4$Y*>e)}rfEgFM(mli;xKY-M3QP6A!;A7r_8sQD4l0k{*Ce1Wm`$ju6
grf%v1bEX|OpaM7OIos<(qr@b<oe^YX@AkFow8L^m7FljD()sjB=os!8r+s!H$g-K0t~RXB~{3}oQN-=!PEEIJ#g!C*QDb*^}FHX
G%2h94T@QUfl6vMt+8TY1pos=lwEC#TU7ZR<)p9}0QuP5S`~xa?|rI)*YD_zT~rCo9<rVM+QZ`|_vZBZsc3xJP(7}==XDmIwBDq*
4yKCuHx@omES&rq=n2qae}d}r4Sdz;JUG6yCuMiXb`e5e%7mnrlByrq-bA&QX7JM-axZ2ey_)&Xg^GaoA`6W|us(<zVpc{?2IZ(^
Ew_?duIPQecu7GM<dwTJnEn`qMb|sN!S<3c5^HUGO7Q+Q@vs$VS;lZ(^E$Qj-*)BowP;8t^IR7Tbh=G2>?I*lOWDiAoD%AJd{Sd{
QH{8eN+{EzUKcI$YcggigL+{{JqjULlrAb2{bdL^S^9ggda?ffE6ZCZz(lkS+C=+WRj;C1IxM7A!2p=b7_LX!-~?D#&weG0bTE<8
wqC8Ne@xxw+8^%mvpeOl`VY!9<UKTB-7OdGW#yS8p)%RIXmsuT3vytRd_d&&eO5UJEDQlk&o~Du*EV3F$pP>}21TB8RLPSRSJ>@~
#@KXX)!48);6V_Ox%Z{ycxwBwh(<yVMN*d&#&j=dWu5iDJ4Qu@A|>fXg$7~_T$nRu3>ZIx=AnZh>X<M%<q+2jh!{37vMzyM%M8=t
44m(PF%oalJ~p(*Q#i?)iRA)Tmyw^URmC4%8iJjB*>f3BxTQy>ju$uq(~VeY{71u9ADbnvah?W3VP1yBJzflx>xlR~TRQ9Otui0#
Xi_MQxY1Wtkq$M-nIPJuhsCkA{9qUJQtqVMLqT>JRB28wdqqakXJ~5xO!s$cR0#|%9!(-Dxy6Y>DIaFBMiM-+Zrn<GC6osByjX`m
&(%YaGWHQSr}lvL4;WkN$r5K(Yrb$DD~o#^ZWAwUZ?4L;3pm$L`dvl{RXR2`NchrzpO=H9heZ7aUqMBeGsMf)BxD^vkVsq!mibHR
(SF|AEGqP$3xBh#pVr2EOEjrt70AectM#hp?9>t^eRy5f4J0Mr8%(t6aEYy`rauyZs))jt1r|zxtyELfpxZCsR)?^sys%D%&oH2A
MAIOw7d@PpehlJ7IeA{GjSK$spmxykIxs$O*+5#)8O#9sEpw>qE)S248hw6W*1eTo*X~?E6_K~8fom6P1?W~N^0q<<6IFC8-ID-H
58rmTXfq&+ri<Cs|9fl}|J}l}?P;i!N&uD0a?7^-&lZz^!P7)m$BONKKez!#Y_+r`?Ol5em{e`W<GV#XSLT$ekYLt`ogrj2LMV}Z
l)QgOOdr%>t>ibW#+vd77h-Jpgwl^58H35a&el7@0Vg~wi5J~pwZ?wqQ`^_Jwc(=Ij4J2mLJbvNdfRi;Pp4FOz04?CFJOAZsy!M0
KU9+Z8@qgSz-%$O1Mgi~l)!RXGw2vVLM@}29od`QtbsC@$*5+VvKERN8Y(F)cWKdDuRgxe09z{Qo(4qmQptdzLOAq*ei7ftS}UXL
u&WAhtjEHjjKn(>M?EL_H@qYv%y7tXklbfU1vH^b-KdeL@)5U-@m3>0*UqXGCCRElcJMN4dA=+F{1|~~K8CP>y}DR<{{TGM-P{C|
;7ikFE-qtWqVQ~TrG?#=LWcQFa_|8>o$a=z=N1h#gs=fpcW=6XHpd!)LMdaCQeTIL#Ax6Lx}d5-0m<g;y)#ih|KB5STOW~(>`W<0
hc$pW2O0r^rKWj|gUK!XzRg#3r3&IBFozW$Y6oIaX@J03vNabpHdpf#!l_o<F+tKGqQ!So&ZrDqhan8rpbJ+YI-Tw5Mo_K=cA@EL
6+d7#iiO*7#3c5Np(?ZtU<&35<*5~VAcf6~^I^%SThQp<^Q^$Il|^t<^w8`ai_;ZuQ#`0n=CkWH;geoyK@CvJWIJW+yEiQO66r_T
q#HqFA%FH|`QMIz;jdBg0i6)%#zDK=GdLv=UdTh5aKd`Pr!VrQBR59y-p5xRK%l{IpWWnzOi1;dmnj9v^na)r=yq&u9E6#h#Fe(x
x_RN^m7c)UQT{zd7>(YjZX+vOa*6X+cISVub*9Gt!?0%n<*d+4hi~$+v%8d#!M<o$Zr{<XAFO88TE&^dTtvCR0~Ko4k(<jtfqjPl
lR6CMRyY$bV;PEEAEY!%F>$R;w9ThsmZZtxlKf;?eU}QIPTM3^IWWt1D1zRwG@8dNkW4fK8$Ax63$xfU2D%5Nu&s2sv%Xv`fJF+V
&Ln0b633n^(@%x<k^7&d93v*cc4X^)?7cEyV*2S-O$7wDf*uSQGU29E58u>~#ZMkRiXG|apF7h8qOu6|TU`Asu{tk&pOPs2l=osk
V5vhP`KbGIE`apW1x676gWs)A;<rT^qaX#Oz6SA(Oc%_Kzi(8g3iCRJonE+ID7=)L;8<dMm`n&Tlju#$TRB_=3K^q*H<yR1fAD#{
w!@X`Y~+U<5>isNg?KO?hZO&YWqqrR(gyqC0B5(bI0B^5<r-F#i-2X%+NlUazkH_U9{q97?qf5?(s}FC)vKWSxmYPcO37R0o{9fc
1BbETXJ^}aKcf{bsCbY22?r<EFYIfQUqC#n96U=5oMY;6bFBcTE998aJpGMPqmEaS-#iLsif^KDOWSuhUc6HaQDd4$<SEVTGuKG*
yeUGt{7?NxG7+&F-82vtHT=-5j-4Z@?)6{MqeS|Mk;LI}dKih6synKear@<<Y)_(hC{Gj3Wa!|YTlq-(R-F#%f{<pa#|A7<kE^Z-
9R2tI2P#+~ApvKCKZs1K&)Wgw)i^s~`lNpI;G@C{`1m?85CuywKKqtt#r-byA-3Y<%SA=pA_R4?uaU;wi;&)<ZbTlW2I6@FjU-uw
Sa&PGn-0;K^%g%6Z%7Q}iv6=lmyer%(i0Q`3Y7(N&F$Xd5~s1?;Zu~|*w6J~t8vKd+?N@afwR9b_el(O#&8=Cc|vyJ=C5J@Hp`h^
`STqTD~9OFNH`9U)dOMqLg-q|(7(R=tBHu^(0>3Kme~v_yz~d45eQ}OF{cMM0aWKj9{F^Be}}(&Z67ShKt-!}NP;^;+0>H=^#?C!
>k~_Gm>44K;`?<teQqwE`pp=^EnG9&N9d5ZLd@zr5??RCWCv1FfTEzJ20xh(vH@q?ZL>z;f{BB~dT^Dj%>0@s&+u@{8TiuBz?5&>
5FW`MjlXc{RA=mgNugQ1unUNMUSeyy1Y#?4pM>972@S)Y2yY$&n-vZJR;Sf&pGt8nKs(TP&mkKwoXZu@ye(KV{|gDeClUE?yU@9-
G`aiyn5C9j*h%A^9AS+I<`!?K@}mj@ElrYqrn4F(g;>9uRS9`;BiYk+GwcLC)ly!~+;kc^q~bT+tXGP@&WHRo!fVaYtKhP%(-dMv
EZWY*bBo8ICmC8%InIkRQx!lD)8X-1se<kTx<k~^Q>HVjWab^kO^Z!ayD-^-H3nBW<;ih|4}n((ves;1j&5F7^m_NrOA^#9;+0eC
WdHAdK_3a+^H-67CvH4@JB;~>HwcNNtTWN6LyYotzlWuIM5`tqvPSiGrT6dZ_W-_L{CQ5&yrUG04$WQ+Z4At_(<OwLc>kiL1sRQo
0etq*IpQ~ETs1l8N{Y<X8iNarEC7<O3EmK{xst?CcU~MGdt>yw&GqqXDcA`@`tscgruSR`000003p+-H{q({p00H%#2JNdOskd3g
vBYQl0ssI200dcD
"""
def new_results():
    l,r,eta,B,E=fit_cut(TRUNC,11,12)
    require(Q(48937,10**10)<eta*l**3<eta*r**3<Q(48938,10**10))
    require(Q(49047,10**10)<eta<Q(49048,10**10))
    for rows,low,high in [(ROBUST,29979028,29979030),(COMPARED,29977500,29977501)]:
        d=verify(rows)
        require(len(d['V'])==24 and d['stable']==[0])
        R,i,j=radius2(rows,d)
        require(Q(low,10**11)**2<R<Q(high,10**11)**2)
        print('Squared displacement verified for limiting edge',i,j,'between squared ratios',low,high,'in units of 1e-11')
    data=lzma.decompress(base64.b85decode(b''.join(PROOFS.split())),memlimit=128<<20)
    check(len(data)==AFFINE_LENGTH)
    certs=json.loads(data)
    check(len(CASES)==7 and len(certs)==8)
    totals=[0,0]
    for i,rec in enumerate(certs):
        if i<7:
            d=CASES[i]
            k=6-i
            expected=[-1]+list(range(k))+[0]+list(range(k+1,12)) if k else [-1]+list(range(12))
            check(d['parent']==expected)
            box=case(d)
            verify_path_link(rec['a'],box)
        else:
            verify_cut_link(rec['a'],B)
        cnt=replay_ball(rec)
        print("Affine certificate",i,"radius x 10^9",rec['d'],"nodes and matrix leaves",cnt)
        totals=[x+y for x,y in zip(totals,cnt)]
    print("All local tests passed. Total nodes and matrix leaves",totals)
    print("Existence at thirteen remains open.")

def radial_proof():
    """Exact upper dynamic program for a rotational obstruction. Standard library only.
    K/L bounds the factor between the circle and the concentric circumscribed regular polygon.
    Angles on each quadrant are encoded by integer rays (sin,cos) up to a common factor.
    """
    from math import isqrt
    from fractions import Fraction
    def ceil(a,b):return -((-a)//b)
    def pi_below():
        def atan(k,n):
            return sum((Fraction((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(n)),Fraction(0))
        return 16*atan(5,8)-4*atan(239,3)
    def coef(k,L):
        h=10**14
        if k==3:t=Fraction(isqrt(3*h*h)+1,h)
        elif k==4:t=Fraction(1)
        elif k==5:t=Fraction(isqrt(5*h*h-2*h*isqrt(5*h*h))+1,h)
        elif k==6:t=Fraction(h,isqrt(3*h*h))
        else:raise ValueError(k)
        x=k*t*L/pi_below()
        return ceil(x.numerator,x.denominator)
    def prove(k,d,m,L=10**11,target=0):
        K=coef(k,L) if k else target
        require(L<=K<=4*L and m>0 and d>0)
        M=2*m; n=4*m
        rays=[(i,m) for i in range(m)]+[(m,m-i) for i in range(m)]
        rays+=[(v,-u) for u,v in rays]+[(0,-m)]
        data=[(u,v,u*u+v*v,2*u*v,3*(v*v-u*u),u*u,v*v*(3*u*u+v*v)) for u,v in rays]
        # The first interval has the north pole as its left endpoint.
        V=[ceil(K*(u*v)**2,s*s) if i<=M else 0 for i,(u,v,s,*_) in enumerate(data)]
        err=ceil(12*K,8*m*m)
        tested=0
        for stage in range(d):
            B=[0]*(n+1)
            stack=[(0,n,0,n)]
            while stack:
                lo,hi,beg,end=stack.pop()
                if lo>hi:continue
                j=(lo+hi)//2
                c,f,z=data[j][:3]
                k0=K if j<=M else L
                imax=-1;P=-1;Q=1
                r=max(beg,j-M);t=min(end,j)
                tested+=t-r+1
                for i in range(r,t+1):
                    a,b,s,u,v,h,w=data[i]
                    e=c*a+f*b
                    g=c*b-f*a
                    e2=e*e;g2=g*g
                    x=e2*e2
                    p=3*s*x*V[i]+k0*(u*e*g*(3*e2-g2)+v*e2*g2)
                    q=3*s*(s*z)**2
                    if i<M<j:
                        p=p*h+(K-L)*x*w;q*=h
                    if p*Q>=q*P:imax=i;P=p;Q=q
                require(imax>=0 and P>=0)
                B[j]=min(K,ceil(P,Q)+err)
                stack.append((lo,j-1,beg,imax))
                stack.append((j+1,hi,imax,end))
            V=B
        best=max((L*u*u//s-V[i],i) for i,(u,_,s,*q) in enumerate(data) if i>=M)
        return dict(order=k,d=d,mesh=m,units=L,cap=K,round=err,gap=best[0],grid=best[1],comparisons=tested)
    def checks():
        cert=[]
        for k,d,m,cap in ((3,15,120,0),(4,32,290,0),(5,54,725,0),(6,81,2400,0),
                          (0,12,875,188000000000),(0,6,875,339400000000)):
            v=prove(k,d,m,target=cap)
            if v['gap']<=0:raise ValueError('inconclusive grid')
            cert.append(v)
        return cert

    require(len(checks())==6)

def half_turn_proof():
    from functools import lru_cache
    from math import isqrt
    import numpy as np
    G=32768
    T=1<<40
    S=1<<21
    N=64
    def check(v):
        if not v:raise ArithmeticError("half-turn certificate")
    def ceildiv(a,b):return -((-a)//b)
    @lru_cache(maxsize=60000)
    def ray(i,q=1):
        # Argument is pi*i/(4G*q). Work at scale 2^64 then enclose at scale 2^40.
        i=abs(i)
        check(i<=2*G*q)
        if i==0:return (0,0,T,T)
        if i==2*G*q:return (T,T,0,0)
        W=1<<64
        x=3141592653589793*i*W//(4*G*q*10**15)
        u=c=W;v=s=x;w=(x*x)//W
        for j in range(1,13):
            u=u*w//(W*(2*j)*(2*j-1))
            v=v*w//(W*(2*j)*(2*j+1))
            if j%2:c-=u;s-=v
            else:c+=u;s+=v
        x=s>>24;y=c>>24
        return x-2,x+3,y-2,y+3
    @lru_cache(maxsize=60000)
    def path(start,end,inner):
        # Sharp upper bound on the product of cosines between fixed endpoints.
        n=len(inner)+1;left=0;z=start;v=T
        while left<n:
            j=n;dest=end;u=10*G;l=-10*G;ul=ll=1
            for i in range(left+1,n+1):
                if i==n:a=b=end-z
                else:a=2*inner[i-1][0]-z;b=2*inner[i-1][1]-z
                length=i-left
                if a*ul>u*length:
                    j=left+ul;dest=z+u;break
                if b*ll<l*length:
                    j=left+ll;dest=z+l;break
                if a*ll>l*length:l=a;ll=length
                if b*ul<u*length:u=b;ul=length
            q=j-left;g=dest-z
            check(q>0 and 0<=g<=2*G*q)
            c=ray(g,q)[3]
            v=ceildiv(v*c**q,T**q)
            left=j;z=dest
        return v,g,q
    @lru_cache(maxsize=30000)
    def upper(b):
        cap=ceildiv(path(0,2*G,b)[0]*S,T)
        out=[(cap,0,cap,0)]
        for i,(l,h) in enumerate(b):
            if l==0:continue
            t=[]
            for u in (l,h):
                a,_,c,d=ray(2*u)
                Q=path(0,2*u,b[:i])[0]
                check(a>0 and Q>=c)
                t.extend((ceildiv((Q-c)*S,a),ceildiv(d*S,a)))
            out.append(tuple(t))
        return out
    @lru_cache(maxsize=50000)
    def knots(p,box):
        # Returns finite knots (lower intercept, upper slope) and a possible infinite end.
        l,h=box[-1];m=(l+h)//2;out=[];inf=3*S
        C=ray(2*p)[2]
        def tangent(t,a,b):
            V,g,q=path(-2*p,t,box[:-1])
            check(V>0)
            Q=C*T//V
            # Lower tangent to the minimal intercept, expressed in homogeneous coordinates.
            def Y(u):
                j=(2*u-t)*q-g
                if abs(j)>=2*G*q:return 0
                return Q*ray(j,q)[2]//ray(g,q)[3]
            return Y(a),Y(b)
        for a,b in [(l,m),(m,h)]:
            if a==b and l<h:continue
            if a==b and out:continue
            A,B=tangent(a+b,a,b)
            if A<ray(2*a)[3]:A,B=tangent(2*a,a,b)
            for u,v in [(a,A),(b,B)]:
                if u==G:
                    inf=min(inf,S*v//T)
                else:
                    _,s,c,d=ray(2*u)
                    check(c>0)
                    out.append((max(T,T*v//d),ceildiv(T*s,c)))
        return tuple(sorted(set(out))),inf
    @lru_cache(maxsize=30000)
    def lower(p,b,weak):
        cap=3*S
        first=[];second=[]
        def add(L,v,q,m):
            if q>0:
                u=S*v//q
                if u<cap:L.append((u,min(1<<38,S*T*m//q)))
        a,_,_,d=ray(2*p)
        prev=[(T,-(T*a//d))]
        for i in range(len(b)):
            cur,j=knots(p,b[:i+1]);cap=min(cap,j)
            for A,q in cur:
                add(first,A-T,q,1)
                if not weak:
                    for B,w in prev:add(second,A+B-2*T,q+w,2)
            prev=cur
        # The only skipped lines are above 3. Keep the cap as a separate line.
        return ([(cap,0)]+first,[(cap,0)]+second)
    grids={}
    def grid(n):
        if n not in grids:
            j=np.arange(n,0,-1,dtype=np.int64)
            t=j*j;h=2*j-1;r=n*n-t
            # Universal b(x) >= sqrt(1-x*x) on the negative side.
            b=np.array([isqrt(S*S*(n**4-int(k)**2))//(n*n) for k in r],dtype=np.int64)
            grids[n]=j,t,h,b
        return grids[n]
    def ucols(rows,n):
        j,t,h,mn=grid(n)
        x=np.r_[t,0];nn=n*n
        A=[upper(row) for row in rows]
        line=np.zeros((len(rows),max(map(len,A)),4),dtype=np.int64)
        line[:,:,0::2]=2*S
        for j,u in enumerate(A):line[j,:len(u),:]=u
        check(line.max()<1<<39 and line.min()>=0)
        def eval_(i):
            a,b,c,d=line[:,i].T
            return np.maximum(a[:,None]*nn+b[:,None]*x,c[:,None]*nn+d[:,None]*x)
        v=eval_(0)
        L=v[:,:-1].copy();R=v[:,1:].copy()
        for i in range(1,line.shape[1]):
            v=eval_(i)
            a=v[:,:-1];b=v[:,1:]
            ok=(a+b<L+R)&(a<=nn*S)
            L=np.where(ok,a,L);R=np.where(ok,b,R)
        return np.minimum(S,(L+nn-1)//nn),np.minimum(S,(R+nn-1)//nn)
    def lcols(rows,n):
        j,t,h,mn=grid(n)
        data=[lower(*v) for v in rows]
        def envelope(i):
            r=np.full((len(rows),n),3*S*n*n,dtype=np.int64)
            L=np.zeros((len(rows),max(len(v[i]) for v in data),2),dtype=np.int64)
            L[:,:,0]=3*S
            for k,v in enumerate(data):L[k,:len(v[i])]=v[i]
            check(L.min()>=0 and L.max()<=1<<38)
            for a,b in L.transpose(1,2,0):
                r=np.minimum(r,a[:,None]*(n*n)+b[:,None]*t)
            return r//(n*n)
        b=np.maximum(envelope(0),mn)
        B=np.maximum(b,envelope(1)) if not rows[0][2] else b
        return b,B
    def weighted(L,R,n):
        j,t,h,_=grid(n)
        check(L.min()>=-10*S and R.min()>=-10*S and L.max()<=128*S and R.max()<=128*S)
        A=np.cumsum(h*(L+R),axis=1)
        V=np.cumsum((h*((3*t-h)*L+(3*t-2*h)*R))[:,::-1],axis=1)[:,::-1]
        M=np.maximum(0,np.maximum(L,R))
        P=np.zeros((len(L),n+1),dtype=np.int64)
        P[:,:n]=M;P[:,1:]=np.maximum(P[:,1:],M)
        P[:,1:]+=A
        P[:,:n]+=(V+3*t-1)//(3*t)
        return (P+2*n*n-1)//(2*n*n)
    def transfer(z,n,D=None):
        # z=(north intervals or None, (p, south intervals,weak) or None)
        U,W=zip(*z)
        L=np.zeros((len(z),n),dtype=np.int64);R=L.copy()
        flag=np.zeros(len(z),dtype=bool)
        if W[0] is not None:
            b,B=lcols(W,n)
            check(B.min()>0 and B.max()<=3*S)
            b2=(b*b)//S
            g=-(b2//2)+((b2+1)*b+3*B-1)//(3*B)
            if D is not None:
                g+=(D*S*S+6*B*B-1)//(6*B*B)
                flag[:] |= (g>100*S).any(1)
                g=np.minimum(100*S,g)
            err=((b[:,1:]-b[:,:-1])**2+8*S-1)//(8*S)
            L[:,:-1]=g[:,:-1]+err
            R[:,:-1]=g[:,1:]+err
        if U[0] is not None:
            a,c=ucols(U,n)
            def value(t,V):
                t2=(t*t+S-1)//S
                if D is not None:
                    d=D[...,V];t3=(t2*t+S-1)//S
                    h=(t2+1)//2+(t3*t3+6*d-1)//(6*d)
                    flag[:] |= (h>100*S).any(1)
                    return np.minimum(100*S,h)
                v=B[:,V]
                return (t2+1)//2+(t2*t+3*v-1)//(3*v)
            L[:,:-1]+=value(a[:,:-1],slice(0,-1))
            R[:,:-1]+=value(c[:,:-1],slice(1,None))
            f=a[:,-1];tail=(((f*f+S-1)//S)*(3*S+4*n*f)+6*S-1)//(6*S)
            L[:,-1]=R[:,-1]=tail
        h=weighted(L,R,n)
        h[flag]=200*S
        return h
    def trim(b,k):
        v=list(b)
        for i in range(1,len(v)):
            if i!=k:v[i]=(max(v[i][0],v[i-1][0]),v[i][1])
        for i in range(len(v)-2,-1,-1):
            if i+1!=k:v[i]=(v[i][0],min(v[i][1],v[i+1][1]))
        if v[0][0]+v[k][0]>=G or v[k-1][0]>=G or v[-1][0]>=G or v[k][1]<=0:return None
        v[0]=(v[0][0],min(v[0][1],G-v[k][0]))
        v[k]=(v[k][0],min(v[k][1],G-v[0][0]))
        if any(l>h for l,h in v):return None
        return tuple(v)
    def panel(l,h,n):
        # Guides only. D is an arbitrary positive vector. Its rounding cannot cause a false rejection.
        p=(2*l+3*h)//5
        a=[p,9533+675*p//1000,19422+370*p//1000,7740-699*p//1000,15440-410*p//1000,22008-170*p//1000]
        u=tuple((t,t) for t in a[:3]);v=tuple((t,t) for t in a[3:])
        w=(p,v,False)
        x,_=ucols([u],n);_,y=lcols([w],n)
        x=x[0];y=y[0]
        D=np.clip((((x*x//S)*x//S)*y)//S,1,S//2)
        P=transfer([(u,None)],n,D)[0];Q=transfer([(None,w)],n,D)[0]
        return D,(64*P-36*Q)//100
    def cover(k,d,slices,n,split):
        # A panel has two independent covers. Other boxes bound the whole expression.
        cells={};pending=[]
        for l,h in slices:
            v=[(0,G)]*d;v[0]=(l,h)
            if split:
                cells[l]=panel(l,h,n)
                pending.extend([(tuple(v),1),(tuple(v),2)])
            else:pending.append((tuple(v),0))
        count=closed=empty=0;fails=[]
        while pending:
            layer=[];following=[]
            for v,mode in pending:
                b=trim(v,k)
                if not b:empty+=1;continue
                if mode==0:
                    H=path(0,2*G,b[:k])[0]
                    J=path(-2*b[0][0],2*G,b[k:])[0]
                    if 3*H*J<T*ray(2*b[0][1])[2]:empty+=1;continue
                layer.append((b,mode))
            for mode in ([1,2] if split else [0]):
                a=[b for b,m in layer if m==mode]
                count+=len(a)
                for i in range(0,len(a),2048):
                    rows=a[i:i+2048]
                    u=[(b[:k] if mode!=2 else None,(b[0][0],b[k:],d==5) if mode!=1 else None) for b in rows]
                    if split:
                        D=np.stack([cells[b[0][0]][0] for b in rows])
                        target=np.stack([cells[b[0][0]][1] for b in rows])
                        h=transfer(u,n,D)
                        ok=np.all(h<target if mode==1 else h< -target,axis=1)
                    else:
                        ok=np.all(transfer(u,n)<0,axis=1)
                    for b,yes in zip(rows,ok):
                        if yes:closed+=1;continue
                        best=0;j=-1
                        ids=range(1,k) if mode==1 else range(k,d) if mode==2 else range(d)
                        for j1 in ids:
                            l,h=b[j1]
                            score=(h-l)*(15 if j1==0 else 14 if j1==k else 6 if j1==d-1 else 10)
                            if h-l>1 and score>best:j=j1;best=score
                        if j<0:
                            fails.append((b,mode))
                            if len(fails)>=5:return count,closed,empty,fails
                            continue
                        l,h=b[j];mid=(l+h)//2
                        for z in [(l,mid),(mid,h)]:following.append((b[:j]+(z,)+b[j+1:],mode))
            pending=following
        return count,closed,empty,fails
    jobs=[(3,6,[(i,i+64)for i in range(192,6400,64)],N,True)]
    jobs+=[(k,d,[(0,G)],N,False)for d in (5,6)for k in range(1,d) if (k,d)!=(3,6)]
    jobs+=[(3,6,[(0,192),(6400,G)],N,False)]
    res=[]
    for job in jobs:
        z=cover(*job)
        res.append(z[:3])
        if z[3]:raise ArithmeticError((job[0:2],z[0:3],z[3][:1]))
    return res


def check_half_turn_witness():
    top=[[0, 0, 185, 185], [78, 0, 139, 185], [115, 0, 89, 185], [129, 0, 41, 185], [126, 1, -5, 185], [108, -3, -45, 185], [79, 5, -74, 185], [47, -6, -89, 185]]
    rows=top+[[-x,-y,z,H] for x,y,z,H in top[1:]]
    d=verify(rows)
    require(top[0]==[0,0,185,185] and d['stable']==[0])
    require(len(d['V'])==26 and len(d['F'])==15)
    require(all(abs(v)>Q(93,10000) for v,_ in d['signs']))



# Central sections, sharpness and the conditional mirror application.
"""All continuous separating angles for a polygonal central section.
Integer arithmetic. angle_tables(p) returns the attainable upper bounds at a grid ray."""
from functools import lru_cache
def angle_tables(p,constant=115,L=10**11,ratio=80):
    if not (1<=ratio<=80 and L%10==0):raise ArithmeticError()
    K=L*ratio//10
    N=4*p; D=N//2
    quad=[(i,p)for i in range(p)]+[(p,p-i)for i in range(p)]
    half=quad+[(v,-u)for u,v in quad]+[(0,-p)]
    rays=[(-u,v)for u,v in half[:0:-1]]+half
    data=[(u,v,u*u+v*v)for u,v in rays]
    extra=(constant*L+8*p*p-1)//(8*p*p)
    from bisect import bisect_right
    prefix=[0]
    for (u,v,S),(w,x,T) in zip(data[N:-1],data[N+1:]):
        prefix.append(prefix[-1]+L*(v*w-u*x)*(u*u+u*w+w*w)//(3*max(S,T)**2))
    cache={}
    coeff=[None]*(2*N+1)
    def row(j):
        if coeff[j] is not None:return coeff[j]
        w,x,T=data[j]; mult=K if j<=N else -L
        out=[]
        for i in range(max(0,j-D),j+1):
            u,v,S=data[i]
            e=u*w+v*x;g=v*w-u*x
            z=e*u;y=w*S;E=e**4
            a=3*S*E; h=mult*e*g*(z*z+z*y+y*y);b=S**3
            if i<N<j and e:
                if v<=0:raise ArithmeticError()
                a*=v;h=h*v-(K+L)*E*u**3;b*=v
            out.append((a,h,b))
        coeff[j]=out
        return out
    def f(a,steps):
        start=N-a
        # Extend cached prefixes only if a larger piece budget is requested.
        if a==0:return [0]*(steps+1)
        if a in cache:V,res=cache[a]
        else:V,res=[0]*(2*N+1),[0]
        for k in range(len(res),steps+1):
            # Previous denominators have all been rounded up to L.
            B=[0]*(2*N+1)
            stack=[(start,2*N,start,2*N)]
            while stack:
                lo,hi,beg,end=stack.pop()
                if lo>hi:continue
                j=(lo+hi)//2
                T=data[j][2]
                imax=-1;P=-1;Q=1
                offset=max(0,j-D);r=max(beg,offset);t=min(end,j)
                block=row(j)
                for i,(A,H,b) in enumerate(block[r-offset:t-offset+1],r):
                    h=A*V[i]+H
                    if h*Q>=P*b:imax=i;P=h;Q=b
                if P<0 or imax<0:raise ArithmeticError()
                q=3*Q*T*T
                B[j]=(P+q-1)//q+extra
                stack.append((lo,j-1,beg,imax))
                stack.append((j+1,hi,imax,end))
            V=B
            # Any endpoint at or beyond b pays at least the undamped loss [t,b].
            cost=min(v+w for v,w in zip(V[N:],prefix))
            b=min(N,bisect_right(prefix,cost))
            res.append(b)
        cache[a]=(V,res)
        return res
    def covers(x,y,a0,a1):
        if x+y>N:return False
        # Compare pi-(angle x + angle y) with angle a1 - angle a0.
        u,v=half[x];w,z=half[y];c,d=half[a0];g,h=half[a1]
        return u*w-v*z<=0 and g*c+h*d>=0 or (
            (u*z+v*w)*(g*c+h*d)>=(u*w-v*z)*(g*d-c*h) and
            not (x+y==N and a1-a0==N))
    return f,covers,N,cache

def section_angles():
    report=[]
    for p,ratio,goals in [(216, 80, [(13, 3, 6, (0, 54, 108, 162, 189, 216, 243, 270, 283, 297, 310, 324, 330, 337, 344, 351, 357, 364, 367, 371, 374, 378, 381, 384, 387, 391, 394, 398, 401, 403, 405, 408, 411, 414, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 433, 435, 436, 438, 439, 441, 443, 445, 448, 452, 455, 459, 465, 472, 479, 486, 492, 499, 513, 526, 540, 567, 594, 648, 756, 864)), (14, 1, 2, (0, 27, 54, 81, 94, 108, 121, 135, 148, 155, 162, 168, 175, 178, 182, 185, 189, 192, 195, 198, 200, 202, 205, 207, 209, 210, 212, 214, 216, 219, 220, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 357, 358, 360, 362, 364, 367, 369, 371, 374, 378, 381, 387, 391, 398, 405, 411, 418, 432, 445, 459, 486, 540, 648, 864))]), (120, 67, [(14, 1, 7, (0, 30, 60, 90, 120, 135, 150, 165, 172, 180, 187, 191, 195, 198, 202, 206, 208, 210, 213, 215, 217, 219, 221, 223, 224, 225, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 241, 243, 244, 245, 246, 247, 248, 249, 251, 253, 255, 258, 260, 262, 266, 270, 273, 277, 281, 285, 292, 300, 315, 330, 360, 420, 480))])]:
        f,valid,N,cache=angle_tables(p,ratio=ratio)
        for total,first,last,cells in goals:
            if cells[0]!=0 or cells[-1]!=N:raise ArithmeticError()
            for a,b in zip(cells,cells[1:]):
                x=f(b,last);y=f(N-a,total-first)
                if not 0<=a<b<=N or not all(x[j]<N and y[total-j]<N and valid(x[j],y[total-j],a,b)for j in range(first,last+1)):
                    raise ArithmeticError((p,ratio,a,b,total,first,last))
            report.append((total,first,last,ratio,len(cells)-1))
        cache.clear()
        del f
    return report

def cube_floor(x,scale=10**8):
    n=x.numerator*scale**3//x.denominator
    assert n>=0
    a,b=0,1<<((n.bit_length()+2)//3)
    while b-a>1:
        m=(a+b)//2
        if m**3<=n:a=m
        else:b=m
    assert a**3<=n<b**3
    return Q(a,scale)

def cube_up(x,scale=10**8):
    return cube_floor(x,scale)+Q(1,scale)

def envelope4(lines):
    """Integral of max(c+q*y)^(-4). None denotes a nonpositive minimum."""
    stack=[];br=[]
    for q,c in sorted(lines):
        if stack and q==stack[-1][0]:
            stack.pop()
            if br:br.pop()
        while stack:
            t=(stack[-1][1]-c)/(q-stack[-1][0])
            if not br or t>br[-1]:break
            stack.pop();br.pop()
        if stack:br.append(t)
        stack.append((q,c))
    assert stack[0][0]<0<stack[-1][0]
    h=[q*y+c for (q,c),y in zip(stack,br)]
    if min(h)<=0:return None
    s=1/(-3*stack[0][0]*h[0]**3)+1/(3*stack[-1][0]*h[-1]**3)
    for u,v,a,b in zip(br,br[1:],h,h[1:]):
        s+=(v-u)*(a*a+a*b+b*b)/(3*(a*b)**3)
    return s

def fixed_polygon(rows,g):
    assert all(h-z*g>0 for x,y,z,h in rows)
    sides=sorted({(Q(z)/(h-z*g),Q(x)/(h-z*g)) for x,y,z,h in rows})
    assert len(sides)==13 and all((p,-q) in sides for p,q in sides)
    neg=[(q,-p) for p,q in sides];pos=[(q,p) for p,q in sides]
    assert neg[0][0]<0<neg[1][0] and neg[0][1]==neg[1][1]
    for lines,chain in [(neg,[6,4,2,0,1,3,5,7]),(pos,[6,8,10,12,11,9,7])]:
        for i,j in zip(chain,chain[1:]):
            l,a=lines[i];r,b=lines[j]
            assert l<r
            for k,(q,c) in enumerate(lines):
                d=(a-c)*(r-l)+(b-a)*(q-l)
                assert (d==0 if k in (i,j) else d>0)
    return neg,pos

def centroid_obstruction(rows,integrate=envelope4):
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    neg,pos=fixed_polygon(rows,Q(0))
    s,p=integrate(neg),integrate(pos)
    r3=s/p
    lower_r=cube_floor(r3)
    assert s>20 and Q(19,10)<lower_r and r3<8
    assert (1+Q(3,2)*lower_r)*(2-lower_r)*13<1+lower_r
    upper=(3*cube_up(r3)+2-r3)/r3
    hi=max(q for q,c in neg)
    assert min(q for q,c in neg)==-hi and hi==Q(273,410)
    m=cube_floor(2/(3*hi*s))
    costs=[Q(25,13)*m*(1-abs(q)/hi) if i<6 else 0 for i,(q,c) in enumerate(neg)]
    knots=[Q(t,1000) for t in (0,38,78,129,195,261,356,491,656,826,960,1000)]
    ref=[Q(t,1000) for t in (6,17,27,27,27,27,27,24,15,6,1)]
    weights=[Q(0)]*len(knots);off=Q(0)
    for j,(u,v,t) in enumerate(zip(knots,knots[1:],ref)):
        d=1/(1-t)**4
        weights[j]+=(v-u)*(3-2*u-v)*d
        weights[j+1]+=(v-u)*(3-u-2*v)*d
        off+=((1-4*t)*d-1)*(v-u)*(2-u-v)
    weights[-2]+=2/((1-knots[-2])*r3)
    cases=[(Q(0),neg[1][1])]+[neg[i] for i in (1,3,5,7)]
    limits=[]
    for (l,a),(r,b),ticks in zip(cases,cases[1:],[(0,8,12,14,15,16),(0,4,8,16),(0,16),(0,16)]):
        grid=[(l+(r-l)*Q(k,16),a+(b-a)*Q(k,16)) for k in ticks]
        limits.extend(zip(grid,grid[1:]))
    values=[[Q(0)]*64 for _ in limits]
    for t,w in zip(knots[1:-1],weights[1:-1]):
        d=[v*t/(1-t) for v in costs]
        for mask in range(1,64):
            base=[(q,c-d[i] if mask>>i&1 else c) for i,(q,c) in enumerate(neg)]
            for j,extra in enumerate(limits):
                u=integrate(base+list(extra))
                dec=Q(1) if u is None else max(Q(0),1-cube_up(s/u))
                values[j][mask]+=w*(1-t)*dec
    low,j,mask=min((off+(12*f[k]+13*f[63-k])/25,j,k) for j,f in enumerate(values) for k in range(64))
    assert -Q(4,1000)<off<0 and 2*(1+off-1/lower_r**2)>1
    assert upper<Q(672,10000)<Q(674,10000)<low and 3*(low-off)<1
    weight=sum(w*(1-t) for w,t in zip(weights[1:-1],knots[1:-1]))
    return dict(S_minus=s,S_plus=p,ratio=r3,upper=upper,lower=low,worst=(j,mask),bins=len(limits),constant=off,weight=weight)

def orientation_cells(table):
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    half=[(20,25),(26,13),(273,39),(234,-39),(18,-12),(144,-216)]
    A=[(0,1)]+half+[(-x,y) for x,y in reversed(half)]
    dot2=lambda a,b:a[0]*b[0]+a[1]*b[1]
    def path(seq):
        p=A[seq[0]]
        pts=[]
        for j in seq:
            q=A[j];d=Q(dot2(p,q),dot2(q,q))
            assert d>0
            p=tuple(d*t for t in q)
            pts.append(tuple(t/dot2(p,p) for t in p))
        return pts,p
    def signed(a,x,y):
        u,v=dot2(a,x),dot2(a,y);w=u*u+u*v+v*v
        if u>v:u,v=v,u
        q=8*w if u>=0 else -w if v<=0 else -w+9*v**3/(v-u)
        return abs(x[0]*y[1]-x[1]*y[0])*q
    def check(a,b,w):
        t,p=b;z=dot2(p,w)
        assert z>0 and dot2(a,w)<0
        e=tuple(Q(i,z) for i in w)
        v=t+[e]
        assert sum(signed(a,x,y)for x,y in zip(v,v[1:]))<0
    count=short=boxes=0
    for root in range(7):
        for h in range(13):
            if root==0 and h>=6:continue
            u,v=A[h],A[(h+1)%13]
            f=path([(root+j)%13 for j in range((h-root)%13+1)])
            g=path([(root-j)%13 for j in range((root-h-1)%13+1)])
            assert dot2(u,v)>0
            if min(len(f[0]),len(g[0]))==1:
                b=f if len(f[0])>1 else g
                m=dot2(A[root],A[root])
                assert dot2(b[0][-1],b[0][-1])*m*dot2(u,v)**2>dot2(u,u)*dot2(v,v)
                short+=1;continue
            row=table[count];count+=1;i=0
            ray=lambda t:tuple((1024-t)*a+t*b for a,b in zip(u,v))
            assert len(row)%3==0
            for j,x,y in zip(row[::3],row[1::3],row[2::3]):
                a=(x,y)
                assert i<j<=1024 and dot2(a,A[root])>0
                check(a,f,ray(i));check(a,g,ray(j))
                i=j;boxes+=1
            assert i==1024
    assert (short,count,boxes)==(13,71,85) and count==len(table)
    return short,count,boxes

def shape_constants(v):
    h=[1,41,41,410,370,37,481]
    a=[(0,1),(20,25),(26,13),(273,39),(234,-39),(18,-12),(144,-216)]
    for j in range(1,7):
        x,y=a[j];b,c=a[j-1]
        assert (x*x+y*y)*h[j-1]==(x*b+y*c)*h[j]
    R=Q(410,273);D=Q(481,216)
    assert min(Q(k,x) for k,(x,y) in zip(h[1:],a[1:]))==R
    assert min(Q(k-y,x) for k,(x,y) in zip(h[1:],a[1:]))==Q(4,5)
    assert min(Q(k,-y) for k,(x,y) in zip(h[1:],a[1:]) if y<0)==D
    c=2-Q(16,5)/v['S_plus'];g=4*R*D**3/(3*v['S_minus'])
    assert Q(1,2)<c<Q(9,10)<1<g
    cap=Q(1,25)
    assert g*(1-cap)**3>c+(c-Q(1,2))*cap/(1-cap)
    assert 0<v['lower']-v['constant']<cap*v['weight']
    return c,g,(v['lower']-v['constant'])/v['weight']



def check_lift(rows):
    z=orientation_cells([[1024,-300,1],[1024,-300,1],[1024,-300,1],[1024,-300,1],[1024,-10,6],[1024,-9,8],[1024,-9,8],[1024,-9,8],[1024,-9,8],[335,-7,50,446,2,50,508,6,50,555,52,295,596,64,293,645,78,290,710,94,285,833,20,46,1024,6,10],[1024,10,7],[1024,12,-1],[1024,10,-6],[1024,9,-7],[1024,9,-7],[1024,9,-7],[1024,23,-45],[1024,-5,11],[1024,-5,11],[1024,-5,11],[472,28,299,713,104,281,1024,28,42],[1024,10,6],[1024,12,-1],[1024,10,-6],[1024,35,-36],[1024,7,-10],[1024,23,-45],[1024,2,-12],[1024,2,-12],[1024,-7,50],[1024,-7,50],[624,83,288,1024,7,10],[1024,10,6],[1024,12,-1],[1024,11,-6],[1024,9,-8],[1024,7,-10],[1024,4,-11],[1024,-23,-299],[1024,-8,-49],[1024,-8,-49],[1024,50,296],[826,135,268,1024,7,9],[1024,10,6],[1024,12,-1],[1024,11,-6],[1024,9,-8],[1024,7,-10],[1024,4,-11],[1024,-23,-299],[1024,-166,-250],[1024,-166,-250],[1024,-166,-250],[1024,1745,2440],[1024,10,6],[1024,12,0],[1024,11,-5],[1024,9,-8],[1024,7,-10],[1024,100,-283],[38,-2385,-29905,1024,-4,-11],[1024,-1898,-2323],[1024,-10,-7],[1024,-10,-7],[1024,-10,-7],[1024,42,27],[1024,12,1],[1024,11,-5],[1024,9,-8],[1024,27,-42],[1005,4,-11,1024,31,-298]])
    v=centroid_obstruction(rows)
    shape_constants(v)
    print("Fixed 13 directions, all offsets free, one section minimum: 15 facets necessary and sufficient.",z)



def check_two_mirrors():
    # The last row is used with both signs of Y. Each nonroot X sign occurs.
    base=[[20,0,25,41],[26,0,13,41],[273,0,39,410],[234,0,-39,370],
          [18,0,-12,37],[144,1,-216,481]]
    rows=[[0,0,1,1]]+[[e*x,g*y,z,h] for x,y,z,h in base for e in (-1,1)
                       for g in ((1,-1) if y else (1,))]
    v=verify(rows)
    G=v['G']
    if (v['stable']!=[0] or len(v['V'])!=25 or len(v['F'])!=15 or
        G!=(0,0,Q(2860638948009307,399396611826154800)) or
        min(m for m,j in v['signs'][1:])<=Q(87,100000)):
        raise ArithmeticError('solid')
    # The section Y=0 merges only the pairs with the same X sign in the last row.
    D=[(0,1,1)]+[(s*x,z,h)for s in (-1,1)for x,y,z,h in base]
    H=[h-z*G[2]for x,z,h in D]
    for i,(x,z,h) in enumerate(D):
        ends=set()
        for u,w,q in D:
            det=x*w-z*u
            if det==0:continue
            X=Q(h*w-z*q,det)
            Z=Q(x*q-h*u,det)
            if all(a*X+b*Z<=c for a,b,c in D):ends.add((X,Z))
        margin=max(H[i]*(x*u+z*w)/(H[j]*(x*x+z*z))-1
                   for j,(u,w,q)in enumerate(D)if i!=j)
        if len(ends)!=2 or (margin>=0 if i==0 else margin<=0):
            raise ArithmeticError('polygon')
    print("Sharp section: 13 sides, one radial minimum. Two mirrors, 15 facets, 25 vertices.")
    check_lift(rows)


"""All strict blockers, conditional only on the remaining tree shapes."""
def check_relations(bases):
    from functools import lru_cache
    from math import prod
    def shape(p):
        child=[[]for _ in p]
        for j in range(1,len(p)):child[p[j]].append(j)
        def walk(v):
            return tuple(sorted(walk(i)for i in child[v]))
        return walk(0)
    # A cycle away from the root gives a smaller root component. Its shape
    # cannot occur in the table of 13-vertex trees.
    wanted={shape(t)for t in bases}
    if len(wanted)!=len(bases) or len(bases)!=74:raise ArithmeticError()
    def per(t):
        t=tuple(t)
        @lru_cache(None)
        def admissible(p):return shape(p)in wanted
        def put(p,i,j):return p[:i]+(j,)+p[i+1:]
        cand=[]
        for i in range(1,13):
            for j in range(13):
                if j!=i and j!=t[i] and admissible(put(t,i,j)):
                    cand.append((i,j))
        # More restrictive children first, to reduce the remaining search.
        cand_counts=cand[:]
        cand.sort(key=lambda e:sum(a==e[0]for a,b in cand_counts))
        owner=[0]*13
        links=[]
        for a,(i,j)in enumerate(cand):
            owner[i]|=1<<a
            x=put(t,i,j)
            keep=0
            for b in range(a+1,len(cand)):
                k,l=cand[b]
                if i==k or admissible(put(x,k,l)):keep|=1<<b
            links.append(keep)
        def bounded(bits):
            nums=[1+(bits&u).bit_count()for u in owner]
            if sum(n>1 for n in nums)>4 or prod(nums)>32:return False
            runs=[0]*13
            for i in range(1,13):
                if nums[i]==1:
                    runs[i]=1+runs[t[i]]
                    if runs[i]>=3:return True
            return False
        def visit(taken,more,choices):
            while not bounded(taken|more):
                if not more:raise ArithmeticError("unexcluded blocker assignment")
                bit=more&-more
                more^=bit
                a=bit.bit_length()-1
                i,j=cand[a]
                extra=[]
                for p in choices:
                    if p[i]==t[i]:
                        q=put(p,i,j)
                        if not admissible(q):break
                        extra.append(q)
                else:
                    visit(taken|bit,more&links[a],choices+extra)
        visit(0,(1<<len(cand))-1,[t])
        return admissible.cache_info().currsize
    checks=sum(per(p)for p in bases)
    return len(bases),checks

def check_mirror_quotients():
    import itertools
    survivors=[3123, 3312, 3446, 3953, 4185, 4205, 4235, 4236, 4237, 4349, 4532, 4552, 4573, 4763, 4764, 4765, 5696, 5818, 5886, 5887, 5888, 7389, 8113, 8445, 8465, 8486, 8676, 8677, 8678, 8811, 8933, 8951, 8988, 9009, 9016, 9019, 9020, 9021, 9313, 9435, 9521, 9522, 9523, 9639, 9640, 9641, 10271, 10575, 10595, 10804, 10805, 10853, 10864, 10888, 10909, 10916, 10919, 10920, 10921, 11022, 11043, 11053, 11054, 11055, 11172, 11250, 11251, 11299, 11347, 11403, 11582, 11602, 11806, 11826, 11842, 11849, 11852, 11853, 11854, 11874, 11900, 11901, 11902, 11954, 12025, 12026, 12028, 12048, 12231, 12232, 12252, 12272, 12293, 12321, 12396, 12415, 12483, 12484, 12485]
    @lru_cache(None)
    def trees(n):
        z=[]
        def f(t,l,s):
            if not s:z.append(t);return
            for j in range(l,s+1):
                for q in trees(j):
                    if t and j==l and q<t[-1]:continue
                    f(t+(q,),j,s-j)
        f((),1,n-1)
        return tuple(sorted(z))
    def parents(t):
        p=[-1]
        def f(q,i):
            for v in q:
                j=len(p);p.append(i);f(v,j)
        f(t,0)
        return p
    def canon(p,tag=()):
        C=[[]for _ in p]
        for i in range(len(p)-1,-1,-1):
            a=(int(i in tag),tuple(sorted(C[i])))
            if i:C[p[i]].append(a)
        return a
    def lift(p,t):
        # Number each pair by its index first, then its reflected copy at the end.
        v=p[:];t=sorted(t);b={i:len(p)+j for j,i in enumerate(t)}
        for i in t:v.append(b.get(p[i],p[i]))
        roots=[i for i in range(1,len(p)) if i not in b and p[i] in b]
        yield v,b
        for j in range(1,1<<len(roots)):
            h=v[:]
            for k,i in enumerate(roots):
                if j>>k&1:h[i]=b[p[i]]
            yield h,b

    def mirror(filtered):
        good=[];N=0;single=0;one=[]
        for num in range(1,7):
            seen=set()
            for u in trees(13-num):
                p=parents(u)
                for t in itertools.combinations(range(1,13-num),num):
                    key=canon(p,t)
                    if key in seen:continue
                    N+=1;seen.add(key)
                    lifts=[canon(g)for g,_ in lift(p,t)]
                    if not all(q in filtered for q in lifts):continue
                    single+=1
                    if any(j in t for j in p):
                        good.append([p,t,[filtered[q]for q in lifts]])
                    else:one.append(num)
        return N,single,good,{i:one.count(i)for i in set(one)}

    if len(trees(13))!=12486:raise ArithmeticError()
    table={canon(parents(trees(13)[i])):i for i in survivors}
    if len(table)!=99:raise ArithmeticError()
    excluded=set(covered.exclusions)|{8951}
    if not (len(excluded)==25 and excluded<=set(survivors)):raise ArithmeticError()
    bases=[parents(trees(13)[i]) for i in survivors if i not in excluded]
    left=[covered.screen(i,parents(trees(13)[i])) for i in survivors if i not in excluded]
    if not all(left):raise ArithmeticError("new complete exclusion")
    print("Conditional on the 99 shapes alone: marked depth at least 5;",sum(map(len,left)),"choices before old mark filters.")
    size,queries=check_relations(bases)
    print("Conditional on the 99-tree input, at most",size,"tree types. At least 8 unique blockers including a run of 3, at most 32 assignments.",queries,"shape checks.")
    results=mirror(table)
    if results!=(143492,26,[[[-1,0,1,2,3,4,5],(1,2,3,4,5,6),[12232]]],{1:24,2:1}):
        raise ArithmeticError(results[:2])
    return results


def section_proof():
    cert=section_angles()
    print("Central section with a unique radial minimum: at least 13 sides.",cert)
    q=check_mirror_quotients()
    print("Conditional on the 99-tree list from PR 298245, reflection quotients:",q[1],"->",len(q[2]))
    check_two_mirrors()



if __name__=='__main__':
    new_results()
    section_proof()
    radial_proof()
    check_half_turn_witness()
    panels=half_turn_proof()
    print("Half-turn cover:",sum(v[0] for v in panels),"tests. The minimum with nontrivial rotational symmetry is 15.")

    print(json.dumps({"interval":["13","14"]}))
