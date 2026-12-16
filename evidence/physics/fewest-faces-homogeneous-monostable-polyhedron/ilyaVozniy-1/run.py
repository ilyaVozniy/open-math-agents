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
  # An arbitrary number of further direct children of the root.
  m = (p,11-p,0,0,1,0)
  repairs=[0,0,0]
  def check_box(b,j,depth=0):
    if skip(m,b) or check12(m,b,j,0,2):return True
    if depth==0:repairs[0]+=1
    if depth>=5:
      repairs[1]+=1
      return check12(m,b,96,0,2)
    repairs[2]+=1
    k=max(range(5),key=lambda l:(20,20,10,10,14)[l]*(b[l][1]-b[l][0]))
    return all(check_box(c,j,depth+1) for c in children(b,k))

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
    elif not check_box(b,code-5):
      raise ArithmeticError(("unproved edge", p, b))

  rec(region(p))
  print("Additional root children: fringe",p,repairs,flush=True)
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
    if p==4 and i==0:
      w=max(w,88)
      if c==1044 and e==1088 and b==(3072,3296,1024,1248):
        return max(capcost(p,i,child,c,e,w,8) for child in subdual(b,0))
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
  # On C_0=1 bound the projection of the entire ball with diameter [0,e].
  # It suffices to check this convex bound at the vertices, even at |d|=1.
  for p in (4,5):
    for w in range(88 if p==4 else 84,115,2):
      for u,x in baseline(p,0,w,1):
        z=-u-x*BASIS[p][0]/QQ
        demand(z<=2 and x*x+z*z+4*z<=4)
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
def universal_depth():
    from fractions import Fraction as R
    from math import isqrt
    from functools import lru_cache
    m=R(34657,100000)
    switch=R(151,200)
    N=10**9
    stats=[0,0,0,0,0]
    def require(t):
        if not t:raise ArithmeticError('uncovered angle or moment cell')
    require(64*m>11 and (64*m-11)**2>125)
    def down(x):
        require(x>=0)
        return R(isqrt(x.numerator*N*N//x.denominator),N)
    def F(t):return t**3*(3*t-4)
    @lru_cache(None)
    def chords(B,lam,d,mlo,mhi):
        require(0<lam and 0<d<1/mhi and R(1,3)<=mlo<=mhi<=m)
        k=1+lam*lam
        u=down(k/B**2-d*d)
        x=max(-d/lam,(-u-lam*d)/k)
        y=(u-lam*d)/k
        for v in (x,y):
            require(d+lam*v>=0 and B*B*(v*v+(d+lam*v)**2)<=1)
        require(x<0<y)
        # Clip only where the transformed chord adds area.
        l=N;r=4*N//3
        while r>l+1:
            mid=(l+r)//2
            if F(R(mid,N))+1<(d*mhi)**2:l=mid
            else:r=mid
        w=R(r,N)
        require(1<w<R(4,3) and F(w)+1>=(d*mhi)**2)
        return x/(1-d*mlo),y/(1-d*mlo),w
    @lru_cache(None)
    def plane(B,lam,d,ml,mh):
        L,V,w=chords(B,lam,d,ml,mh)
        a0=1/(1+mh);f0=-lam*mh*a0
        T=1/(a0+f0*L)
        require(w<=T<R(4,3))
        # Left tangent chosen explicitly from the first end, independent of the second plane.
        Y=2-T/2-R(1,N)
        require(Y>R(4,3))
        z0=(1/Y-a0)/f0
        return L,V,w,a0,f0,z0
    def test(box,a,f):
        L,V,w,a0,f0,z0=box
        if not (0<a<a0<R(3,4) and f>0):return False
        p=(a0-a)/(f-f0)
        Q=1/(a+f*p)
        if not (p>0 and Q>R(4,3) and a+f*V>R(3,4)):return False
        z=min(z0,p);Y=1/(a0+f0*z)
        require(L<z<=p<V and 2*Y+1/(a0+f0*L)<4 and Y>R(4,3))
        def primitive(x,t,A,C):
            return ((t-x)**2*A*A*C*(2*A+C-4)/2,(C*C*(2-C)-A*A*(2-A)))
        # G and G' at p, with G(z)=G'(z)=0. Continue to the right end.
        U,J=primitive(z,p,Y,Q)
        clip=min(V,(1/w-a)/f)
        T=1/(a+f*clip)
        I,K=primitive(p,clip,Q,T)
        return U+(V-p)*J/f0+I+(V-clip)*K/f+F(w)*(V-clip)**2/2<0
    def large(low,b):
        # If B exceeds the switch, use the parent of an angular crossing.
        t=R(round((R(1005,1000)-R(5,8)*b)*10000),10000)
        lam=R(round(880*b),10000)
        d=R(round(9500*m/(b*b)),10000)
        u=2*t/(1+t*t);v=(1-t*t)/(1+t*t)
        require(0<u and 0<v and u*u+v*v==1)
        box=plane(b,lam,d,m,m)
        def walk(l,r,k):
            if (v+u*r)**2<low*low*(1+r*r):
                stats[1]+=1;return
            if l>lam:
                a=min(box[3]-R(1,10**6),low/(low+m*(v+u*r)))
                f=low*m*(l-lam)/(low+m*(v+u*l))
                if test(box,a,f):stats[2]+=1;return
            if k>=21:raise ArithmeticError(('angular',float(low),float(b),float(l),float(r)))
            walk(l,(l+r)/2,k+1);walk((l+r)/2,r,k+1)
        walk(R(0),u/v,0)
        stats[0]+=1
    b=R(1)
    while b>switch:
        delta=R(17,10000)+R(1,4)*(b-switch)**2
        low=max(switch,R(round(10**6*(b-delta)),10**6))
        require(switch<=low<b)
        large(low,b);b=low
    # In the small-B case use the first member of the four-step marked path.
    def short(l,r,ml,mh,k):
        upper=(1+down((1-l)/2)+R(1,N))**2/4
        mh=min(mh,r*upper)
        if mh<ml:stats[3]+=1;return
        a=l/(l+upper)
        q=down(1-r*r)/r
        lam=R(13,200)
        d=R(57,100)
        box=plane(switch,lam,d,ml,mh)
        if test(box,min(a,box[3]-R(1,N)),a*ml*(q-lam)):
            stats[4]+=1;return
        if k>=23:raise ArithmeticError(('short',float(l),float(r),float(ml),float(mh)))
        if mh-ml>r-l:
            split=(ml+mh)/2
            short(l,r,ml,split,k+1);short(l,r,split,mh,k+1)
        else:
            split=(l+r)/2
            short(l,split,ml,mh,k+1);short(split,r,ml,mh,k+1)
    short(R(1,3),R(1),R(1,3),m,0)
    return tuple(stats)


def cap_paths_proof(short=False):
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

    def cover_sharp(row,k,ext,cut,n,bins,detail=0,tags=None,picks=None,grid=None):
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
            if grid is not None:
                zend,zstart=grid.lookup(i,low,high)
                Z=np.maximum(Z,zend)
                Y=np.minimum(Y,zstart)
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

    @lru_cache(120)
    def striptable0(n,h,L,axis,cuts,nb):
        # Bounds in every sector for every distance from a common ancestor of depth h.
        # Work in the projection (z,x). r is its 3D norm, not the norm of the projection.
        Q=Q0;F=F0;D=D0
        a,b,w=axis
        need(1<=h<=12 and 0<=L<=12-h and 16<=nb<=2048 and 0<=a<=1024 and 1<=b<=1024 and 1<=w<=1024)
        need(isinstance(cuts,tuple) and cuts==tuple(sorted(set(cuts))) and all(-3000<=i<=3000 for i in cuts))
        _,uz,ux,g=rays0(n)
        C,G=tables0()
        z=np.arange(0 if h==1 else -nb,nb+1,dtype=np.int64)*Q//nb
        lo,hi=z[:-1],z[1:]
        if h==1:r=upper_sqrt(hi*Q)
        else:
            rr=np.arange(nb+1,dtype=np.int64)*Q//nb
            c=C[h,rr[:-1]//(Q//F)]
            zm=c*np.where(c>=0,rr[:-1],rr[1:])//Q
            order=np.argsort(zm)
            k=np.searchsorted(zm[order],hi,side='right')
            r=np.r_[0,np.maximum.accumulate(rr[1:][order])][k]
        zmin=np.maximum(0,np.maximum(lo,-hi))
        X=upper_sqrt(np.maximum(0,r*r-zmin*zmin))
        divs=(-5000000,)+tuple(w*i for i in cuts)+(5000000,)
        out=[]
        for low,high in zip(divs,divs[1:]):
            left=np.maximum(-X,(1000*a*lo-high*Q)//(1000*b))
            right=np.minimum(X,ceildiv0(1000*a*hi-low*Q,1000*b))
            idx=np.flatnonzero((left<=right)&(r>=zmin)&(r>0))
            if not len(idx):
                out.append(np.full((L+1,2*n),-2*Q,np.int64));continue
            u=np.maximum(uz*lo[idx,None],uz*hi[idx,None])+np.maximum(ux*left[idx,None],ux*right[idx,None])
            v=r[idx,None]
            # If B bounds p.u, v*T_j(B/v) is increasing in v; clip the cosine.
            vals=[ceildiv0(u.max(0),D)]
            c=ceildiv0(u*F,v*np.where(u>=0,g-1,g))
            pos=np.clip(c+F,0,2*F)
            for j in range(1,L+1):
                vals.append(ceildiv0(np.max(v*G[j+1,pos],axis=0)*g,Q*D))
            out.append(np.stack(vals))
        return np.stack(out)
    def striplabels0(p,m,t):
        def chain(i):
            u=[i]
            while u[-1]:u.append(p[u[-1]])
            return u[::-1]
        z=chain(m);d=len(z)-1
        v=sorted((len(set(z)&set(chain(i)))-1,len(set(chain(i))-set(z)),i)for i in range(len(p))if i not in z)
        need(tuple((a,b)for a,b,i in v)==labels0(p,m))
        need(1<=t<=12)
        return len(chain(t))-1,tuple(chain(i)[::-1].index(t) if t in chain(i) else -1 for i in z+[q[-1] for q in v])
    @lru_cache(180)
    def strips0(n,labels,axis,cuts,nb):
        h,dist=labels
        rows=striptable0(n,h,max(dist),axis,cuts,nb)
        full=np.full((len(rows),13,2*n),2*Q0,np.int64)
        for i,k in enumerate(dist):
            if k>=0:full[:,i]=rows[:,k]
        return full
    def capped0(V,H,t,n,refine=True):
        W=np.minimum(V,t)
        if refine:
            # In every direction the opposite projection is at most the sum of the three largest positive projections.
            U=np.partition(W,-3,axis=1)[:,-3:]
            M=np.roll(np.maximum(0,U).sum(axis=1),n,axis=1)
            W=np.minimum(W,M[:,None,:])
        return W,np.minimum(H,W.max(1))

    @lru_cache(8)
    def adjacent0(step):
        Q=Q0
        need(8<=step<=256 and 2*P0%step==0)
        p=np.arange(0,2*P0+1,step,dtype=np.int64)
        z,x,h=point0(p)
        low=z[1:]*Q//h[1:];high=ceildiv0(z[:-1]*Q,h[:-1])
        v=ceildiv0(z[1:,None]*z[None,:-1]+x[1:,None]*x[None,:-1],h[1:,None])
        v=np.triu(ceildiv0(v*Q,h[None,:-1]),1)
        v=np.minimum(Q,np.maximum(0,v+v.T+Q*np.eye(len(low),dtype=np.int64)))
        return low,high,v
    class RadiusBands0:
        def __init__(self,d,ml,mh,step=32):
            Q=Q0;F=F0
            self.low,self.high,self.U=adjacent0(step)
            self.d=d;self.ml=ml;self.mh=mh;self.step=step
            self.l=np.full((d+2,len(self.low)),ml,np.int64)
            self.h=np.full_like(self.l,Q)
            self.l[0]=Q;self.h[0]=0;self.h[0,0]=Q
            self.h[-1]=0;self.h[-1,-1]=mh
            G=tables0()[1]
            self.last=G[np.arange(d+1,0,-1)[:,None],F+ceildiv0(-self.low,Q//F)]
            self.first=G[np.arange(d+1)[:,None],F+ceildiv0(self.high,Q//F)]
            self.tighten()
        def tighten(self):
            Q=Q0;l,h,U=self.l,self.h,self.U
            for i in range(1,len(h)):
                h[i]=np.minimum(h[i],ceildiv0((U*h[i-1]).max(1),Q))
                if i==1:h[i]=np.minimum(h[i],self.high)
                h[i,l[i]>h[i]]=0
            for i in range(self.d,-1,-1):
                nxt=np.where(h[i+1]>0,l[i+1],2*Q)
                lo=(nxt*Q//np.maximum(U,1)).min(axis=1)
                if i==self.d:lo=np.maximum(lo,self.ml*Q//np.maximum(-self.low,1))
                l[i]=np.minimum(2*Q,np.maximum(l[i],lo))
                h[i,l[i]>h[i]]=0
            self.alive=bool(np.all(h.any(axis=1)))
            self.ceiling=np.maximum.accumulate(h[:,::-1],axis=1)
            self.floor=-np.minimum.accumulate(np.where(h,l,2*Q),axis=1)
        def lookup(self,i,r,s):
            u=self.ceiling[i];v=self.floor[i];N=len(u)
            j=np.searchsorted(u,r)
            k=np.searchsorted(v,-s)
            return (np.where(j<N,self.low[::-1][np.minimum(N-1,j)],Q0),
                    np.where(k<N,self.high[np.minimum(N-1,k)],-Q0))
        def cells(self,a,b):
            return slice(max(0,(a-1)//self.step),min(len(self.low),1+b//self.step))
        def box(self,i,B):
            a,b,r,s,m,h=B;z=self.cells(a,b);n=z.start
            S=np.maximum(1,self.last[i,z])
            l=np.maximum(self.l[i,z],m*Q0//S)
            u=np.minimum(self.h[i,z],self.first[i,z])
            ok=(l<=u)&(l<=s)&(u>=r)
            j=np.flatnonzero(ok)
            if not len(j):return (a,b,r,0,m,h)
            a1=max(a,(n+int(j[0]))*self.step)
            b1=min(b,(n+int(j[-1])+1)*self.step)
            if b1>a1 and a1+b1>1:a,b=a1,b1
            return (a,b,max(r,int(l[ok].min())),min(s,int(u[ok].max())),m,min(h,ceildiv0(int((u[ok]*S[ok]).max()),Q0)))
        def update(self,k,goal,remaining):
            # Preserve the untested side and every residual box, including boundary cells.
            keep=self.high>=goal
            lower=np.where(keep,self.l[k],2*Q0)
            upper=np.where(keep,self.h[k],0)
            bound=goal
            for a,b,r,s,_,_ in remaining:
                z=self.cells(a,b)
                lower[z]=np.minimum(lower[z],r);upper[z]=np.maximum(upper[z],s)
                u=min(b,2*P0-b)
                bound=min(bound,Q0*(P0*P0-u*u)*(1 if b<=P0 else -1)//(P0*P0+u*u))
            self.h[k]=np.minimum(self.h[k],upper)
            self.l[k]=np.maximum(self.l[k],lower)
            self.h[k,self.l[k]>self.h[k]]=0
            self.tighten()
            return bound

    def verifystrips0(code,verbose=False,trees_only=False):
        import base64,json,zlib
        plans=[
            [(12,12,1)]*4+[(20,24,2)]*4+[(26,42,3)]*5+[(32,58,4)]*5+[(40,92,5)]*4+[(64,120,5)]*3,
            [(12,15,0)]*5+[(22,30,1)]*4+[(32,50,1)]*4+[(48,84,2)]*4+[(66,110,2)]*2+[(82,160,2)]*3,
            [(12,16,2)]*4+[(22,40,4)]*4+[(32,68,5)]*5+[(42,96,5)]*5+[(52,146,6)]*4+[(68,220,6)]*5+[(90,260,6)]*6,
            [(14,34,2)]*3+[(22,84,3)]*3+[(32,158,4)]*4+[(40,240,5)]*5+[(56,320,6)]*6+[(80,420,7)]*6]
        Q,F,P=Q0,F0,P0;G=tables0()[1]
        def fork(box,k,d,mode):
            a,b,r,s,m,h=box
            def cosbound(j,sign):
                x=min(j,2*P-j)
                return F+min(F,ceildiv0(sign*(P*P-x*x)*F*(1 if j<=P else -1),P*P+x*x))
            s=min(s,int(G[k,cosbound(a,1)]))
            u=int(G[d+1-k,cosbound(b,-1)])
            need(u>0)
            h=min(h,ceildiv0(s*u,Q))
            r=max(r,m*Q//u)
            need(s>=r and h>=m)
            span=((b-a)*Q*3//(2*P) if b-a>1 else 0,3*(s-r),mode*(h-m))
            i=2*span.index(max(span))
            v=[a,b,r,s,m,h]
            mid=(v[i]+v[i+1])//2
            need(v[i]<mid<v[i+1])
            return v[:i+1]+[mid]+v[i+2:],v[:i]+[mid]+v[i+1:]
        def checkleaf(W,U,n,angles):
            need(np.all((0<=angles)&(angles<2*n)))
            use=np.all(W+np.roll(W,n,axis=2)>=0,axis=(1,2))
            ok=reject0(U[use],(W[use],np.zeros_like(U[use])),n,angles[use])
            if not np.all(ok):
                js=np.flatnonzero(use)[~ok]
                raise ArithmeticError(('strip',i,m,k,n,js.tolist()[:5],angles[js].tolist()[:5]))
        def checkrow(k,goal,records,grid=None):
            nonlocal boxes,shared
            start=frame0(goal) if goal<=Q else 0
            stop=min(2*P,frame0(cut[k])+1)
            queue=[(start,stop,Q//3,Q,Q//3,int(G[d+1,0]))]
            if grid is not None:
                queue=[(start,stop,grid.ml,Q,grid.ml,min(grid.mh,int(G[d+1,0])))]
            need(start<=stop)
            seen=0
            for n,bins,mode in plans[pl]:
                if not queue or (grid is not None and seen==len(records)):break
                children=[]
                # The maximum radius interval in this group selects its integer partition.
                batch=max(1,min(250,300000//(2*n*bins)))
                for first in range(0,len(queue),batch):
                    part=queue[first:first+batch]
                    if grid is not None:part=[grid.box(k,b) for b in part]
                    hints=records[seen:seen+len(part)]
                    need(len(hints)==len(part));seen+=len(hints)
                    flags=[]
                    for box,x in zip(part,hints):
                        if x==0:children.extend(fork(box,k,d,mode))
                        elif isinstance(x,list):need(len(x)==len(cuts)+2 and x[0]==255)
                        else:need(x==254 or 1<=x<=2*n)
                        flags.append(x!=0)
                    if not any(flags):continue
                    kw={} if grid is None else dict(grid=grid)
                    live,fac,H=oracle(np.asarray(part,np.int64),k,ext,cut,n,bins,tags=tags,picks=np.asarray(flags),**kw)
                    if not len(live):continue
                    V=fac[0]
                    idx=np.array([isinstance(hints[i],list)for i in live])
                    if (~idx).any():
                        t=np.array([hints[j]for j in live[~idx]],np.int64)-1
                        checkleaf(V[~idx],H[~idx],n,t)
                    if idx.any():
                        angles=np.array([hints[i][1:]for i in live[idx]],np.int64).T
                        sectors=strips0(n,labels,axis,cuts,nb)
                        need(len(sectors)==len(angles))
                        for f,t in zip(sectors,angles):
                            W,U=capped0(V[idx],H[idx],f,n)
                            checkleaf(W,U,n,t)
                        shared+=len(angles[0])
                queue=children
            need((grid is not None or not queue) and seen==len(records))
            boxes+=seen
            return queue
        proofs=json.loads(zlib.decompress(base64.b85decode(''.join(code.split()))))
        finished=set();boxes=shared=0
        for i,m,j,spec,pl,sharp,route in proofs:
            if trees_only and i not in (9313,10864):continue
            need(0<=i<12486 and 1<=m<=12 and 0<=pl<len(plans))
            p=parents0(i);ext=shape0(p,m);d=len(ext)-1
            tags=labels0(p,m);labels=striplabels0(p,m,j)
            need(d>=4 and len(tags)+d==12)
            axis,cuts,nb=tuple(spec[0]),tuple(spec[1]),spec[2]
            oracle=cover_sharp if sharp else cover_caps0
            if route[0]==0:
                need(sharp and len(route)==2)
                end=Q//3
                for ml,mh,step,steps in route[1]:
                    need(ml==end and ml<mh<=Q)
                    cut=[Q,ml]+[-Q]*(d-1)
                    grid=RadiusBands0(d,ml,mh,step)
                    for k,w,records in steps:
                        goal=w*Q//1000
                        need(2<=k<=d and -1000<w<=1001 and cut[k]<goal and max(cut)<=Q and grid.alive)
                        pending=checkrow(k,goal,records,grid)
                        cut[k]=max(cut[k],grid.update(k,goal,pending))
                    need(not grid.alive)
                    end=mh
                need(end>=G[d+1,0])
            else:
                cut=[Q,Q//3]+[-Q]*(d-1)
                for k,w,records in route:
                    goal=w*Q//1000
                    need(2<=k<=d and -1000<w<=1001 and cut[k]<goal and max(cut)<=Q)
                    checkrow(k,goal,records)
                    cut[k]=goal
                need(max(cut)>Q)
            need((i,m)not in finished)
            finished.add((i,m))
            if verbose:print('Verified',i,m,boxes,shared,flush=True)
        print("Subtree projection strips: marks, cells, split leaves",len(finished),boxes,shared,flush=True)
        return finished


    def new_trees(trees_only):
        print("Universal minimum marked depth 5",universal_depth(),flush=True)
        killed=verifystrips0('''
c-rlK*|zH}4(1D`))II~_OqOoi@Nyhs;;`a-@h~343dyQ*v>ww@}H9(27?fi0P*S1pV3{WlY^5x{rNKtr)fUT)AjUc@^G3iaGG!b
&eL?7Z@JFy_TT8QCqKgV1gHP}`@jGD=T^+$%EPTZoYw#QX-xi#e_3<HzYjjkaQo^0^^p=JBV~uUq9il^|7R6c<CZE$|9U|D|3~J$
&{ESo>5sqBcXaOu!soi=3O<&scpZ<T!_V?ugJ!JFVY?FKjq<IHpc}osFnLSVi<koG>xhr2L2HU)G#>xl$2KWQ^kyL+@}|)fY;;TD
i4(Sb9B9sn`g(s{nD<>f#J?wv%Xtrw5rv$|lU_hZ6zUb|poEhQdp%7vjDvGtiK`+xi<u>tYcg3Es>Uo_nrI;*vsUHF!2Y%r$A%()
Yc@yt(F0zrrL0Gf^61g_mnRe^ZDT1FjYjlkav$>m+T0g`CU`yL&-=ODo|r(B3%{1%mXvyYnH;12CVzk6_3so9bnxez7-Y{{iofsq
tB)(bKVkd5@^KZE4e3-GgLhY=VSIgi5N>^G^bx*;pvg*)$46>@1hiT+rGqqK%J22#T4DMP8=9zRK-Ze^O<1Z(b&Q9DzwQ<Cbx6jQ
ApXi<?%9=RT@J18`l7B&iLsDgP&$%>uh-{Uqq?)KYwl;Q@jR8iA#XF$keJ`7|EGMI*-)bKi6m6U4B4<bM5tw=h@TFjv;eu7$QqIh
gJ2>%gd8lvV;XYphg9~ZKMA=YEsT+l(gk>l_pdzn0`jJes0xj`a*t1j*kjZ}Id<}lHWVoJSQDixE+SP?U??Pti2YMC;4}#-g8m3-
EeSJVR1UsM#2Qj8G)y90oAC@FwnN6r5`mxV*sNB`G?R*edHk5?J^<3(Q}AU9{tSP~leX>5_4dEhpK+S*J6ES+kDagQ_Ed523rgEv
w~wXRVnYoscwl+1<X+jpY=_+v(Txe_Nmh!3YDr2h1ljjdn?-^>jG#a<_vqJ69`W<!wu^Jaj{B?$U#v`V^0%(Be8?AlWY4+I1zacF
v_-4InK!eu$X81zM%<=nULQPbxvPLC{JZ$g9APS8J6Mv`Jn6mr1%j<6eJVb|OF4@hf~EcE(hHLEF5Yy{Q(d+tpEr@O1l`x?Yd|xE
EdhS(|8f=V9a^Rn8@IYM0}v4=%)?Ixr%x?YwZ~LR_mPVy2_=F8%ji`Tg-sWbnI}R^SwrHtv3yIaZoEo@FP}K2`WM}1)qbWl?3Ajf
daay)&%&zmB1Ok9F-=pWbvu)qv?|STeVN1KJbf2m-^JHPi?7@2t9kJ?{lJsiawY?ukxI)h74r<fu<oJON`lo0w{+7M&zq4~lGA~%
$7ct|;qojkaV7j6NT-I#<WRUis4O#A)Cs)Q&$M{NGzHD#i;D-3X1WIQsMTVEiaeA>3ypd8?QdE2mOUYg%(kbwN&jC;exAkTgVc`-
`_MP;y<{BhOz)zJ3)*D|i2KScF~q_%;ww_PVf;$*VVIg`D5b_O7WE6X-s#~2P)4_w?FVB8N%WKM2TzC4YO7x|Q|V4cak+%FtP6L1
?zChqEeg$+n}%goZEi_zX;q#I9s9)a$sxuI4m&1Lq^!Q>YyGSD+`gPFPJLuhraDns6E5%9V|)fR(#>g7QM*W)+oJ`pT)n1JsCPQ3
q^NARN&60c_>by)Hr~C{p@RNWO;kG<%DGzJl1gVC)uz?1i{@RCs^r`(<&)0wc1yy%h7w)()_ZuW>n+`VVXTcbq4B)2oZ;!3r{4(d
n_8N+OD<nC_vP9j<aK%do3IlYWK@qi+fB8(WQH)5F_Ab@DZufKM86gEj=`#78*5?<3k#}k2JBs4EOYdH;}v!Yr|G0}C*1eK_rMrQ
>2jVmv~ZLoeauwYpl;thH>7J>Q~R=7a`vG$RLX8(Rs-eP`gY2ZT4CNORc>AMO9hS8^C}z5*VLx5=VW=;QElm=QLntBS6;Bzecd4%
-j9Dg?rN4g9<pp&{G0mgQb+65Nmh2ym)$G1VjlUbS=LhXAb9WgWld5S&2p5v<iE0`c7~gj-K<Aa&YQZ)OWV|;A+=x4N$OOa+E3&4
(`n;}jQ((VExl!b_vQ9gDt*dG`~s=87YFQBcKX2g3R6exvf~G~8BL8O3zg%3t!g+8Gn6ji<tMPiumbv)z$G-05D9F9i(wlCKo!wt
CC_CVl2<Q3lwMG(n=jAbd@9|GqS9SJ%W|F)l}qp$d8$v!2k^^-1Peld9xJ)&Bzcd-Egpe!<?jy=jRWj%0)KM>^Y|`zyv0+0AsXe9
-h8{c?ov$g0#kszEV=t3zhcMZh(KvvNo)`OT@d+Ak2VgI-tsEV0?^&Ui87>;gUKtpCm|VE&)jrs2NdvCTvK`F(@53`Zd@6@sqRKs
xvdm$rFXnE+>_6|((IRr)ncl*PPM&Pr=o+1=Rh#B9vxX;V#xWU<tE`lJWfr$qPFySwDTm9o>A}Bullp^ezi+dov}BEnV*QzKSJ+)
Q`asq@RN{wuu(ZG%M0IM<>P^t_Qkg4Ii`Wl<Q7-K(u??XzW&~mP2vL6$|N?T&{sSBX&iZ4-=%d(EmMxp&vQ$j3XN`2Z7x?8V^AS-
%v4{CxI$GBNL7??c8RN~zo$FhK0L?w+1{XV6{g|V?u(w3FjjMpdP7eg3DxCg?cb_&4?gHnztde9Gndy+W_s^yIUQ489#KyBw>wH)
EaCF)tmO)MVUjA>7(M0X!8p`JPC>^}(`kS$=?%xQ#jVPk%+EfnYE#>zr(I(%<My=Hwz4u^L*4FpHi35Q@NlkAAD22bq;CA)@A#UJ
(eMd9nq;Y?K6S(XJ_5!e0S8|9nGqL9NKxT&n1LiNK^$Em{Hqm-T@_!8aq^2R^HrXTOTTz$z?BTN!)5jZ>XD|2*YN~_AMTIF_kfBD
g$6Px21OFVOE&@0XZ{y>tg8Xx)5H;yrq84F<D=w_Q}Po@YpUyS)*BEzfV4yJ7Q5)x{(K<wDiV6*<UEi0%SipIO7)CGv-4?NtfaQO
p~8iXCtZpE>;Rxc5ozTi7QLd#M%9j<3Kml`GFo~-Gh8dc$uTJWTGuwYGg=L2wzz8IE`HVSpe)7mo@n_Yr<!g38g2vww_gG1zsAYZ
Fx^UemEM!t8bzyZsN&z!tgF`r8h2AkSPHe%y~k?l3)ZyXiP|)D*_zXC+)=4L(6d``=J)bI-oTr-1HN0E;~Q8bfwy>1o7ddWOSq>S
Vh=u$y8+gCzS?`vHaHcrXvAK8pr$|CNtM{q+)AQbYh8TRkE)(a4j8SDe$d!AIHE(4nfrir4z|jSzGJYrWAm0r`Iv)bZF+0#Z7pQ%
-7!w=_EH-(4rU*<@G<PSxm0Vt3bEaM@te&TXQ$&o-?dcbkk!g-mioP?Tanw_8FK>%uv!k6UEAn+nF0DZdhL1%!l|yS*f=QfH#*SW
8NJnx>>x`vcB<XLp?r5I;<oja+eQj~Dh6LyH^#{{b)FT)clXX~@!jiB%<IEH@A7lGoE)6o>Cc~GI8E~{=k4do-x&J>H@e*ZyH|3V
PG@)fZ@eQJK2O2^^Y8!u@1I+-+jRJOAsX^XhJ(+%<tPxtCF`=1<-PQPuDR&3CwC4Eo%LAPK>u?UH6yPirvv{M8qJaNAY9y8l8^8>
e07+6JeMn-%g(uu2x8BB_n}@Qh>uheE=&aZ6+r;z?}3DJsXrB#4i$Myn0>W*_3hWEO8qpcwkaSiTT-FInN3T6xzB~1%(hh6hrXB#
Nfn?a^)9hUDZ_2bMqAd`R@Y9c!;mE!oy46+*0)yV&X#mJ0-<b<8>W^Oq`;99a~PxO5L#_AifPiFisBltG`qU+2$xy(`nQYEX}nyu
sg)i=Nm*6RhGjSNrfO+bo(diN#PG=>#tRNRCdTp9lloI9OxW2ku$apGk{QHnZsYQPJ%%>_J(EbeY|Ly?Zb@9we*U7+Jsnh1R5shB
eTP2$Cq(SsCI)$Xd~7NI+QemVdrR3xo~vIT@jS1CJ8yG}=<1?+Dl7@}8rr;b_eyoWrF$vjvXLe<o;Q{=JYDk~8MoZZPrc;Rsh|6r
sNmwdD&mi0CossU9&@&vYIDg9VJKrFaimg!;~Ncta=%r>HrB)z78X?73{|lZjN&Xfwao+EEg433<ez$oZgUH#DvH3-QelI-ee>Lq
u4PT_%WBElht^OjyMg!OD^ULJx!?EVaEl$&FBLRW&#P>#w)-&xdrp=Yzmri7X}>8<dU36bh4DVk?rN4g9<ppPV){4r(^E(5RAE&6
;dA1WSIi?{HOnMr>qdXCvL>l(?CFEdCI6KjwKLqL>}EZZa^BQUUfQM(4XOQVwz@^oPviB|Y2$~C{&09Ly=8y*<@Qx7eacAu0;#kY
2kcdL`oQ<@b;E4@Ew|z#$wKA0U#l8U!wfO%Ie#~5fk0m{&H0N#T>1dqy`bc3kRx%<T~b{UznsSyFTJ2tH(#E=`Bb_WMWwrdmgPJp
Dgy%D9_HYI-DAFakW~VlF1=;L-E@+?N8%Pg`V!2pBLT!4L3YK!s8PpTJoQmbeOJcR=daHwE`n%ofhF*+veD6Au>&#qZW$W4?JkJ?
rbioxNpE?n0cR_qZzH@s31ok1)>Mo-2uG%cr;4&dcjePa)(CD~8NR9RMpwD5JcRQqF*V%dWbqipw}ynN-a6IxULDi|hzp?brO_s2
K|bXC(Q=dUARectUQt_mJlc7ZNYAME>X!j}-!52i&e)s7%ul2OITyO(i$mv7sbGvcWs9=Z8>@O61Yk;$Gt1@xX}zJ9t>e-5gje@+
XIBYWZz~{l1zbBH6&RYKP2uoh$j~fu4iQ-zRY4$CQNGzFuA=_^K(u?cs}=lRYf!if({O9|Mbm%`3Psx+#2j{szuhewx*;EQsNd->
jBNm<c__&0U4lA%CKUHZc1IhquFeS@OqW#N!uoN#+1x6tVQWy{{lMbIa<bp3=`_HW^oC>D;yVITJ8@8|wpF#M?a|Y&*#PAKxDfEQ
Z#E44aRi${yLI?UfZ)eW9U4+Me(!gD&Bti?gdUk7#g9Ap_wMdEo*aOS{T*NTnGqMq%s~)`8Hh^x(4BCp<N22t`3BNR>@6_xRbH09
%87C5GVdq2Qi%4&%zi+f)u8OGw)k5;@!^LwHh3|V`1`!S=wJAJfQ6VBAx}49)Mu_4sFTS!AS|5tNYeCql+J>(`+@@_=0cLz#P^pP
`m8q~_6@NOUXOOs8@T$lIO^m)kGaxFU9L*?j6<_us?u}Pv~H;IF5^ij^FFe`h7LufmGfBiiXt0T`+zD~Ov%V-=>g4fZN@FvMop;o
W31s!t(Rrl`>)zll%-hS6D>dFRI{yL!;N6z?J0-{pz*&{q+6obm)@1x6Gh8xsN&Jm%u>tyDsNN1j^}bi?Q@UT(if{~zXP>t*eHZ`
U7+G)z)f}mk#7NW@8={edvBELyFkOW`OJYeh<JaRnmOzCa2B`lVC=yMau33$Ft(=QOQG>JR_FQDevXzZz@vGjL>Jz=y1DP6zDxcY
t$u(OAd0*A1etjdNas@P+;8Kdqx&{*d77^Y`s@tO^P$uEwd~z7RIFaU^}SG4>F464AlLo+bzHCSN}oQk@#X@9b=wy6)NeLVoyH&c
P`1(LK7&qk*98RpV8`n{J(}F!exMupo|(vL3CQ%J{MVc*&9}Wj3H7=}?Kj<1uD8kv=<30|<^7z!e0?|Yb2qz<)oLSjxAi|2-mj~N
<YbyU&x+!^JN~t}1@<TA_2K&W18zS3oZRWppJ6yn^DX1;*U8`b`T{qy-2S`QahXnMcl&R=V<bKg*#7hH|NifvTd~`0_<3O^@)(JO
&z$Wjc*G^^vOt#m|7A#v<Vzimxv2F>3{z2uM(jm-#+(dvP5$R9fCoZ+=rUKIJQa7<0|b9?%_;Eg1AAD!)Y;98aPtr+EVXM!8GbMY
ZKJ47jMqDZV7yB8i-05pr%ns5;vGAoz#RHMN|7?D_ZMlT;$7IrFAwwNsB1qr(E6FG_arP2Pz!UlcpUGQ3bo@-<^#pZ$m%S6vr2v8
pwdHdwK61ak@<|(@HJIlgMBEPfi0X>l12i~lSnfecx}5sX=-7%csI9>oQ01vXc084k&($5!xgnUp|3v`=@w#ltjkrA+T#ABdhbsu
b%%)Th${`&E@?zpa%|p}DaS@owxwq2*yzjJw5pMx+DEn1JZUT|;l{n3L{o2IFpg>7+i}tnv1}XSIWsY-H8EB}7(-mrkFL>eg@A^%
7Nf@7cK(+~w2c=<ap_6^vDQL0?QiG#p3%OG^8&OHwe@e5&tQ4op>3(Fy&<Zx<68_p-Th59fbFc+^2A=!>X>8IlMC9dH}vLGzl$jr
H7g{ewQS7+D)y56wHGcXXr0|OU4r{`4f;jen(~c1s&{g0PN(PE;YbbMm*_BdkLFiN!`_zc!Q^<=l{Q?O_2mcH)zWFz05;OBEj~t%
mHghTXb=V*pf#}7PG`Mc(0^Um&Yz&x_HvCFyCzuf(dbvAYg^*$Fv6WI)kRr}EmZz3rXNPj_Pr$KensW#aEq~S*Y4UG&|_W`yt$2?
W43Ox)*9{mPg-q4%PedLR_!xZtfK1r0`>c3P9Fh{mOLTlLOBe0Y)B!cEHq%h6)6`uiMU|UJH4>7OzkJx%9oli+l6tF?Lo9ssqLDF
P51$oe8`;jAI}>xYv<IlTWXkeoc?}d>iFx*rtI+vsUI;1y<OS8<i;oRMn5`l#&z4%YUozBU#kDWHh)w1O&t$e)+9B#OQ}lr;<8`9
lBZ4<<7>|CQ~&o4$LJ9>mWImNG?<iM*5_;s%Yl!;colhAJ9GGTw$sL|jDwHSSJ(WG71?(LKX-h;^Y@$jp{c7q^^4c2f7^<Ev{)?+
*6;oGV+0-P0ma&(av!6-uJaAMB>SdDfHy~%L*wV9*6rbtx@O;%<ZrTozxr_p`{|e1P#fC?lj&alHmQ3_RNK^{TiIc!HXrl7`=*Nb
*{36=M*I5{b%KEJ?~mO6zKL|Rk`%v*&$gej{pSW)%^vfzU^DmnjpS6MCo`*C`j+_b{?2(ab>xYDsRyT}IVShmO(snJ`+IP>_m=lI
BC?lllYSH_+dE~ONKymz0^)B3@yBVe$WeTMq3=T$qOy~Rjl{d9pUu_o-BZ@%d+wJ&_tkjq{ycp4`qkWeklKtr=>}b`aS+X>TB)tA
NntrxXgAH8y;gpgTTr9l(;OhsBm11D4Ij8Cc;wXbj8JPbQ%gWtdIQVe&dTj5BaWa4`)ZNtbM|?mQJeHznL>v(;t^I*{no|1Y4zc{
TPhr(?iMY*`<{)t)ZSgbjlYG?$B{jy)O*ap;WW&zh=0J~Ri^2~@chRMV)n@+^}X}@_Y;NXyP{$Cl7M|tEI!X<3g47gmbU8FTS+KE
D85z_iqNAKlu~saLWvy}O~Fe`d5aO(MA7`p!EPk)fmanRVT7W%foK?@aS+D%2{M*5^Aym8^~uBbl!I!ugjM3HRUgbt9%PCSMd#z^
RY#d>d1)7w24M{?p{z=wsEQn1h<sTSL`_ydISOn@De1`3fx~=L*ftqed{w+rP1v}yOq5ZzR&Ge%ArFQonMo|4xT~-Z3gokemSP&3
^F)QlK>68M&EmFx_YQ!k4KXQ~MJ<|G+NQR738`sOBS0l0wtDh<?c`OdVk~vHNDrG}*=`oQLmS(|iP2>xc$6DNL1~ObQXBiDoGOb^
(SqvP7C}RZu&Lym8mc)lS4k0l&7;n>qzZ6J!*U)iC&xqe?0c!44y(t<sR%YK`ab?0<yN#};aa1|%JR2M5-TaxB0(tpa%#SU^^9#o
H|~j{+=VBL$k!Eo;5U(K1&s4LMD4bDT^o^*&!<7EE=p8~NmNuadrl@&ve{-H)at2LEw+tS)?%HQOByk1f16}%v0C<%sr@W5l`PgE
)N3N7nqv3MEkH1^k92P<v^9FmRVxRT@>VL3)98NN^Jq;Z-a39L^wk-(*J<n=Xj&uM*rUg`CGF#fbhV+K#)50z9}u^{VgI3ZUN?<J
g&kXK!%FPB7VV|qFR9z<(C?V&_AvA`<)dVk^;4^!ldmRtZ7pBF==!ITY^^+1w-#)(ds_5oi<a)WH(PC0*X@EFf4!mBu5I#g+a9&7
uzK#_nzw6%_kw}l1c&AQBk#Ie$t<YSUG4i27Ux3NyQ;P8P@7X5y^glr)%42qq!w%2SM6B$d%K1|q%>>YU2i|{v}z0guC{iT`=NS!
X5-7&05!IK#mR^Hj$gYDu-H%T6Z5q1NqR#hW|R7A)?;;RxMnTf7ej6Q1jH+U;G4Lgk~;paxB7<t?&E*Td&ggwdQ2p>;d@K<?~}1D
$R%H0_CfmSd%OLcT8rp0e4tkO#Q8mb?SgG_bw1HrIVMt&s^+O%o6`)M)Rs0IzIU_notkiurVYm-MULByo}Y;5)r03pYYzB*blyv9
<*CrI?rk){bnH?3pf+#N-|<NLf6IAx1iRyFqisC;!w0tcoBB=trXDkOic{ygkfEh=^Ri!&^-cYz9wapdC;!A=eUAjcpw*vvB=pz1
U3^o2<&oc4ZhZPt!gq|mym8or_2C2iJA7t<p1*1?3?Jwk@t4zCd(6-rDtP$118j8wy6aedQ@{G@D|5er#Xg13hkb8Pr$E?x*Lh<X
3ne}70q@3>18{M~yC<5KM}piXao{`>4lgU^!>Dmd=r}rn8XDOSvgmMh7`<WzkoSg<S67NS_v$3tGym?{N`;J^nuvAzOX9$QOyEGc
zF)lrkE@MR_6#mJ+#gNYnI&XNF?8KKaNX$hC{#&qK^VN+U~h47FhKykmHS683~lo${rJ!Z<H4fT1Qqe!RmDImL=h?kyb(qcg3fUY
`G`kEq@jes3BOZuf+CK178uYnuOUMM5>|Aa4hYy1>`*=2?phZqsYA#w({OJHOIL;DQcSfH1s8UtxT_>mN?mM^2w9#1rTHN%FJ^vM
B@Kl!3hO2cn8prli;Y?nZ&8?<&<&NPOq4Wz477?UZJv$N<^?iNUV|jHZqi7nlvR*MXb*G<eF7bJd6$`nX$=fpGnM6>TqCG>g@Q#?
UvcwWBGxsc-3l=5ZE?NZu*zEEhqWN(wW4CH##xnWTDRLa+F}phZI74cig6ivdP$=5D93dBm~h@YCS1QUEysQ85mQHk0BR_YTmcoo
g65#aDQ!Xh&1*wq$Cz@YCE~j`j&0Q*m9r`aO;;q}3N4DJwrDCn50z7)Iuf#^ZhcIb7Cqk?Nxdp=9*867*<x?EBT0ig5@YY!QLVA(
<QThkIm-ys^%07D#}01ix5o)%F)mySkC@q6mQly6;yty|s9&mu{n#Z2m@}HgX0ik}hzQVzZr_T1-=sw(b$M-!E2|i5c72kpC^}Nv
=~rb?9dQAcb<H-BGQ4T*q@zaaIc6N--VtD2Bh~e*f2$RvMzi~>cvO}V8dbKdY9-tnJEdb}7DbfFzB^d0F)Mqlz`Dji*>I)Sp?;{1
|7DS%j|*fGwNyTzEaIi<Vy(+|W1DPTtDQ5qWBk4jk%>RW2J3Ar>>W>WoA{gF#+s<KecElKBg8PZw}bbxL%Q2}$4RZ+b*;1`tM*!|
Bab_iogJ?@4K<RxJy+fBJCXfX*XC<cxA%Md@0|DRw``Vg84I`XiIE}(q!+GOece9fmJxt^c-FzLsg-NP4ZH?nvlztv+Si<VXrPa&
835`N<C^|G0B+M?2EfqL->E;k`d%={e`gGXFFyV@W8^;}j>unI_OC_2?~ytlvQ_4g{om9hghu$p@tt-JBcUy;TBrP`RgB4dHwKy-
PQNzR>Sk@8_O`yvLA9o1xB2h1`F*#zqW&0h77sp;#zU@Cjwv_3cI@A2dw)~Eseh;b^_xe2-FP4Ps~3J<>h%F>`vdOh^mB5jKYxbd
G|jh+w_hg@r|AMW*1i3Auj4YE&hGZ#c;jXNgf05dzyJHce{RM6Y5IXDCN73m6k*1un5+oa?8*OJ*R0E(C?32P=$aWITP<d8h;Pdx
=K7zjs2O=BIUV@7$Ut%PuCG9`?~f4jZv}&WJeMn-%MLhp2rtP>k!um)Stvk*$}kFf(5?i61ZygSq==<MMIH=YIEOgX=he4gpDM*5
rrH)UTMNi>>Gd@TuR8K;0W2kCwxz;8^u=)a_;FCaODs~Deh6`bOMM9YiioW$)L|_Es~nb8izvEU0Oh_xBPeZ4dV<3!pqpx(T2jjj
lISPh51tO8)h45uCf%thUWHoPT-U1HDcrpkAL;R2uG-Wfg9g1SDXXg4uxumlWOaWVQ=wy@7(O|~c)?-E1UjIUuJxx#xqET4IF(08
t-&HaDq<|~_vcOMrbcOHkXA*xJzAiQ;A$m>dZ&X*ippl2wC}Jj8Zv>N)-N3@=r7eowR52w*I4ux1jk%KH5uj|-bN8lrT{z69&fW#
4JEqnt@mnh!wsanFO0R3CN!QmmNUE%SHN%t_DwC#T0L$gkB%uq%yJf3>0zo#w1{7jDw`n;WlSWFR0?o>BaaLK9ajz8SQA@VSWs;<
Xt1eU;w(sYlNV|_soV+oz3@FSDHfNxg`*tlW2V9eb^GSIAzjOw+LzUmvk$GIQg#C$@1sEZH_Erv3bR6~mRlG7Qb8m2>QPDc2sloG
&Bf-$<CSQ8*c;bJPQNH$cAw<&ys=0PQpZD<O^bh1e_iTmojS?N4*IftrB=)%Up32GY90jd-M*|z>Y`bWGMD^UcGS*rld_xjNXmIr
H+gBBIy9vAtJ&(taX*dMPp6F^GWx^ewe*(#-Iv=}sq`r$@e8EVUL3Gj+35q{Yl8bwQFi>mHlwMLWTA50Z&eMaVSe3-!f!+6JL~sf
hT-{-FJ6%1(g)z~1tnL5+!eitl-zcTE-QI1(~!J+`JwcJQr&!c{^nEZUKEw?0$P^yl&GBL@Ntej)hFdwzIl+fcmt-GL3Yzg@*as>
{OH-c2l@R0qH%!TP2g`XU>@J)j<<N~FGQnU(yOk|C@z9%Zh=Kt0|(*gXs_4--Fd34=db70-UX50^l0NS=`F9)ECAgtoG3#oIheen
dlHgy^~_Bt)orT^o+`=;-IY%xStGb{W%#DL8(rnLQoNPk@zQWlKJ!YmUm{kEsopx(_FkQe4kDfd!N_`aWO<1p=Z}_~ga`3BHT8<x
(&N$2lSFz(y;r{sV%nJ3E=hI9-W+CrA{Ei#p`-r_82Cx_kCfgsW>0Gj8$QQ02m*+dLsf%Wh>&fA9qQd26^@XG!p<%nEr^{5+uPD7
oU1Mz&b9%}E5^Vo4A(~C+;|lPQWfQ!UE(V0|IFa@^`Qan4T>#8!CD84hmJx0EW)<-3O}k3PusKf_Teep&BH^4)7@p6(xT`7w$y#?
j;gStPH(r^Sj&5bX0;2k{fVL9p`)CFjRNYHHNckihGW>`hYFqCXH{)#d-Swx%w^o3*4kE9rfrzn-E9Kx*5Tn?pFS>iuh2pj@BNOi
`566z&`}=}+TiZ)IG!AUi~Sv6_n8qFM@UiOahQRqln>nrmpYz*c{PxGh99rRj7OdP;>vuLr{dBt-WhNu1MP5`{eXI;LD?g1ajJTP
zz_FF<9o0i>KB~|pAWD&@*;TYCLsFE{{r<S83%+<6GupzK9ACmkCHb|$xkG$sjk0SZ$Rt-(hj{_?4nou^MTB(Na&4|^E~D+BlW8)
)iVyw&ZkQENYlEZ!i9_{U5Wqf0H8w=Y2_gny`soQ)sCJD7E>}ZT6#b;Tr0rIF(~|6*EYE`S`BBmxN71qe%0=vEXDGkX!#+hnr;0W
ZUh6jUjgX9#>vt!-Aa0u-jmrHMXPP7;@{G&tJeh@cT-7N3boU{$7<;d*0kS=+B9_8n$vFFQK>!9vs-ZH_wqpAz?-%MzFV8)8(1TO
w|GyR*WAxbxThOp4?d8)0oHiF+I!A6I2EyI#9n-$ra#(AmDthTN}^k9U3}G#s-8;@7_E+e(AYOPqC=3G`+#%~w#tmYW3abl^Oi^X
n1f_(dTZ-#EoAK7F;49EQX4c5W*@ciG3>XwRBOEovE6*}o6Q$zr{h20wN&Mh)yiv@`n{)Hk=xrDa{~vkS`L?8+vs_j0s1(4?Rp8q
sjjQoI4JKoI?&x2z15EFAWJrOs@=e$e0L|}w)K?TMhbl@247b<#>q5wo)yJ+_s(na-Rn=x>%%|qXK=&GxsyBn`7;csX};yW{XF>_
V_)D#m)n2$N-ops>~8;!cO=8-DcFDh{onunb1UW%7rz|RF!kgMPTEK)!??`gb37pi1+j=+IQSFY<lN8Bl_2>9z=?9-!&2|i{cjee
kwGbRSB#=bi&pyZZ4>k>_Q`ucmuu)37@p3j*{^6ShFvK15v&4<qu*Y1XjC~_LE?|+3-3=ICVWPZg!Y#!mLAdDHr?SgOTY;MYbf81
!=$Q+W1T8>h2=5#QWqJ%cI~_6sn&h2oqOWCF*ktIc)9Yap*r?$>Ue?|z;Fpz7*~H1<tkA?a&;zuTT4B33(IP&_1*G56k++wFv6tp
lxhK_a3JQWR6x*WF<~grA!`RNjO+R!R6YcCx7DJ!-GdrXj>y{TOpe#m&Uj4uPU#X82}BkOG_y%dD)11`QLa)=5h%Bm^U8#5F{PN)
#@V|;s;iSJo#<+4z?zxu6=k7fLf9Is(6rd2#<#v6yVlk$C_u2RkbyZvqf#-EB%3VQ3f9rbE<~$SZN{;AEHpaLO6iu~DU){G9jL1N
c?>9f+59u&S+Lu=s*!gs8xgH?z-_9rpm7sL7hz-@8avbRY2m5f_DGlQF_X<T&~Hepw&&FEcQ&`1N4Tmat-K~aC$fA`-o)o1+8y82
IE|O*bCsvYNvH9wNKG@GuQjdu*($YavsYR((q(aKb*qe0gNFT*9!05uZTI7SCdzNXnVoB{97k2^&w+X1;ByTjCZ394%G<kD24xLX
u@FD7QM+AvoXp-^zCa5VZL7I{3#M18VaL+t%dC6J3g|d{pjdlrdfSMCJ_mcnSv3zY+wuCAGI7IMBulNinh%<*=m^S3|6V;)pW&qM
IrQPAeU1hQ)m{qq0jXu47nObx3>G7F^c87?oHX=sQS}K7oI9Zq5c}nKi-J?i#x?X#(uVYQc^kJmuQ<pF&9P2@vJl}d4!eDwQ?<uB
JwkTdY$-~kTNe;PeNzza-p((YJ!<=N8NIiRJp8jJWO(f!IH&_{>q9W_d)8x=sy;KYIG?gS!?Qevs`nJpo;HKndxQ>dPxEaL+}pBv
-_SRyrR8>tZ-cW)!||+|Ss*@l)2QwqCzo=GE%O=CA$8(fOftJA2)lI_3N)hOS9-}AT@ve!0S=9~=X8EZ`n+Npue5wXd0|SMs<aBr
^TlbghU@7klq0|AB&}cS&rW5nX(cUdeS)|D_;%P~m!G+GI#p~t?fB3W-hL+`d!?qQ6<ePEe0u8dpawLZg+U{%Gi(QGZVo$c)Tbf<
p%&WPgdV>ybr)LM`zS!iQ*pJYPaDMhell+J5Ct2|NzHqekr??fg=K64`qWi}8Ib_cCxwH6h_AC`$?0(gvO;hw&xd9d$AKKej6}Cu
0VB!|5FkEKr-xwqwc?<=h+|~6{{`*$RM^;1Xiz|PxFRf7PjBg1*j~t|+BxzKt-TB{>S@1=`c-Znnk%Bs8^|v<4)7bSoGVag09~N6
dWbL(9xoSDeM=xULkKk`2la(;E4wUYp>taS$Lf$KY#2#%jx0TE*44K?;9LJQqxNW+`ib{J{&pMT8t8o-=~Hg6^jpxj(H8rp?)0qA
7fX_3UBl=CP4nm3NB0XYdD}GrR7!kM3U{ElMG0wjEp64P{d~AukVv%tUK$M{xlyl`22w8sxwpc~m38JSpISx+022vr%-wDqyoOdE
W!S@WO<@7|L;$IuA6oC1ZM=}YiLZ`@eXI9mllWs>w6D#&uaMup@rca5U}ZdO#<7BRsQ$V~NhcoRu6tc-3r>b>L&9)7Bbtz7M0pn3
V&SOzdnoi5*a7Rr3frYCM{hPtd(EVaCGTv5EM(>p2^(P+9K_qQ@x9PUYoK*&7i1lGNUuyof188bAx1uV{rpi{eA7O{Hxh*2dVX`?
AJ}vp(XyY2C-}*?Nk0B2%GP?T8mDfDn>nsQ6TAKN)?Plu%zO2?e0yq_P5tBh`JT#Zt{Y1;nJKZIE7G^Q^(5pM=+1MWVAr-{2Y$}|
8`uJ8c^fq3y=;Mv%EIru;niau(%HtTw17J4#baVT*C3zntS_=q_K)WsbDK(i1yG$wcXH4eK=nryKvjM(V+l204zmsQkwlZ4p7%Mb
W3=Yc(q#aWdB&s%;+jg123m)ehySv`i5Y^NS@!0T!WF&|bTm&k4rh(C0Dlx5yE9gXB~-Z>2?Lp`qMjZlJP{luw3*zkFaqt|0r|@S
`$!QVtq@^R;zM`@-^`t3hgIO7$+0~3qgHBHIV5r&ULhN4y$i-&f1EDyElDw+V=bmy%l$U!ffXo>S61VtsKMmoRJC>dvpn6YxIyEY
ZGn>u$qkKKFHIiPP@9@x1#a*YsKnsf?9BZm&g*-`J=tJP4~tNz-LbZhO0(Vj^PMUk0@nd{75QBs6VHd<C^yjZ4ikhZdd5?^Yu`7O
ZZUP?YUqBd3c}N}viD@`$q_W|MMGy=9oMr;$Nwe%m6eNb-ZJxr_mE0kKzYP*Ep>(WiR#&W*7c3BR>{i>t+M^SmF=R_>5x8arEaU<
>!>$3My`YwJ!MQcd<6@Q-bK({1HyH#mmRgpP|wL&O6Hd(u*CbhEWu@(gYOG=47p?6K@*Q9PFwHUH|waNJ!b&TTX>l~7Np#&uCv+N
rAbYXd!qS5*V;=`T#5<o6_&0}?n%d2XXnbKWT@#<DQG39;n%LvEd3Hq<Yx6Qz<xJr9&owG)4T^kG4Ho`)>mfB*7iMiH)0L9@rtp!
2Zy=C(9TH>Yq**{sgic4x#KN)LJPqw)=7QsnL6z&=|w4zo)YwmQJ+&@Be0_@sY&xL+1gmxzdC<hB-J;RJzDDcfo=XoS{<`&%F+i*
9lDkMrnaY!&13W(!EdTh@5@l7CxY*wklvEItdXnV4kqpUAg$=_^v_3VRKK~t?KdO)Y2)5jfa{iewDJ8!-uT4S-TS-ho-YUdom>mQ
XC3g-spL$ou;ISeekUF8KT5~@zk8RUeJ#`|mByXgY+kcAb=WC&vsO)5Dts9444d$K%RD;{zYibC@4Zu@BQ2pLHA{7u_v8Ma)V-wf
C(g#+`o$!5+^OvJf$yCP(qs2Njg-`?C~sS~+%i0ec$eZ(miM&xI%FU<^R$&cakM!*n%cNkt-53E4X0s#0p#JnOu66w{g+{Q{^N`A
c?0gx^aQlKKM_dX^$oDc0?WPYTrznA=<bneNZ!BvP%O@)=t1%2eEE<LX@*iNkm)X<xFiocCQ*@V!U+%h6*0p^_-$o`I>~z^phHVN
6lTph2mxt`j2PBS|2Wzl=~|GGisY&X4%35uaRC}r0$hcI(+8AJ0^=kNMco!iRRh$e3!p2ZeyB9Wj4TEo%c0&Z!h;s4sjCegt_aB}
5(hM_R6l_unN4LrlGl><;o4q@yGr;usjmW3tR(<+1=6czzPBLBin+TI3a)DQNCKr+&LfN2Y!M{bqm7V&o_cfwT!lF_I#xX&vDBSI
(rf{nZ`o?U`Fo|;(xum4T*s^4)Y}zTa(LQTUBYP}SC2;Q(U;ZqsegFAx^}Z50tlfbSFXzC;~ISN9eEBa)fLOT<;r~B8>B4+6F%>e
YB1JL&e=!3_FA47I`A`t_f%d=q|@!Li;COOpwlFB16uO|Er+<e$`VB))1XP_m}zCjrCi;GUsuUrt#h$oDwtj%-XN8?Y^r&qb^crF
t2W!CBDJ{{o|GzDJIRD&Drh0LZJfpelt@%Nc`35seEj~_+S^Cass=E!+9{~LwmLVKnXb=DQob5&v&H(Z3)BD~{isvf#(n9t311k1
uUG-0lx#-NN|FZofYeuB)9YGS(ob#cf!6&EP3v~CM4K%=?aoxSJ#{e4tZ&^`7KM!j`9v=5y_)K6F+%5Er;c+3bThS68x{MbI(<~K
yK8jpmThd?5wDVp9oDn$yZzqy{e4Q8>=b8Wr_`*I{T4bAj!^f3Pl3Q@*KChnYf!H;wvs(W>Ze{In~ro{$M(|8C#H^vEL)NKw_U~j
^5h4#c|34`zkJnujK*W94h^aPFH23RF>OVwiuZo!f}Ed+zm=c+NrvGA-|N4U@T-qLd6rE()tnaZP<G?ggK+FYcw_3u8%JIbj^F*9
Z|Yw|=PzG<Q-5o!24w0>GePPdyl6Z*02iYdy`t+OfJF%kkY_>?FQt5l8MM@qqvd1>Mm%^?3ED`6ek8zCf(1{h1Sj<BB##5MQh^3l
0wIkc2N41qM2Lq*pdn-)=s@Fee>7Mp?dV3!m3K9qO9rKbRiZ?s0Xg{5%KQnk5>2^B>BmP2xj+M$grN=uFR3F%u`3ePDkUn8IZ6gi
xjL{XIl>Oh1IZlY&?O{D6ywm0VpTcwOzN%!PEtbPIAe$sXo9nG6eyAw>Ziy_yqu{^b(tPewSmN18PH7EM$9U)50MHdjn|9i`ZU-%
9PKSIfvV7?ies#rvPCZ0D-}#I(Oem`t#bUVkjljPcUxjtIW01r3~W-1Y}QL&NbuD1JDHQ;4c@5js(s6)>LXkRvAv+&!!29mPM*RD
SU`#OtlJPu%p876`QC+E(6QYlc*ike*37RM_k-ecP4cfESPo191Ga>-5rAY=!meqqO-(}!a!13>wfs#8!h(_jeedD#rHl>lvNh5~
ju+xEp>sT=s}p)zdCpj&#C1R)v$^$LeIK<>>}u|mw$2y$3+}&x3b9C=S2Es@W4Il4LBG4)7I-jVC)Yb5^7JyvXc=lc*9>J>pL@uz
881bH4bvB~OeNddWx!te7FwfxE2KC*f@cjvsSWZmbiME2uPliN*Me`VExR!uS-Vx)k0x8-{&v-DZYwmI-lN#A9j#Jbh0f`%(WJJr
neN?XC36har@B=S7$Uj!MA3Ftv(5Fi(mLSzfT68?B;2&^kJ1cRr!6b;1CK)=TsG)vCvJ%nz9pB!W_6qF_HRJVBkwr$NbRdz3|EI6
ud<H0Gug76_EEBbH#AHeJo{cU#<CR_Cka-k5n9`OgBTqL(4f8TeUaS$fSaeo-+J@(AZS7dPaVHyH$=Ml_2_5Q7xU+H<i_|NqhB$P
hOZtxFnZDlp*9)n!Qo(>^ULTwd=%>1hm7y_fy?2*pWVs9$({cE8HUp|-?H9*pZslcc!3*XZvWkDxlE_CyZtxb@lT%D$Nuy0|Nifv
TQQGdd*qkLQV5Ud-wAfc3Y>BBKj{^;1>z&{TqlbX$Q&*}<_PM`o4lZ8r~p1vPz~zUWG|As<2La?9c7vbkWMfth3pbNlbR--hKnpU
PkN@tcNrU7ha#8c_bTa}MbL>7%1P-35=;z7L4&++a;hqUI8{;un!%wkCP6|nto)GKrjuAL0>Bnn(N!db3G?ui!Rb@WRP8ZULaOqR
J2>D5V1OGMzz@MhVbcX<=84c!){yvZEZ>p}jQ}km#37*SXW(V(+Rv1Rol^Bwua)z|&$TcInerk<7v86e?qHwBi*f3jfln>nf_vM;
)6aCbhy5P*@YAYetzI1cF0os0A4{>akx4+q1%Is9MT5i?vZVARxNQSsYVgL{yBhKP@(;-?(*niZkGwA!Hu3Xjx63qqmtWuI*LV5#
U4DI+U*F}|clq^Qetnl;-{sd|yZpM$<H@<NJ)GOa40!k(MY1Q*d5w)tL79^lGiiUDSk}$fF|P1?TgNI%;N+5D^7clHyJ+l67T4(}
!bh04QA5owQPWgIBdFg*C}X|L)hU=7XL{4ds?ROU08!m_Mna^@eX7dG;a2kg-%W+j?tGeWubl6RXLzc0@TarC{Wson4^yJr=Ud4?
xJECaYZK}rRnzpwkR!@yYZoAa7vGC3Y&^3jr-oK?3aR?q+%7p4JqQ0!*ixxo#m%ztxvFylljkPLOXf+E6YzyU`I2izetBzj?e0}?
UH>E_xL7vwL3G7-SLNh0U#><3C|XHm_NydkVeiTj`3pOS*hVz6)xo>~MWsh=UA%UF5TQA5dC0ADmN)RFY{wr#NG230CQ4;q5k0ij
(?}!DR0Q=b(ACbwCvg1K(D8U1-}b1pmA5Ud2TX74IgePemX((4tF-n}gxm8>Uun@tvY4uP6T`u=h65jcNh%$+)`1gS2UNTkI;ND-
sIu~dmrKxT4I~|#T8+5By=1OWe)?!0sFw&mq>Ry`160yOD{1zSp*3~ZNkFiWgRGq1TeFb;L&{v4ypGH(Su^tbz)^8yh1!FO{*^=u
<AZzFYnq0cEtXgPE%i?Qx7&JY+v6)}P7^KDrjPncd1A&xSFO;zV((^QTgYMPGA^l|PwwQQCGp%_(j|$>Bx<#G|1qbHOkc=##rxzC
au1;8gz))Xt8)_BPUE>$=SBSXi$OcfIbAXHMsH7Z{?xY9vDMb)>_N{S?cB2OEj-_^M_gtyXVzdYXPmi^Q|x{ydV8lHb?UoKPDj%-
3hgPMb^FfG50nm;Jlg*DZQ6O5ocqqtV@aF~6GXO$WLDK_K1!C{M0WpRIpt&IEOJ6qpB#}B6nT#}PI%_#oKBF_M2>+<LO>%2fRqC^
=IiR5J)~(vJG=7q-A8yh4L?x2sgv(q41>}|7h2pr3HMWtt192F7FT1+Ie5A5L-vZfszW-wCRc$p1bkiS&x=sEgWBDjoggPPQ@WWm
(3XO_SH3vbnw%PjK*yADmzLE_vZa@><y&a<IEYbsls0;@peGMK&dnRoe>!;RB>T<emh)AyGhLCh@r0Jj>DjYfZO*+swfda@ALIRA
capC;LFrYm^kl~T%#G?92)x{cGeLa1RUtRz{qtgJAe7>gI(42Mb<(hh<SKihNX81<WV}#s$op?aDX`6(oxaNVKD>UXz_3nLPB!yv
ML8ni4==z6^!%GNDrxWodAZ0CRj#d&wi52k*A*h-wa9w>^D1J$2yI+M%bFx7a=-P&f<cG1+ZkNR1+yjpdtAb0zqeZUL;JFSp<ze&
xs8ols4)z*Duhvr<6ya_sL-HG18lD^9XMyTlXb;~(gIr@u}_wp0P=aDGo^Ibd$(GSTDh!i7g&{f1#Xyq>)nq->t?cIiPvK}s$OI&
XPnn>rCIe$rS^);LD$yKB3!H$|JjbdhEMEy%I&*!-YPE^QP_I<3~dYT$@gtQfdVUT)aCMpME^pfe<9Jokmz4X^e-g(7ZUvoiT;H|
|3aewwUFpP@bk5YzxMFg9{$?HUwim#4}b09&$5T>Y`(8OtO-={wTC~#9{#bhhuwVo`Gw|i$slE|;ZppcQXGV9;q}yQqT1j=E%vuN
r2Sor_foQA``XHG4_g_^_ApU}48UDxDhD0)f}0fjk=;AM)Q+aO<4o~_A^I92o#oMK-P^&`Z>!s4)In*5W8(?+mZi|LgYs%sA_F|@
fg-P&6$@rd6#d|}1dpm&o<a8|L%BQ%mK9L7bl5s%neFIx2^-cD&`)SDC_|Px-aAw;Et<qt5*iJ`$6=xMF3k%oz{0XsF0RB-FjQHa
C120wqD{@veR;gaQPbth^G>OBxb*%WMIGoU%6*Tb4sjIazDH3lM^W%SZu-S*(C=|n$J4%^vhI_Qt6-NSsUxiK;8@2}PP4{4>e{Qc
GTZ4$Y_GM(x*quXl}B-3&$RDy;Om+8^-TMErhPrrzBe_#o@w8k8sD2563?`o#rrjfzvl4Q9R8Zaf15e1RN`Mt`D-bEE#<GJ{I!(-
QcKzWR!g~XQ6s3B3DUC1wF=x?E?de{>ipiz6+jt9Ai5+0Huh%Gq@^}4w_l?Cg4+;g_HMl!(RxWndecIE-2z*X$ldk-UVj%bG0$b5
W_QUe7})lU5FWiibrrZ`C~sd$R|1!ws|b5pqr7HebVrABhk?FpmxkS(ytGy`_F(<0i-WN7qGub=FA&MMP49{@;l#GM@1aV)G?dl)
I`Q`xRH>?($r~)N;>^}LL_yQq6}T9+mKR5CFS}f7FRX0l7<Z_PGGNU^Dh@N{pDxH7DxNRZ{MyrTaLe;^x=rps_Zvd@5U&3kW;p%J
--PME+^xjF&iA=@`?&vc|Mix9-`JVrjh!>RVgi?90ppu2j|jmY&4m0MZo@d{xkmY;it=!_<pxKf=sx@bsE>CtT3Pr;jBLvqA**7o
Hho+CTlO-@Z~G5KQr1<#enPUcz0G^@`g?eOJRgWtl3#)nF>C?y4D6^e<2x{Xi#1^gTmSfoxtp(<C@`QCg&UR($^qw9a-f2yAPr6U
16KNmW5|yiHOFYWWGOFTdhCI>#0!2{ze18XuQdLaeHXW*@C;Gq(?GNY@+QSiFZ3d;_wmR2k-TQWD%16JY0vrr$&ZkXNbnc>)?w{J
PQmEG-iweZ%E$B<uuAfp(njKi(pTlf!jl~z03auT$LK5^yQuiE@XJDFq)<XmG!0?q?8VraFyk7L?=DgTO1{}Snr+lHh`Tt1-3~ui
ot(=DZsuffS;b#cZ#Xk~tALSyGU=0kda6?#gORMsaoIX$IQE4kJ1OsC60g$YP429zk<?v_5Db7kp4B2GBM)pAtnDi)hPbT|eMuT8
U=417ft4%N)Q6$~PRD?nbQFVRzYcicaoI~qm6XTu0Ur<%Pq0WKnG_RA1@pAkGY6k&D*sH|KC`S<v%cj9HQ(3Mw=sOLgK7VU+!!7P
cHQ~##YI=g%a6l=l?m3>e1usZa1zTYUwmh)?ICP!q3bKfl0^;``)z%$SurTB)5%5Oy6zd`FY6*_U8%g*f!N+aR9l$iT?AXphb;%$
${w&*25%^??aMnD*#h2Ui??`pVc?c}g#oA5_JB0Iw8RB=7hpgaui083qM;tBbu6=+kuXo*lk|^rXg-|jWea?28zI|h8L+lfYju<k
bXI*zvS~C9D$^LK<x9~-s@e(w)+isab_|%MlG}}xL6q4#;Tm9_aoHNxrz>1$p_;CkFnfqFvw*W-p@N{;3LPD6ZWIP$ZU45)!|;e6
i<9`6h_dzetKMK$=wmBcwsn9lFj9JBV?Yl86h{GPf5@1Dx2&-N9k8`JvK^FHG9;T?*<wHZGnqgcyW=+gx^fmQ8p-XyrGTfGGy}F=
9|Y74%Hm@U!olI>3riGFRDuwdFum^v^@w;31L`3ho0X|Q@xX8AuYRzee%w{GRj94!Y2BkH{@SPKxAjuq5dGuRR|`+XN-GEX(N1Fc
4ulQJSaZmUMY=S|?Z@bxjI0Owi2uo~3jBx2G^g!#-X4FJlPq7*wF7STFXv7^GWsdY3rl>Lk8Nw-=4b0)ZCb%-V8&)fw8YHI%)j{G
++L(i_~)OaaLKctDh}C7KyhY?aaDf&8hy>p|8x;>McI%)u*{dPkkJzF5w++E%lJa<^`+J5`ZHqhco80tbbS0OTufj)>xpnto$4i4
q066Z-9cK}=Hko;FEbnpN}4xx6sw=i;&~l?czWHDpH{2~ocP8ovaS0%B6|H3KFGNWV5gMmd4tfbMHeUWF+_e+gd3&6oJypOgPx3X
2RqS`5WUHbTlnmv3J^{N0SA-z?c0UP|LhrR6ZpGlAiBC%y8k7=Q>G6v#0MF|?|>aO$PkSkAsr2Uyr*A(A8vzyLR;OV6Gk@jZFi*h
O0Bp}11hH6;%-fATpFV*e8sCRHgS^Vse)Tniu<0jQ5V<YHcD6D1nUxSsrp)={?=%Z8&ee`M#3%|iZC<r*Ox)J!JOIRvZ6h%xAjFv
u{_^cIYUR~y*)<#G4DWb6J4!Cs?oj6*4f*J4Zi`n5^@pqe0#3))X%#Ey7~1wd8DyjvGQB4W^O~vQt9`;)eQH2r^ns9&G)UIyFtaB
D<~m^-VY_ccuNL>7ft@i-QI^m;0eZ^Q!c)E@@<jq?4|TR%At^dWm=$^`;iwpm}Q?gyIs!Xm)*YXwiUbm0K6_1f4S|;ZT-2;eYx$+
ZJTkM-;3McToDb-)rJG1jsZcze_EPTUPo_t5IG}4e)m1QeUULMQT>DDW!Q%vEL-GTK!E^~`HOh6i9GVWz=v;q9p^8T<?dH;n)emW
k-uXyH=cKrFwe{Mp&&cht0s(udyV7E?<hrXK(Q?XkEX;qGMgo@nltWRU`4`AK`TOsD{?yKZjVd(_h>v(7@**F|6&sl<7Kzy3FPvV
y5ANHznHZoDqaGNQxc-l00MtyjaB1R2|^TwXQ+}W3WyZaiA3C?R)A<CiS-57xI%0e##0NKD0K%sNsn80t>s1>6|3Q`(H5=7BE^(0
r<GK3-nwG{^Z{LyGgY1K3CyKP>>ehog4y4whh`|aCeFZgCSY^sa}H}V=EC|0*Ku#b?We~!=2!(G=1%|j|NK8|7rdwJW}fki*wiEQ
Twf(crt~ZTJIb<Rcpqz@H9g}0pS14vL-s3K?46xBEeM_hY$K8r(h^Xro4tcW7k|`Xm1lB_j;=OQ0cR-)dXP>&Ate$JnP*`%+v2xQ
P50by9UU%~732(4x~L_-gtZX^SmlwjzHEBvryX#>SyGbgUpRTJI8x6Q$y1;rJ8dMjWm6`@s*><^pHVe=n`k!L&G2@v)T#-~Ts4wN
*Iwzk*wOkkC8gb{YAM-&j#mg<LK04%%uZ?eG6bT$E{R>SShqT6cD<Ayigr%vBW^sLRQciXYO>c$UVHngu5~CbAiPzg`MhbAWIgI}
2G*6;J3Hl(O(fU9f1r9Rl;)ljEilPKSBqRumrEj8E!PNJXe`W1l4$r<Er9Ud^4#)%!$E1>P~v#2ltbx{Ep6P-n88x}Q!jIC^{Q~)
E-`v!hLO-3M6G9;5<xEM%d~+kR|>sQZM`@h_n7yAga#LGVYYP0j-T?KBmogXFp$-4>YB&N@;GH4OEc~ud0Ze$mKYZ7SSNL7hjiLi
`y<<V&Yo#`uHEy@zc<f(ygc(Jd8XexUPl}E59LESuficX8f(#+$@shG^GD~IHF?fPdA5Al#(B;bc~U(=>x^%nZyv^;I8>fbZ1ZM$
CINlEdH&8k^Oru~Jbn0QIa?~^OSb<0Qtb-)dg~K4(fms_?C$*nVJ>1rz0eab_bi}|FwbnzZ-e$1PuvPCGELsPm8%Iq3iHex)?>ma
w)LR9d1t}S(7B<W+2UO)9=j#CuzXP5c0Zy$&ofy*cdgzV*K}rE_k51CoBWsWI+k{~4|`U{=(tYfFVK`c_lHGLAyk|jzkUZCta6#}
%FjhR$adHLIDPx(nZ>6P=jJ@yw0UU?BEHT<0j-Wtp6$iaSys;^--`GihWyIIhxs?=nVPm(;E-E7pE&-|IoG`5#>S^oa{icHRvSF9
Nv>I%Yc`?P#%`fox)2`FmDSum5H@z&3vJd4d)asj*h~~<uDK%Dd6N~aS<C0Ee!uf*zG{bRPl?vaQm~~_V7c|ZEoXjrX>4}#tOm|<
^YGm;s5t$w+9m3JRs;w2Y&O~35}xB}vo(|4_MO}JK)3}c*-*6FH5I<@Z=ifdJ!f{3P2b(a`hAG+US+49j*n~4{HtAt{_cGnlRSna
Z@d4ab<X;%v49W0IDIx+oVL{S>HYfM7aQA`bVsAlFTT*a8E;s*scf02hYh{!iOLel;QR<=FjNIH2*c3)+)~Iu20jPH8^$1z%p;b}
J66${1|;&YFIm8tM+IYEBC2F`d1#eqsGmGemRoXTQCN`hGeL<sTv1x+{aQ3;%`0Nj<Dakz$wwHqYFPS!L{3@<V9EEcmx&C9HaP;H
;*fOKbRWR(Qvm!B<y_%b-(agN3~TwFK>r$~`{=8Wvj&aI+LrbY(r+cgJb{L86Kgn~{cDosQ9dZ>$T)3{i{Y_AO|K_*6wbmtfuag3
BvhPJk}C*BHe~&ad#Mf57zY<yB1Nrn!}5SS$a59tAwo93r_S)6r{SDtIx=Ko$A&wrj6`IZ5&-)<&s#WVa`Pn^7Y3l77fQ7tw#pEO
1slq_7ZJUDB#lA2CvPyuhjI16Uy`UpEnFeV6UR{+*5SvQeprJvzMnYT5OTY!M@e+1Az{O(Z7`na@$?8!x0(j`pqrO_V4zn7qkGyo
%s)2~cm_A$$K`GdEMksfgh>>5XL@H`qyEfD^q%#XcXFb!QsEt{7axVTSc(qomjHn<&?E~kcmfs9e&mq>i6DVl0Kp;ne5VX+>jpB~
;E??}Jhjm{Wy6#V%Wz(ZKS!i}C(P)_GDhe7L$>POlAEymDKN~vre`Cjr9F@|=bk5Rz`T^6abgZpOD06@5`m(~=uu&#mUf+2Dxw_-
y0Nn7I<(Kx9T#?sIdxn{AA$~zuOG(sYtCD5#(C#o-o<5&So7VAd44?8`%C_upK|3XDQ56L!&6=iDA9HQU&fpX>NTAC@CU=n7Rc|z
I)m3dE44jUXH-EPXJEhsOr<%;d^85UQl@ibIIj8l#sXx>`?v5^^5=;3B#H3=N$?<Gsg)Ct2pW-&4b8R*1A9eF;wcgm1<?}ulgYej
LQJJ+$ukNvGc{0eoa>(FJbupLd6?!OyLpVv(!#XG<UleEkk6B7`egh*zMg`(z$A#rW+*XD)9Ex+Ozc-Z#Gg5S^pFelm?p65jEDx$
czU7aQwK|9TOYn^c)e{56jL^9sn9*K%uOkZaYCd7*Zzle81h-q#|;|lV#;ysLJWG|$Ve!SIRR7a$0xj+R<WimLI6nd@U{h>v-b86
_oPKp0R{9&_<u?UzSG`~=H+B;{{}Bf`v_FWOHY#PoPDBiIcuJz@;O!}6W^|&=Z`@w8+Pb$1mvSeH6LKULV^uYE+I@%lJ`12kTo%F
HPlsG`eD)15B)sPmvKIhmVRW%luW7}vj@=MlnQ6aO@PowX5{VjL#dt_Rm~{?L>FVk;M<eEFVPmXN^Iy~^is+=N#4(zO4N!hU5SkB
7{(j~xTXiB{qLX2#axa4R`5hY^~**i;Fr+IA&gG!2MOnAcJK39#4n^D5d1aAG9=MzQN9{wI3qe1S6k;uA>;a=FhXMOg}-5@_9*5v
+7hCDXc}4#q;%&g%{=L-RgA}m+BdSS&N%<f0&5lF#f;8Leq1+)9D&sIE((b0kTVlvJ^;zk;TzZ2P`olTb1i47kVv^j+y6=W5&c*v
Gt#~$?=fpTA)7K@oO52Qwn9a@A!=1wN~FRxDU?l;q#uwn3#djtena-E@*oJAm09|vi;sAM<@`f68<J(0?OdU?ASx}pJ+HONV^uQ$
Oh2|eh?o3_<sq{0%a4L3{d}gHwFqP1PwXNmTML=5N78;1UrG(mOl~717*dNivT;k+aoU;GK#s;8v6_pE(41Oqk7I(-OOfKrhFpSW
tHzOET$22s{gl2iCrC=o{CNq6%i~$TT!LThjfR4C19<kj)?Bz3=bgQ@JxmiWn-Y1G=X!m4vrd=GeEK=LyC%6UJMWv8_h0>u?JhT}
`}>yTbnEJLI=kC{qrbbcLRW8=^_2hVz%&NW>Y#LeR>5TP*Y|spOhcS$ag&MO`h3!guT1**ZdKx?5av&wF$h5W4t+WPyr0YMxdu)+
XuiukU!j&DG-RIVC#WF~#QDx}O^&4L$guakT-?|z9)mTEj*Et&q@wmBJuVR=>nKhJz{!vtkn>a{qE5e3*^a(4ydTp4i05w7H7Q}s
gpJ=`K#PyaIhY~qM-)UfZmZZs37t>NEGM0p@@chp;Tn1~N%|UQn_n(R=}f)vzdN3H^!`wU@6FoLdG*l>NHrEo#dkU7o*AX&H5%k>
UQ*odDQ13dZLTim!g+|iEx<ZVeco3gF+>5MJrO_mz2zED`&4A)A(bU0x!}R1ldiB-YjObN=ZLgqt_1Tb6=l9+Y>zV9>$yf#FP(tb
{G^PUso~p8o#$uB>MFsjtIX4?pt;^&O+4=t=LAKDPot2NQ_%_9`%-tQrw^(BLnW#29^c^7WG|(MsXiA217}jGj0RK)2y2Fhn#I;f
V#+j#CV~7NQsG*~E<6cj;<YZ-nk#riGtoHGxzVrt(pf3tKiRu$$^yqw=A#BGb_5BtGwHbD1Ja2}r{4WzZ_n^}{Nr)AN1U1_oo2|&
dO_JGb)G64<^|2hJlOiW<d#+wd@8wcDEJI9HqE%2ZTL-5MoT_!W0KZ%Vhbf+4TaTyg(q)f2<6?7iB58}K_(*C6?#cV;+9VC>i(kg
pz{%)2Fmzx>$toqDwFngGFP^HB(vfuVyEn-;%1+4^MLRuVj!lrWnPoOjsm4BwNT?Z@j;|qWCIEOkUC5z<oPjT2Mj%+`K~cLQ#E0W
EHewEgUwZ9gyP<6S@VlFO+dNW^2nIimKRL8WnxpzQJnVtinrOas!Rnd%dV)NTR2-ULMRKiC_<8UOY#JU122_I{Hxhcz#CI-Xaxh6
D<^qRoN(L2i>5>4{y+t@KJEF$q<>lUrPO69v1AzO3`iwcBz4UYr%r6Ds%B5rJhJc2Q!6Nzubu{WZPg=nv`h7}REipam(J2D_5zzF
ws4)>gW6WB@4EMfsm!)Od*%EvOKP6<WqsBu+sajPU{p#@t#FeI)n|gR@qGPqnIFpD<+k50B=T(pROt?(MjNd)nu(rWT7`P!wlIIY
0<B_+T`wK#_7ijOfOOBUY*@2*(gwli*udGvK<_&g`&qqkOEyOHC248TuV!}-<g0BxB?fx+T-uw#ngcZ_wSwK$;_{}HrDc`JY#=&x
Pm9S%kJLi!ftU|*mNeJ3z<GT2Tmw9{6PNBnUX=@dXy(|ALfO6myRj&xiF{#ex+rek{b6Jaz7v58X!&+8NH^q|F_CQeak5p!!@6Cg
mQ;S`OL7WXOeodl%nJr{xwvaDQA8zTIkpi(exgM#q-SdNXGf;W*Um}GB(*}%*6hZD@<hT{&CY)Nu!6FcdxG;EZdTP*@XRoyd9H<2
h$=vG3Eq%R5V9)yixNzuC4;23=yJ1SJEUS0dg!pQR;6yUfo-xyA@46FbENl3Fnd<2J%{o(G*tD?Wc$Xqj|tZPeB`0f3Lxvk-rB;y
nUK=Amu`c&jZhS)^5d&gA7x`w-^N;{lR<No3-Dqe%(O?Nx-HhAB3w&Zs$tc|+bxBB|5tnN+j1~mR`~O7JL$Q#GGTdIBtus_vO0AX
m*p+WDlye&uR^0b+RT?gc-XQ1>DXRo&hF-w?`GnwykEBDSX8*mI|X%ik-{p2CdDnYh<dM``jssXXpvy5RGwRQ>~)>_Mwws-u?>5t
_LDY^w(tfGGw;;2Edz8l(BxL9dFA7^b+a;A5>*hE->K|jO9&ZqcWc3L62+-qQTlR_g!TU56~R_HFL9Kpl5+sQa7Hs+B{1cZh!O87
jEv(*mB)_k*iC*lteBd+Dj^5U*8pOhy3_cMP{p76Y0ti0HA!WpZAmQ;o93Jrnl1vhP(63e$^C9hUI$Qg-nlc;m}VGC8GJ(qhKck;
;TqYr?1n?$6E2NRrK1(=9V8uf5Y2+RAxZP7xLEF6qfH(3o@aHbUYUyXMi?TYrT>aa!}qe&lxvgZ!WmTZbZHrVbDoq49VEPl&;gSb
Mtm-TpC?qj$k)86W#~YauJ2?~h|3$_(s8P+{6ce!rQ&EC$kkYDwGyVvo6V^WycQGATK&n%6JphC_b8}ch(@O<$-%64CuFnD!`Y&&
#9ho}+e+roCi6P5-Dawzh1PFQ^3sh{CoFYlQ?+HO=pphq+NP3$J&N&$&Pe<VUIYj?H0601GMaDo_Ha8j+9qC*+%NO_a=M({9g!VQ
?sV5cccAvmXo1#Vyk|JQ0o@l|_w~Zyj7DyU0AxBwLtYdm1nB1w#d&|@??%yLlZfDWwA%=>`u&*%oDE({grrSlV<W-3pC4{%C>o6$
=o*rsydLW%ATiP-JX+>~ETDH7bvp=KO!PYr;vUAY^U<xVWhTKhRBRAsHi@wcXb{>sZzg%el!=LHD+(I^#04aP*2xG47(Ds%&pI<A
K=lkt{h9gvf*B9_-^cv8j?6PQh{HxT4d9-Kd&k0Vr`wE!5Xc>&1##;*kP`v4e3msNXHF28PBOg5uOQAz%*%W>B2)ZX1wvVB4n`vq
m%w7$XVD&CAzjvBzciFQi4`x(kV|4R5XX`|lw=MO25&jAFxaq4(O|q>C=Fvi25dw_V!9*+C43Mq$Axk{7x0iXOkQhTERm9Q<Z>62
DxAhX)Gc|<l8ETZj0dt&_zn9Y#Cd}2jSCZqRV}N%=#xQ6UKj*ek2xWXn~p~%A72I#WLhE(Jq}28^(10?pqa2ZQSX#A!ub^cvV{6h
Lm#dN@)WmsPE{Gi%5nLV3g?|f$sE_-gf)d9kcWPUph)~PS%3&Fp1m*D=Sc6k|L5f4ACg-5fX!n*f=O+3tBCO@MhP)c@;*VyG|3;N
xp;g<5$&M-Bj6d?4gmSO(D0k%Ni=0YCjHLl+RVhSk7_xmvmYIFB1ZAV@mP^}AfJ}0Oo?8bM#lVc?Bj#S6&`qhg~!8X0rneK4vH^_
cY~d%wP`okTCzSTztvV=&f}XxvJ_3VqB+Mp;&|4c@Wr5-B`=>5voGRhW4>Z6zSoP)p~xh9+nO~Y;KOA*vK$^F!+pRFRdgXx4qNK8
<vc_$5)WCjd<gy;krlg`3rMGmI9_OC#{oh^$-``lh+xktUo&<PBc?^aBMad|FC^V1rzU4Ud-3E>J1-vL#7iyYqGUJd`6RkHH~OHY
CMA*HXH>I8x;+g@sVwkzZcnj$O_;p{lHRSBO=M@H=Fk{?O03)W0*8D8+bG(bpE8q%AV2eSelUQ3$GTc<>qOXk^5-l&q$n;L;`V2Y
mUP8{{gRt>*aC<%|3VveU0aFQLiW$heyUb39EZ=*nq}r$VoH|_*%JkKaWf2-e%P%R-Z{}7{MHG!KP8IQjRe|`ggX~^rKCbeRQ&<w
?7TWcYvYwK?SxcI<E9U2qR0Riq8m|!tVUNEpi+B#ZO54I7-zi(NoUc-I9PcaUc71vA+g>w))-=<k95d)G7x&EyJF44iIR9rO>*=-
mvkY!3zF?FWI`XcM@UU7X(+9Ns53Q0`g7JoWPkyl@yr<)XQ~RUvN}>QdJFAF+w)RC55+V4A2%LG{hU|z17+<)X()j}$FvVCW1(IJ
aq+`qIj57)Q+Bi+QH{9v^lX_{3q(RKUyNnn`{<pCZ3o|`pcG{Y)HOEIP=jvgLYx6-8<N=()1joA$R#hfghiH^=k;jmoGx<Dn0Cr_
6!pj?8?j;u)f%3iJX3)}13<jlPj39r2sOBtoZlHp;xcqWOb%3&(Lb{32D+)VY?h?rIv+VI%THj_{Ts$Im}%V%ZN2M9!!!T(mtpWQ
3FguJ=@%FVu?vPs*{;f!v<yaKi<e*NJXP3$+`f(XtOe#kde*Vp15xAGda;e~F<I2;tr2FCHmXbwt>L3s5oh|JZz;ZIUttx5?Ss^Z
#E>4C{iHL2<8fCAmNTk{pkyv2>K!nZe-W4k8v6k79ej~FK^i=?eE_-bQPvNMh6j>3aW2jdTaATsZLFb#^gaKAn_^<~Eiiy^D{*eJ
52KZQLf){sN#7VIB{`Vzy}_M!!hHsem<1JnMogR3^hsJ0kI=d5kRu)rz^`4X?S1hJMfsVx6nQFrUdGYGESjfjm=9(gg==+*#E%!-
3hQW!ts}q{E25sthxh3UpD-;3l}cRN8@7C{CfMPaxYaV&5|xe)MyO)1VPXekCEu_%G<M%6j5K;btj+8hGdJF*y%xE(&NOaH7%e{j
QP>-(BF0p5t{X1v5105UzDAxi7j!cs`Xb?v>vcxB&&b|GqPrkjN~08EY?n(yx1uHa$`xBXm-zEdLWsAkP;-Vcxbi<(Qc|YETr?|+
CJ1GGoKXsKjUlSRc^!ln<yH>}(^=Y>J}-;mVJn!&PPDWbXhlyd!c62(TBBh?UcepBkXn&yr$U{kHbSf}LmfVqt%UTM0+UOm<T)D(
_?il40>8~e9*Whe<d~E)6Emh%#j6E7M^pTiM(%#Y8Qq&GspCvnUD5|=8{ndUG&1tS_NKzn$m_X;I=kGZAEYyg2Et#0((=+qMgBWa
`%65GgrUgjj6M*ZnI5=se<HbWPr8W2CDepG5dAxr<X|j^h}tB!{}d{UsrYhCAg8)v3iLrqzQhWJczO6Drh-^>#v9?NxMav3zbpM^
4Cn?#dnQif#skH$MP3e5&!uWdWJCbX3Zxo%f0v4iA0v^&*Z+fvwx2aIdITCKsUUt6(Ub+o!@&inemEY(BoSI6m`59iM|$HKf$zXC
)6n=GIF<#7Zdb@)JIGh0-;z82mRKDr_(y*89SCRC{O-yM#Uc0kE_<A7a56H?2NWq|W<LUa3@?JQ7=siYkj4800ZTX|ZA~Uckm3B$
=L|x}kl<B>=htLb;_A}sPum+jB7p3W0Dmy}5ixW`1Vn&gePEvOA%sI1p%n)QNw$flkRl#E=^w)uc>b#5iYNkz=mPE%+X@wa@1Mg_
d{AhN1b$)6>KJ5R-Kk%Ik6;@33nBQ8?cxO}C`v5OD+)P`4JBIYWrYAH6kL$A3uUyo&rUam3%LEUa>3jtC`XEwlf2;a3C5MaaQ_6k
p*Td>b4iF32yd3MHxg2J6-566e!FwTd|rryne-N^PrQaaavwIohMC(!$;lH6xiVmPNH83tSlJAjUK+5jW<FN<4a7NGbU*K74byD8
=*~Djg_OD!R^^ND+gJ!<L0z6DPfXFZ)`*`S77t)w%P02sadJa@5bPO;i&4~dJ3GhYPI9MZ8O}3Lb`VPTdK91<MGjzNygfRRyN-o>
1DJz;xb>RX7ydr2hsB6vc-3CtvQ)fHrN<;PKl3O~m5cD$gWNFSP80HxL)c+{KhxuL#JM>cm@(cS!?wcGjT&a#EAAk%6-T%cOhNPC
-;o1^clJ0V`F+fqFvpZald!EByoUSJv~fE8@EmmC`uth*-TrxQhQ7Z1yq=`WAot_BxAPo)KEIsfAM-!sK0fzh+|P|F?pC*GA10uO
KV3%MGLv35zjs}d;7#Xf&*jWO!MGIZGxn~2FOyh2w^tFDfR)4>r2}>!3f+%!!SVwE=0j{TVi^Y+hF!8YqIOn7J1B=g9nux`%Ni_g
n>_bJW(}4uv3C&cyCLill*o7?Brzl)q7)KhY<dEL3Yb*|_#Rw_49Sjv#0BYA8$_EsMC<4)X;1w9SIn+_68NOn@L@)Hl<as_Ez8jT
rWibRPN?|oA_TD<V2RH1pemIiDGND9r%N!B24a(efKCm3<kEegaQ+4(@2E+RuHu&3Q6SdvwE^eGIGiiDWt@_41`D^BBiF!Wn~R1J
Af^OhFjW~~60#wkucv*qw#J}9(>43;nO}404ZA*`AdWdpp#EW(uc72eJT5?+!CsPlA5#`O@%D^Y>4s+{ZC5e-`j+t*X)C()j3QwT
F9G^;$t%&>o6oLT6C~Q6(E~mO_U16G@@<<W-U&L<bM>16v*&6iI|f3}J`z=qwl_wD%cpNZ<u&3Jg`iIALvqGPV0nSP0R)^%DA~sF
Xd@Gdk3JNpX@q+l&O02$6Vi><;{5^i#ml6Ao7mnD?t9evJ?i}2qfV5^il>}Z1OW1wle~ASIo5ne3J&bdGjp!_j0U_i`z1fsL|YeK
l29E(mQFL~Xw9><_p(M=Ncx8zL^@=9|GCNHB13ITHk`tPxK|(N<YaDq@0svn38q(l$ucvW4<6evh9rCdgbVT2(fzq~_;5fuyUu4&
Xa1Z?d<Zp=2T<s?`%u_+*B?QV=T3lVW^xO<gy%V;Q8<Wj5Yi{#s{s5oX-K2CAW&S8xgDm^ujI^6cWbDVB(#@QzxO{|N_o8Qbcyi@
A7Y;Z2~L3cTq(t>NlrzG%liVy@W{20JU2qlV)8BeDLO0x%%<i1*u%~dhhz!Y0q2TN%xW653D_=Xzm)IJ9^e@0z5U*J5R{y8teg`Z
-{3B*d9m69pqci{W$tre2R-5YU*7;bl3@>QdYtu40Zo%qTb}IvJh>t{rUB#tXF1g=o#%w7H{oH<!<s7}=cI=^e!PsQ^XX^T1!sH$
WE&mNCHpT-ggoF^oeo=d;*p1_!zUKz1>0yvmYY<>JPe3`$Q%Q){wI6Z97zOCWB2wDmmEN$4w>jpK)C;edk1(V8+Jn{j}C-nVPKr&
KsZSyMI;z9fDJ?-t`ioihv=pR9JCz#?-XLVqubb6u$Y)CIh6GpI4E*1q)_N1vSqvKQ_@0|2n@t&hR@#Q%ngk9Gq#ryY;y2k-MOC|
5-%j5RluTDy`C0t@N>}{oQh`%@wSOCMQR*l2cjw4ABghiKGd<x*qGbgz4m7ySu*8R<o0GDbFUu5z4<vmFvQ~0BtF|S;!F*Rd05!F
8CRPR-a9}80vigU0~~u`fD{^%jiQm*21%{BGvP=}x|lx;!MYm-?`yahY$xe?cPR$-0W91^c&qd$t>X;OJ*oSb+vk!B0e(deO>tRj
>bRFx+^UjHkivda37f70l`ygn2)9sWcmWDYCiE+<MA4&<FEF7-$DPV69*DpI(g-<ekb)FkrzVn8nH<xJ4%vVOal+z`rmp5G1TzI$
3_@ND_fr_}ThTLSdroCtO^v21YLYUhlx_?orCNgUK)pDIEKu;k-jK-eA|RkMdO*l?3Y>%hF9qK&0T@uaJ(U~YX9U#<0mTzV2qhv)
K@ydU4L%7tT;IEMbNDR*n=BGBC%Npm_%`ubgryMQbD9W@J_*=_)urmx79ao<Nwh>7DSXDk9a9zn;tm&%%{Y_5oAU{<5ywEOo*$PJ
k6{{)f+6y>Ezr9fwh=o=mxT)<pgPHEhl?T%8y68btN>)ON=ONKUdA04dvZdnur;Yc<>zyHn9wyuR_RKXpnR%IagZh)>tht1U*Tu7
kRKJ50HI<$NI<XVsR6Xe1~ZpqXe{-y+<;;q3&*sh7==rLtCe*(JT1g6`*;YXxa%Ak8g^$WIR8W~K0`xOL?$VlB>s-&5UmmU`ogi8
Ka_Ak3ow%_%$^h{I=zezWdQV<l9RD<7@(cet<4LEA3&ws*njOx?MwuF<+0)gi1HXkGAph3BZ1yFf3y&E+R1k58u%>tw9y+C1%NV6
gULlN8X_w8EG#JTWMcu1B0&Y2kb$;U8W$5CqAVdTdEr*xV+JLB()O@yWgy6AJOn@n<vGdj0*fg<k&u5m)Os12zMIKW>{AR)I54}h
=y@M1$bXt25ipw+K@Rz35a520rI~os>zwR1(EAc|&5_2l-4vke(izk~d6g$CUOz;`BOFM1B#J7)Yszpmha&tTumgqpb0BsU>pTK+
=eCSVJ5<4}?-D<ub(xy8=%oC?QUw!weIq14{*;+7-Xj6c?y1&($~`>K`>m5uIrYN|N9llcjd)k`y_Q&nGp~swkk+x?B%BcE=)|$L
=yHt$cO<~zAabT9Up0qc$~H`n<C54v&w3QC;JvBUmPy(8L%Xj*xX=B)XVd|?XaEvW%yc4sC%^>OebQ%U=TjV0019ykL@{`gM!cL&
0)c-vF&k^`l`{|xxX>mOrG7)H94cjW)2H1Eq<a+pnPx3iudxMfAHk82{BTIC`%^ngY8meOL}pyUa=75!$g;GWHzVc&b2gIJm>b0T
m<EeG=8J+%YI=!j8h^Q9)BhkF`&4^c+DYNPH?B_Ww8k;!z3k~4w-LKdRAJ(Cwsl~qErwfWjm<K98QoBQ-xz<}Xy=llkHYo|_Z7?L
yl4|P^mq<$sLe$yK3~wtU$5v+JV<l=G3l*a^0w;CkJ8N8?>PwLS|+)s#=Qe}{y)}EVtJB;M8Q|gg=3E}g2>Zqu6PnFHUGV6r-xr)
`8Y%Hw{%w;QiG*zA!`gFzAHj%QN0RDDEwp^kgtUb-_Z?0iP~1#)zQYb^|}O75}gx5XH-9vj0F)pk^AjQX3dK4jC_?$9TlhLlMG!a
=ilWV#fSvP<U%ZBkkK*9awY_XplD%CKk<<aLdBplEWp2A%Q(c-HTr07_iFV;cp?7vH=SX*N0uQp%z43*?K@M);j4jm#u|h|Je=ir
qsGoet<=1;yp@ioR~l@1O|hv6DfC3Ky2K`4OtbUa(Y(iGQ__ZHPz%|u#B*WYRb}5U?>=iv^VT-eA3)AQo{X8=w58=-@QQ3!ELS35
&mv=}?;!YHBG_D3++oci-a@}t^MAym=GvRII{6Nz-#330Cjm-T%2-w^Gc5lX_9R$^3hook6<5J|AcB$-J_q796ufzkNOaC|Nrm2^
1Q}W1TPIUG0ZNT1Xv0uY=YT$sU*EfWw=c`Z^dxpeLPxSunT5eNK1hrTE-*tgVp+T^UJJ~TEd{9-%trc*3^Vm0LlA%<0nJ#!AD5t|
fWH8;RNxSp@V&iIXU2^Wxp5WGE_>cT!t-O5M-G$x%mef<VGUkfih6rdPB~f)72o*!9z-Vb)9r`T<u2!jJ2B_!j*8&#gA9)V6!Rm*
?sO}4`)~BulOG=l*8lnUfB*N-1I{WJk3QO}yZ_~r&Aa>GH|ctN)^9JlIHZ~IT9<scFUj}i&sPO&!6p6v)9ByN5I=r>ApIdI^d{j2
Ze+U=aaR%oO~E1j1+seJS@u;t$T|#bofsw8KVoXW3HL1fq#s1T0ZLC~9AFs(2nJ`!UV{`~p9io1f0}U<E&
''',trees_only=trees_only)
        need(len(killed)==(4 if trees_only else 43))
        for idx in (9313,10864):
            need(all(len(shape0(parents0(idx),t))<=5 or (idx,t) in killed for t in range(1,13)))
        print("Independent exclusions of 9313 and 10864 verified.",flush=True)
        return killed
    for length,idx in [(3,3446),(4,4185),(5,4532)]:
        expected=[-1,0,0]+list(range(2,length+1))+[0]+list(range(length+2,12))
        need(parents0(idx)==expected)
    if short:
        print("Extra root leaves: exclusions 3446, 4185 and 4532.",flush=True)
        new_trees(True)
        # Universal depth bound. All deeper marks are handled by the inherited checks.
        def short_paths(p,t):
            return len(shape0(p,t))<=5
        return short_paths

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
        killed=new_trees(False)
        def screen(i,p):
            result=[]
            need(p==parents0(i))
            for t in range(1,13):
                d=len(shape0(p,t))-1
                if d<5 or covered.more(p,t) or (i,t) in killed:continue
                need(d>=5)
                result.append(t)
            return result
        covered.screen=screen
        for idx in (9313,10864):need(not screen(idx,parents0(idx)))
        covered.exclusions=tuple(want)+(4349,9313,10864)
        return total,count,covered

    data={"trees":[3123,3312,3953,4205,4235,4236,4573,5696,5818,8486,8676,9639,9640,10804,11172,11250,11403,12025,12026,12293,12321,12396,12415],"proof":[["26000",2,1001,0,"c-mcy%MAc92tpmAR~f+l=Q9;QH7N(=K@_3f%MZQjor#Nr%9Q4WoDh94=$WX^h(B{%`F9tmxjY*p?E"],["1300020",2,540,0,"c-mEp(G5T$2m@~jf7=0c|Mgz9LQLKTNP&ZoP_r2$7YR-wCE-e0<fmS%@ZoxHt<Sigc>Y)`9X1Hs3|I"],["1300020",3,1001,1,"c-obZ(GkNi2tzeQe$fVYcj*2z`Dz5XiJSJW?;{}+AObi8=a+LteS8=jq&%Z~XkVH~*o+xH4Q5e!spk(^u8&#m@RcmlWJu!l8N!nPB@-<U<CxcK5i^szAtIoYM00?apuIOX$jXn6tG;IX(tF_A<k9;Y&C2EKDz=PMQDGH{z30*otyk8~Zfq*_+wG42OkVS9JID"],["13000010",2,490,0,"c-n1@!3h8`2m>9$uNk23zn;`av3>NwC<jI)<WSkDzQ&SVs5^(ocsEh17z_Sj8ZIz^eau*Y+?_FOzEu!V"],["0006000",2,540,1,"c-lRT!4Uu<2m@0DUn${Ih4x<&bBU;{Fvx;H!E{DM?A)C(kg60ZMkWrGc||wQ`wi^>>NC{kuAoDZb_DEX-i9Y6Xy=&CnwR<kQ9l;6"],["0006000",3,1001,1,"c-l=(!4be93}T4%8PWyf{?p|O)`xh40a3sh-12x&ge0~R;UPg>C=xG4aw~Ux_iZ^=UR4^M<tb6VlCos#D*r#v+cwxeTHSzXNzFbBA4>cZPX"],["230002",2,1001,0,"c-k$C!3_W~2m&3#FSq}cO$!vG2<VJ)I!jM&w~gA-D}&mAJ`&I;hc(T;j7I)QD-K-99uBM"],["00710",2,1001,0,"c-muN0D*u1L>L%EfCLbW001RT1aS"],["2300001",2,540,0,"c-l>h(GdV32tpa6Ul}0xU(ZXjtaqr$0R%+t%TQtlq>$I-LHP|7bvt(O;OVl;JSkJ6pO_!+nqmR5vJNi"],["2300001",3,1001,1,"c-oau+YJLT2xEx*#T&p7-G8R4;Te)jm1;!?v9Y-j8QwI@=$}J)=0E{(mf=(2D`)4qjPUrEi8;E}FdOj$D3xOvy&svCf>UtErv3%OmUeL5k=x+gO^f3j4I)A$jh!bnu5#nx+oNW4UIWGj(zojBwRAnz3hz=&YSs6T9EhZm-ia4yue)BQufzwvA~|~"],["23000000",2,490,0,"c-l>i+YJC92m?EWzjOfIe?6iF6)rr|QUHg@`54_XJ7rBtCU`zQKI%{~`{x;^9FnY@&(0EeH8v~)5h("],["00100000010",2,235,1,"c-nP~$qm3T2n44Hf1w2E!s)*uD;%*UKQcnV?gA{5(X9sI4MC&@DhXTWM`-0jHA=U6g{vL=g~;$Y^20Lgg)g9Xe9otM0jC@j(E"],["00100000010",3,280,1,"c-p;^?U{oh41hC4|H1|WWe7p{pNHr2ftn(;z1F+eLK2dOm<T`=-fvL39V%4+%@~7<><z_OQFf<oBM!}43&u*IflfB){<oaZE!fjVTNSptEPO<H9pT*M6yRWT({YCOgCsmsNaBMY!owwW>y7I4d`}1vd<6}Ljo|lluC^wiFz>f)&+2x6@GdWj13U7HF;eYbmCgF#HSTxr4@&AvouhZs19;Ze_i%i<yK4IXN%?weJdvp9C02|)r3!w9++mU7I1Rrnct%pfUm}I1kaJR2%1P;j?3HC%l#5RekDzsA-Q_CGT*xe<y-aRQvbN0g{21NZDs++6*vk;CZrv*zp~5A;u?G~|a?`!0mbFt`d-wV|TfR}2Z*pHl?$FFXpT96!z1C?fH=p7UL@N_>"],["00100000010",4,400,2,"c-qZUOLD^?4AmjhB~E<+BLq1?Z0!4ADAOki+ceE0o#~=aBP4`=2#6F9dIOgW(Z?f%V7ox!r5DbJCJzg}je&+M(Pyi&*9hS^Io`rZS6v5yzTHGCg`aKx2aMxr(}5a+$q}b`04HXdrqe)?Oi=I19Er`!l!Pef*h8b3|Da{bJDQ<DEec;xyq(hBZ&XaX`R>;JU@t&V`Jd}Kl6Z&Z;rH%XS0|1(Eu+N3S@&)?&~e(Ri?y>}XPY_G>*<PeLC)l45WJC-XupzGLX#%*Nqxn$A3Ewicj}p?O@EhE+FKO?<pRIVIVqKt(O=e8zmXCtqgN76=zy(zAB<Y9fPcE!O17BRl>N?Rf02#Fa*@d#t^2me<0@kntnf10uhA~!cJq@iCLR77>r_wyj2lWRyC;k8QK7h&<UY^yQo#zy`(0VB^Wt_eRrjdIwXR_3bzN7D#(q(z73yZ@ZQIlbSX;K)b1K2R&KgmdRppE*uZN0yh<IfsoWalYE%gf{*_w9"],["00100000010",5,575,2,"c-oCmTN1+{2;>m`6{Y_PRquZ_r#y5*(oEYO5m}ap0Ez)ud@}G5ODVxOXd1P4BuIh#QFfY~5D_3}n`Q%#PK)^qWqP{sF(w)^EkhYL*PG*)rik%vtBU@<0__*_7dgeYDaAY$x-Fo&Tga-OJbvb!%jVc4wut?l+nG7&*%^MR3F;v;Uf5OTH!P*86)Udw;A*Q)!4pfaFN<8%%uLyPo4)tZ+_J81-Ao0Y`3-&sKo|"],["00100000010",6,705,2,"c-no7!3}^g3<Es`U&mPh*nhbQC!q2`;;On)d<9<0=a<b!6-n@0=G;v82!M?T-ot_s(QhcE{-aE#m!)#oek^@lo0E`bXSgS4hsj2*s#DT_Je<u1I9e7T"],["00100000010",7,1001,2,"c-l>i!3_W~2m%?xK9T*GB*pg8UW^<j0uRIfYt61();-xIkO3p?ASvGMdFIi<NqGZn5)b("],["13000100",2,490,0,"c-mcy+X(<L2m>>Ozh;2C|9Vm-MWlz1cp#8yG#_T$cu|YWy2U&senV0}(p8iOeG>C5BD%!|y2uVd"],["205000",2,1001,0,"c-kdO+YJCf3^9aX2I&6t$yJZkBLx)s8rB$cLk|LcKTC3%8*jsP%se@a2?G"],["0020000010",2,350,0,"c-muN_{RVOA`n6Z&XAP_i!;bE$jX7B9EAH1q#nu!$$|g_7{i1>=Ka$_2D(551P~GcA<+y&"],["0020000010",3,410,0,"c-no9Q4+);2t#uS`&sb2LhpY%rv~eG*QxtvA|fFIq{f-BqNapxZ?GA4%y{G~^79JlYf|R&CkeZ-3Pjd_&kw31^mFCei<|z*S(B$WD{1v8rBD-QM!CPtjcOtG-P0U$r%n<sz~RA(eyN;x$H4l2B+%*Z^Yr0%UH^<Kbp"],["0020000010",4,590,1,"c-o~>S(bz#46H-+FUtXBaqcj7-~T}Uh9pE0cr)5lO4v-L3Iqsm^cYw0c;GL1V_@gmcVLW#b@x*Ey@tx{eXm}7=e@VqIsZP`S(f?KkfgIpLp+8o&R{>{ch!?8PlK=4pFi!ESs);^fJSh`67B*(zY;nzOJS9ErtjyB7!V_6#V9>57I0vs0uDK^vwAnMR=R`)6uwNXL`>s?m7aB-=28~GUr}GkDl$jbr_j}}>byR~*#+^bV>$t8$B0@=bvxD$H6l*HrzvXxgDjR)zVaQC94ncZRXT-o<I6-~I*pSe&Qbplw4SFz;&5SlX{vKjPHKxzstvTXJdVHm7SDX$Q4T6AXU^Z3ux;htbgVdbWws4?J~`}YcVu4LzWaJf?2BuOquiv_toY6?^Q{r{1CcSSt^"],["0020000010",5,700,1,"c-p;^TN1+{2t`>$f5B`3?HcO-x8zjt5fW{hJ|@R8AqaTU00;^8j2^h9nb+o|1PGMha2lthm`k=0i5&dEJUbW7m~9v55E1^4mdurDu7bo*Z+p-{+lk6oSV_#{W+<OLDN_900{9a^=SzKKxwhXSUIzFT@pXcYEUW&AAk%OUp)Pd9tcNo{qfJv|U#f5;a?CNg^*%JKpZ^#C5Z5Q4P`%IOrsi=KakXN+ZoenQ1%fy"],["0020000010",6,1001,1,"c-nQ1!41GL2m?Jtzcv%l{ij1EB&|ZFTpqD4Fu)+Ne<i2ButPQ{KnAlKW#mdk1Uk&QU=Ye@GgIo`^@mh33&y2f5|7hdx5kFvShXbCY8j+;clZVz>46p=xRY0uxxZvDYX=@kEGGB"],["002104",2,1001,0,"c-louK@tE!1nLp4_5W8kE6i+>1Q2+22VB+Fre@>+kkmbfbMl4<CMOj>Z%Yj9"],["000001000000",2,140,0,"c-muN_{RVQA`ntU1VsIll><@o^70HIhCE149x4I?3}En27YP6WK<x=I"],["000001000000",3,205,1,"c-obb+YN;<2!<KL*CHK37^Ch#PIF4ZUW}Ta&j=WPF0}wku66?>Z!L7T5JGXm+{BIu*gx@>&h80!j1(hKBp2dc3oo?|>SNG)0#Srj@{)>JIk<5gX4QLa31Ajskm5_w0euJLV;_;M24o@+F^je5qH8<#Xr@lDkB=T^ixz#I{9(^}60yOu$hDwH!0mrbvVU&P^;cC=PO~edJ7@aHKlk_nQ(0d)"],["000001000000",4,340,1,"c-qB~Tdu+|3`A!U=>8Gt23kL|3)ug1BF1rPfm;L;NSvsa9oLRMK+y1#9S`u=_5r=L|0(6ryA>Y(g?A}9(he=_SXuV7_dSLoOetlvGq3x18~>6c;kfk1ah!;R6_Fm#cN5b#sh9zkNmX-KvzoY9c-+e*VMXIhSZMI*r|YAhmSw#jV8g_daF!s+m#Wt-tT)_D;dyGI)z4__lmZA$xpR!nwP5#xKZIEo6ZUoMb<-<KEp=8y7nxEkoiDUYWmv_EtlbJ%Pv;AlTw16"],["000001000000",5,500,1,"c-noA*%8Db2!<&luL9D52kF1G%mPM}b!YZ-IOO;h;Ni0K;((naW>QL)5C2O_h!i@A828yh_=j9XkX;|0d)v3}NY>xUZdpX$LenP1HgVBX49%rQ#JmY-Vk-iB&YbN9<NLE9SsrY~e5s|BTHEk5w%&Vlud3DWZTQxsW%X#OXI?SW)zv{CgT{G!_y9u>DoX"],["000001000000",6,630,1,"c-mErK@z|)2m*P8J&KzDztIV?hqSA3Kt|xwnh%CQW_V7=-AT&*q?}upOj=EbKB)jL7$QfRRW<5vLajHC4I$AFtN"],["000001000000",7,730,1,"c-muNK!AThh|EI<VhsO8L_~lpWFbHfOvuT}0||LKIRyoI1%-d|{{Ud)3yS"],["000001000000",8,1001,1,"c-l>g!3_W)3<4RV`n$USlEm^-LO2N0lVyL)6;!;|9?TDj?hcbv510#Ta|-M"],["0021003",2,540,0,"c-muN_{RVO5RySeL<CGiL}X<d<bW(7mIDG=Acm-7_y=MEkvsz!%RyAgBjj~3001sa3t<"],["0021003",3,1001,0,"c-mEsQ4WAG2tzr9e$x6sy#MVMThT>dHfT!6BFv0$Gkfc84XjecA9BhB9H*ymz<s7|pdG*}k!baB<el}FH6eV-0|CEVJLDoeM*S_oF-GZBoi1vk>H=rc6xs"],["00030002",2,490,0,"c-lpb!41GL2m^13esKm!_a6_{E~$D5b3zDc!X%f=ndlN!QFfao%6({s@ijv^%bm`Gm9M?;kNxWlIQjuk_76q"],["00030002",3,595,0,"c-m!)(G37G2tpac-wFe?`)_9s(|(xTGZG^JG=)h;coE|j$V@CVbAZH3+G?2ZXe3!kcGJq{#;%rrI3bVCbN2oKDozfv"],["00030002",4,1001,0,"c-obYQ4WAG2t#|3QohyuACCxRE;IU}k8O~$5`ZGGrbj)sMGUST_k1jg(c-KBHdV^wU{X%O+28}Lu=W+L8B7vc_r;RmIEu>$n*&rt?~*ZAijhq<*|hy;KTa3iB8v"],["00210002",2,490,0,"c-m!*!3_W)2m?EW-_`|i|Lurv@aGYZ!ULcY##k;pY6>7hXD3OZ`_T%M_l((deh2J)?fN(;s=5H(4d?"],["00210002",3,595,0,"c-n1DTMob=4B`;}_VI7s{ZD5`eJpMnu|f+0NOYX&rF<?Z5CQl&^2&1Dx`?RA@Trz(uL>VYSEMbfBSm6L@r%Ao^g(Kl!RNYaz72k8Ggg=<@pt!HYY?qnb%X2VX+?`kiEHN~_VsYv4NrO;Sp"],["00210002",4,1001,0,"c-m!+Q4WAG2tzr9zomZby#MWp6z8((%NAHEotX%m%hYc+69K^fa8KFcuBBKlC@B_uUTv6X2a&FCFlsYr%6%x^DU?E%NJjk*Hw@P&OVbgeUn_*pBRPwsxBb~^Eswa~dIPS@9WD"],["00106",2,1001,0,"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["00007",2,1001,0,"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["20300000",2,490,0,"c-muN_{RVO5RyRzLH&~j0tN;k2GbxQi^P%p2UQ~{CkGLLU=SrM2NY$1Nih7=($dmK2LSBS4L|"],["20300000",3,595,1,"c-ozfQ4YW$2t#`ae#=hay#M9M1eHu<_OTZeY%LXV3~vmwIS>(?QBSJcZudd1I<A-chOP^ljJi~84^E3KIJR^WwJFX-!|n{PPv#f!O0qY*wDJwgKkh-T?No1h0P&R~C;"],["2030001",2,540,0,"c-l>i!3_W~2m)^izpy~}U$1G=K1!m81Yr}+rfQHxf;$Q^ZRU6%lI`|EHxl^QUh4qdl?o^"],["2030001",3,1001,0,"c-m!*NeTck3<7;buloO2hQ=&V=v-V91We$S&u=)X+^UVBBxq9I*y1B<M56z}eqtJjZq;L6B1-4N!R`Wx*An^"],["001005",2,1001,0,"c-l>h!4Uv42m&d>FBD+<Z_f#8=H_?^D*&z9yJm__F%&_Hznw+%yrw92p@JMC$-#!*u*Z7p<^c!g&H0ok^8(HX63G"],["0010004",2,540,1,"c-m!*+YNwF2tzxBzc7Mqq5Ch?czIr<Cn+tV0U(^5IC8pCR0LSkyh&;L)Y#R*P*EH7v5ZrWA7^8>){f5d{%OVzfqU+l4x+;<?6w=eT${V}hcD*?4EiW="],["0010004",3,1001,1,"c-mb~+Y!Ss2xEx!)4&2r%>KLiDnTB!@|l-}Y!PBfPp#gbhSg^cLjJ(1Di=)TW=9fBek~OToFW4+rKvA(a8|nZ6^GpTLap`PVn-Sxr*q@IN?XQ#cUNO|67#-5AjTAl!g20LvNI7GqO^>q;*9QB8()QoBee"],["0002000010",2,350,0,"c-muN_{RVOA`n6Z&XAP_i!;bE$jX7B9EAH1q#nu!$$|g_7{i1>=Ka$_2D(551P~GcA<+y&"],["0002000010",3,410,0,"c-no9OAdfA2t?-)Y~{1JdjHEcLTOFa)R*uHGXN0OmI)mK-F??-W5(t@rjAy2g>xc|FRCoz0k{<r2`gS702>P#<7WC5OF}X;onLl}vzN?Kk2Pn|tdlExkNUTE0nzOqSO"],["0002000010",4,590,0,"c-n1@+YP`V3<Es`{Uk91l>MhewNq8<>ky|v;s9ph&F80~ZB_Ks{obVRFcFbh{UUmJ)c%3xL8mk+prZ|mWE8+Nnk3WWsGMs%vQm0#Ema#@yO{F;Ln{!("],["0002000010",5,700,2,"c-rk!$#DcB4D2BG3rqrv0g~DLGoTFOk~r45$`3!>Q&S+Jqjdlo5i?c|UU8>oJo$I=N$=L$crs&HI3YOakbd{T7>gf(tu5!XwnR*q7BlOTWG-W6BwvFXk1-pK)3BjoD<fTs#!v=`BFO+m+vLRh;?nGBhuN=r_1A;n&KZRu-F7=$vWH^$$pIu;RtfRk1Hx~DYUWz#w|w_8#(aADrJeo;Ap|Y^u(g90CKgRw&THgcA=GQfVAABU;Fw2H9lWLrOWEPFJ)GZbZX>!*&dPkQEy7~C(~eI|;yd;@zoC{3VY|*!<@X|^7dO9Wd#X(`$4%{inwr$Nu|b!rnX8^O%6&OywS6jbgEwta&m)^=dbingogW+H4;!I-T5o<L(^talk?J03)4pH8W;rG;#PR;epTQT)_Dgv"],["0002000010",6,1001,2,"c-rk$+i}Do3{(;MMXmtXu+3cm9ca#gz&s4tx#W_Y@p^1w^jeUB$U!I<ei+7IltHL~VIp35SwuaA7PC!PX6!7*h~W)7#pK4u7&-!b6E?e^{RDUH+W;X`%9pFeZXj#rOrT)uu*Q-8N33>DmQ-oN>mjy{O?LMjv&dxNp#C9er#y!drnzRjQLUif6(^BE{yX61w3vflLF*6wAZS&e__kT&|A<(BmGDoLFD_>4k0NXN480Oftz5ww-I!O)lcHfys&PW%Ue&H{)HPdt!|wzGG>p&`0v#%4ae}DYFN+zwxafSH_MVd-b+4T4=VrGMPsv{7>|E)hh5iV5Luj;TPu{scbegB_iuyiC_4%>AMcpgN?$<Ic@~hzJ5{rJDd?@5G!dUy?@L6nc+_>@Ecmm$(Y<2"],["00100003",2,490,2,"c-m!-(Gh?!2tzZ3zc2#0gLVInI6-JdeKbwe9$W!KkUO@=j6j4Cg$KlOsE|EYnHh}=?6>6N1V4;lv*Zgz^?t6b9$lh+h}PdlSD~F+dGkJ9(F@Bb$2b!AF?=~IO&M&Q7t=l`R{"],["00100003",3,595,2,"c-n<fTN1+{2;>m?mGlG!yhFVIiI^^EQk_Yg-GN|O9!eB&n&I09qZNfpNxvw=F|)%$Qwq~xF!ANj@9unG<v0Ic%zYLwMZAwq=wX593DYb|yg@)!yH^uABXi_|t`rpYKq>P$>(a7%sN`-FG+W@=f5PZc5r(<_L@bcBWJDBHP)vgur?u}4j{MNr_au3bQB#wtFam3Ij$0z9p%|}{vs*ik*1~@Pm^DF="],["00100003",4,1001,2,"c-m!5+Y!Ss2xEx;TF?bz=>D^DmB^*dweo>wJ!~el-LD&eeBNT+i?Dw@sRF9B{426X=-+fiEWqGQEHc6jR|k|vKb<jcd{_1SLEUJ1JotW1#o?|f$A!=c7UZ$_v5DNXGdY!2uN10E>kW$48=3"],["001000002",2,440,2,"c-m!7K@Pwm2<szug(rZ2Q1|~Ak%18BvNjY7NCXUlR9vayj6j44${BGKW%7lsIlznqW!SqxTKNa#&n5Xo6&@NZyQA<BIqtMpe-|ybT_LGkHP{p{vHXcq=v#ZQJjU&54x9D>*0(2T"],["001000002",3,535,2,"c-oCmSr&sJ44gywEA0s&;S6Z+e<5D804`5$XC&(cBA}=^VnUscl{!gbo@aEsb=-y!YCy0)o}t>HO4q|8tKaBvZt=<8P`gy|+V1`v^_SpXV~Q~*g?fvKs5$aZB1zctp*08j44#PxUA&U(!+zXF%AAQ$@aDj-llcO^tq?|!C~+f3M>aJw^$7m=y?;=dvRBOVU_LW-?{mair&(TN$ksdhKHD3t$COUUDT`oTR>7w%#Zs+kzOJRkUjG7<5>zh"],["001000002",4,660,2,"c-noAYYxO92!uIA|AKe{h4%heGt0wmY`fjh1cez#0h|GM9+M3=o1x(y0>YCzh@iljCUgI^U9R|BRCpjE8GefpC`5u7%<eU!UR!3awPx6i%(OU_0!%Spq<`?T^XnICYppjgMijASRa8{>P<t{>iHJl=RKvT7q4(3Hnx>Q8xh1INt6%w;dz_Es1NrDLc>"],["001000002",5,1001,2,"c-m!)%MHLV2tz$Yuf$A{X8++(ZE{GYzI*^<1Ez47Zg>CSCIo(DN*%(HvLlXPLSe5ZklB6>EXo@rdZpvNertoIA5(QFl?CT~&C*>T%On(U"],["00000100001",2,235,1,"c-noA*$u=X3`D1h{ly)usUmUz4Oy8nK}wcvo)3Hs0w5tiBh>-UShR+dCLqJy!>lU9LTOEgXL4NB+U!f*74CqddY`@W751H^PjK3zyuFvb`w;z8y|O*Ai;;OQn;ZE%0O*K}h`ea{*O1fLMFFJ)LsdA0"],["00000100001",3,280,2,"c-pm6Tax1-4Add=>)aq<J0}<;!1q6pYrDlGPC{y?re>vTS_nO`j0okh^&(wPrk!6da+xNYlT7j^$8>GpX&Ri%sY{8Uu2!q%e2g6V-%pS0pwjRjSGiXHogCjsxF&L|LYv}h$n7ldwLnQ|HJIuT=Ua_GmgARS`AK}Ag1>p(dd4a@e{)cLzrj_7?aChKj?q$qJX^_PE4h|_SYvU6{m*CTSNSjES0_zH+(2IkS-fQAu9k08uxTt%vGt+zi#<Opt5Bs>1E}*d19)7kL1gu_?HAfW<L_`M{EGKnFo-BU9-Ug&AK>H7yo`JK6Z;zHKko~casNlm`r^lae!vs!%&D*Q9aFedn};@6`mKUH*}h=8mz)J^RiGh6$hMU=CGJBYCwocs0pRh=jH>$e6_phj(>MgxprvxH5ufUi!>JH$6)Cxmb0$=C-ZbsJlfLvvXm0rA2X>8lM{a&YBJvq~-a|y^XxyQlpHDP}q)qb%Cv^)cQ_C)<O*f6H?*iilU)5O>nPcgka;X}#)|y+O7c=c0;8XLVzU|w(m)`vj34bHuzt*^*A$H~rq9m0v-+mT@-745LErv6bXfwm@5FhKl0`d4t>lOI_X=7ewNfelw_sFFh&UkzC!&jK+^chwD2O?zstN"],["00000100001",4,400,2,"c-qxeS$5kn48$S)D<>DQxakDus@(rPdL4kEET_s#+UI^0lL1I91Vz#zV%g|hxzOdpnG=NP6HTXi(^VGSCJj&YC(?_r*GJtnjgBuBZuHKBcj<P0+UM)ry?FE3@f*Fp>vWq%Znt>|oU;bI_cq_u|13RwR%_1U267VlFJ$}Mx)8z^wrw*O;+!MUZ}PCW*$7zJ(&PN}EUBMAVCMZEB-a7#ceCG5*fWgGO#qCpFQ*O|V*wKGp#4V14#piF@BSxZoTUMXKS}W&PC)@Wc*W_WdsO1#0l$#ItA_ozvV58?ss~8-x9?nWj6YZF$O`zzDA*nBA2Gp*?Abiy8zn1uYzc1*&&KoE@EGSUbL<6o13v|fm)ZDXL0WhX>-cr@`()i~$ze^8x6o;O2Z{AK`qJq0U{Fex+VF|XtYhAXIU)Z}@J{ekG0ubd9_Ygw7+dE9URtm|VD7wi3Uq`A<cLIdRZF4Mj~MjA`gh>lIuBoT7%vC=6~BvrNprA2V^F(v`tvM~a!l-ie{^Pq<(Ys5Nd9lQSvoC;j)S}|d~Oi1tYeG`e>tUlEG3s1YpXTJ)?#Xqj0pQnNttb}36gV+U@8<7*J4I77E1WZME&U?z%?~xqD+;z7Hs$vA_Z(~=elNC_`7YGqi3mwYoK{otl7g^ou#Fc%01?KPo;{Lac%cpTVzsg2`k1Yu4@8E-W~0Pxic1}<|oZR%s)~EWlU?X*lp`MY>zBEhfdEKA3ZB~)Nc13<XAdV6%9Lp{=FJZ6_tE@nNJ7z!aDP}_Y;FdPO5T;nn?011YSAgTBrjf?2)6Tadlg9b5uAL!n)R9%5^Ys"],["00000100001",5,575,2,"c-p;>O%}r-2!uIAw^e(A1kn2*jaLRtUh}ibrk_zWFrX3vqchhCy?nkw?sNyj6}47Mp$EY41$D3V6MR4Rc-Zs&B5&So>rxJVb8b{BwbEZPoY)%C$Cec=$?A%IIP8SZ2(ySVR#inZ46dg&H9P`T;ZyB>`Z(jF_z5u`xoS`MmGG00=FPk8kBIb0*BJiYvfU%RuCrz)&Ft4}&?aGDg_RYzjJ<Q{xpwjK1^abR-v"],["00000100001",6,705,2,"c-mcxK@Pw`2m*P8*8=|kkEV39N!uM|5+lINWIh!B6e^9GE0B+mLc=|zKw^gya!0m%sofqbAIaI|281vU?*"],["00000100001",7,1001,2,"c-l>gyAc2&3_>$Rv?F2vAvwueC<UKK#FIk$XQn;x*lx?e08}-MCY$5{lM;jjo+b=f"],["7_0102212223",4,1001,4,"c-n1^TMob=2n6>c(0_Ubx&N(9S!orLPJ;3n5g-%wBAU5map4c$6Ae8=`i{+HS2W04R0L{C6|-Q|>?SLNed<Z;+qz;kt$8TFtR0OtI-ZRHJe=V?UoblEps<|>c&sGA"],["7_0111121213",3,520,3,"c-rNXK@!6t2t_$WSGtG4kM}=Xr=r1Nw5jc)o4lDMpu$H8k@76>2a)p}A&hJ8Yz&dEiJh%pjFD*#W)>C^^F_hwQ1t=m9*~1Hl71sAGN~$8Z4)J_#ziRhO0*P|G&SG+bjdfU57pFXy?XI{cXjmrEMJ&9FL$-b%5lp!Ig(SK8`CLt8`YK-^$+AE?>b{Wo3{>_%+ON8BCw<XqQJA=n3Os@9e!$<yCt{yH(p@nc`y"],["7_0111121213",4,1001,3,"c-qZTK@!9u2;&`c2k-0upT=wjMO>@xaWm5@5@Ha501=6i{u4})<-~wfk)(9T5-msLqOOQI@}Wpjm>Krq1pwJm8AM<L?Bv|ytX$bB_p*%v)_MbRbQ8SgdI8zqm~h5iZ{HD@K4+@9v~}g~MjP-Zns{Y*^`=ki>dD!`@#r1m9EOS8=k<)e68PY18}od}oa4Yh|AA6UjDB-7){}SGUHt{_RbFc"],["7_0102111213",3,520,4,"c-p0pQ4+%-2t@Y~{gr><3bFS;Ri^^RP-7>V_BrAp$gY6#^7sH!mMDczcd3__mC{y_>*N^`;SLO876D>6RCMZzT(wmUYl^2CSq{gdhmAJFb@%lh?fPawS=deT=j<>f!4Q&NZ*s*Kw$rT)aQWM0S;M!V?%Tq4kLqD!`;GpxE@(RS51vLp2Dx4%KlL2E0mUa*%K"],["7_0102111213",4,1001,4,"c-n=JQ4+%-2t@ZHkZ++!2;ToxOck^>nb<x@QCJXw1$SRxaS|>#-95=MEXU#WAaZIIi8*!LGWg(`2O{EmXBX^|D+=f!qmV@vJ}A2C7176ftG%O<9jU31rH-~Qv^UVd&Gj3R&+gT9BU`2_rHo-9_u-pITLXG_%<TLR5K2Q=!!}ggQ?1rI?U!sJY{=dk$wH6"],["7_0111121361",3,520,4,"c-pm)T@HjG420(p`zr6Wdj!kg|59cP6}SAvsL6grp@nt^fXr6@FTh2PWf^nsYzSexw;Zc>Kb+L`L{N;R)PydXxI1Mrzc*%ZrWV8t0@JLLwX*iEy3gR#c6`k0QtK(==lv>iaC57gid`yhO`VAG40bnyz3qAz$-`q=o23P!GV61+L+x6xaHvWzCY`G>r_~VO%wb;3Dj}t`2dUB=(pbCbmu7r)Op*U!eRKc0O4<1WN$+_}"],["7_0111121361",4,1001,4,"c-n<fZ5D(e2;?H#@1P@y_dgYH`LLGKcE^_(&cGl*f{5fl-wWIzQzo#DSc6r{iY3M5H8{0yt~-^Wn);<yK}2{5W&o0=h{!%Vh=Ku80G;ePP=;;?iQg})4#~P}=*c@6HJQZQnVc7O-m2xkbB&*%@IbWh`}qjtQBusUo!tV=-2MUDvnT5saYCdz_uiL&jbe!V?uR8VgEN-Q#!vE_{OK0P7^gq>a3$F+>O?V@8vb3<9DM*`D`GP"],["7_0111121351",3,520,3,"c-rNXK@!6t2t_$WSGtG4kM}=Xr=r1Nw5jc)o4lDMpu$H8k@76>2a)p}A&hJ8Yz&dEiJh%pjFD*#W)>C^^F_hwQ1t=m9*~1Hl71sAGN~$8Z4)J_#ziRhO0*P|G&SG+bjdfU57pFXy?XI{cXjmrEMJ&9FL$-b%5lp!Ig(SK8`CLt8`YK-^$+AE?>b{Wo3{>_%+ON8BCw<XqQJA=n3Os@9e!$<yCt{yH(p@nc`y"],["7_0111121351",4,1001,3,"c-qZTK@!9u2;&`c2k-0upT=wjMO>@xaWm5@5@Ha501=6i{u4})<-~wfk)(9T5-msLqOOQI@}Wpjm>Krq1pwJm8AM<L?Bv|ytX$bB_p*%v)_MbRbQ8SgdI8zqm~h5iZ{HD@K4+@9v~}g~MjP-Zns{Y*^`=ki>dD!`@#r1m9EOS8=k<)e68PY18}od}oa4Yh|AA6UjDB-7){}SGUHt{_RbFc"],["7_5171727374",2,261,3,"c-n1>+YJCP2m+ad4j>D3|IJL5KE8TJA|Q}xtRz7@>xnA6HaVgIYNG=w?&;p;Mki5ETNQYp()^PPkSh|V"],["7_5171727374",3,500,4,"c-pN}S(dCI49z0?R~MkJp#m(T9QMBs&I<`c6tK#EeLa9&GA955p7$SsbQ?fp7+@U2PW<VG_2_XNMd}mA874ZW0RBsu{XEYt4PR5sLbCHT1$k|QOahUCUgY>1zQZqZrI@Q2rw~dc$tPh+3ZEkIH@yE!@)j?oF92V_=PSPmu-uVk1HhnR5NqNq^MKC-aL(by)>Yzkv!Zjh;JnLt5QB@BEZ71A5=@3Q!iS|;40WTV5x6RJqCQiNjDeV5sT5$v{2^j(#Ov9&vA?jF=gPVkkP}5rGr`4^N>Rm1W>t5&s=dDCZo~p&LF@>dw=xh?Mb#ZWm-+8m+No~#zq-(yc_roIWbv}fV@S_F_v%h9uVJfO^6G4vaXsr@q%M6CnWW-E^5lnN+_rt+=qp&ab<=pS0kYHieuowIwF%PZ<BEo5VfXC4*2xl=`xR}LaqP!&=>Hmbnupfj+xi8PlFm({yNORb)UozuIFj0L7yH(AuN$Ev_q9f=aXqsivppn}f3}%gh5"],["7_5171727374",4,1001,4,"c-n1@!41G53<I+WRQ(bs3_<rF3DpU$%A*HJ*jy0VnX`Q1$nX|r-F9K;cqdA&%da8NKlh|lAB|E|g{o#~3@u=hEx?w?%-p#}+`IRHj{=xcV1uv{3j_u@K@4($+2Wob373y?T{p$B8|4"],["8_51818283",2,232,3,"c-n1>!3_W)2m?C@3(x^{|ILiFV&cO~pgAb8AiN_2Ve{^jXsdfBG$|!h9P!`!q6RCfOC@iU9P`fxV#^T("],["8_51818283",3,200,4,"c-qC2ZIXi^42E-v{c8^(dxaLkJ1FS=ufc3W042q`wL7y<1j;MqgCYPCV*dq9=(-L%sOd<Q+O1l56R$(o`yPNB^>I{a&?HoQzm)=|6m5)_JY6ExQ<XC4DF9QnKO(f%7%FBEV^%Nk4+#K1ptXJ(YFpi&zr>jEc5N1{wL+q~LD?GY4O!6744FK6XtbEBKCDxpq(il89^+E-34CtoQNL5!fX|Q*#+c8pfDJG1#(1#DrXj*vXsk!``J`g>X;J#4%*nrOr`PZ*!~Qm=_FveO_v6!Sv}5)6J$)HX|M&&b?V4(4Vw!oZaA+-@bKE;8eW4|vQ-hiHx$TubW{NuJST)n{5w#Vy@orb5tKxbz8W5Rjl0Em{mrD1(-B!sY18p&iFYjF&U!v7&iGIRDjo8gu5ad)2JTGl^+59gTSOJy=gb16k%JtMXc;UM4H6-L8X^+@-a8Bi9+I32#`~z*|arg"],["8_51818283",4,600,5,"c-oy*S(f8A48$Sw+ns-}Cy2GWZ!p$wpTdjUvX9;`RRAf`OJ?2+Xc7ca1i>O@kwE_X39XM0d5{lL$Ir(nV^6_JJ|C34vt9+cKR-v%=il-(n?qzqk=X-Q1Mg%dvR?mTqo0{28#Anamdm+V#<{v*_FFJ+u?3n(F2=T8p|h=*YeR*yd}zU{C!1}iZLZyyxX``kE;1c`=4ze2VZ-WNEWCv(mbAI6+RNo?X_UE)^LKq|>(|=X@?Yexw6E4PcQYIpI?hKrSWy&jDA6X0;MuTa&gegz4QvK!jao5kN1+`j+9XLuk|cpnC88l2TAU;)JXw;)X$HyjECW__Q$m2?B#NieJc*7O5R&7UZ}aUo$85XZqQ5&iqT3YsG|RVK%+5Msr8xxW!@d!Ai6l<_Dmx7d&QNBCs5T(SyqmF!JM(n<P{K8_#IC4EjQ1-+sLq#>JmpHCv{I$%aQd$amAKW3g!!PeY5O$D<o%vyW!?3#%Ew5EP!=|#9F4ZeL{TJvk~f&d^Pz8quY@zv8~@VImz63q9Vr1$aMfD?r&Gl*xdUpsHXm;!d$7oC?%tTbx2=51R~)eM|Ad*owvtU%>s)tY4EsbRMPkp(sQIC!I1%2aKUYi|aA5G07v-+l6-6nsgZ$d<gtG!8eHe>r6!}F_l#T#%u8T06>fO1yUl-0S&m)dWp6sG5!xe?uwYRIfuA8Q5+pg^}Z(y`#<!9*9b|PKZv>jv*Ark6PNhOAYAl4$=elJp1Ma9ewV$zyVT+Bf=kLttz@XptDhkb{3z?^<9s3~<s7U`I<wd^dwihvvIm`#w4SjD%tdrN#5;@x?uJ8ECY;V@|;4hO?4NuC8~;qnSd={2~ks0Etrz)@q;z^tUPJaw%#@~sG;NKqDV-fAI5Xq0F>o9a4U>8|^?@;l5g7b{=Z1XUEz-fE0?!J5F^wRS;DEuR-Wjyd<LnpQ8+P>hP+88mF!6WNT}cs;c2CDH{_!7SgYeRXV=kbC+neI-qc+bH?<m0DUY7UR<lPRd&=^!AidJBisKoY|l6r7WtVeB~1NTVtpC<sJ)7r6e1sdclyJkW2oD>>gf#-gfa)j97j4RW~)iNUM$Sjtuj~@io#THNT_!aree{w<_36SEJ$l*P?$B6pp+j>GbR4O-;$#HawAjas2i=`&Q1EzW@F{Lt)ZiF8%lQ3Ws);VYm%9jKd9bIvr2vGk%xTnOMyFGvsnPL8vcoVehp1m>RZ?Dw>#aBp(>Ct%d<11cxhkyF+g9-EVj7d`5-GlS?Px-#kSxJ@i%FqM^6cnu!^1x)xhN-|ojF>OZnlra0>f`u=E@pIM!q#i~TUt1I<Nghjy7*`EiS4ku*}iBN-R1wB^|z9L_bRl`ayKD#nIpgs*i-|y7wzUjdU9~={kxv9mRWKY>*BJObg7qJCPI{"],["8_51818283",5,1001,5,"c-mcx!41GL2*hp?4)`V^-G4b$NZU^>1V%E@B%UMqILh}C$k~6)N#?03rQNrsWYq+zP*~%H8hox5vBwy5mej<)Zb|bG2>"],["5_51515253545556",2,1001,3,"c-l>hfeipL2m+ad9{~3ski1fxltj@3VC1up!KA@HxZl$m%1u5d_D!u31e7X{{E{nL7TO&tblQ{k)DQhz6o&"],["6_515253545556",2,278,3,"c-k$B2?+o|48x+M237;--`Ti*VU#uul4ep8npLUw?T$pz&{x~eSneT=$1hdj4IicD4A%"],["6_515253545556",3,1001,4,"c-n<g+mQqz2qcL6bpw#Q6h<bA)%*jomWL?1Q*~V<3N{Tm00BR}2d_h7o7@?DN(l~VjK7yNosrb-8&{%fd9R!^WXyrWzSz8CcqqUx-(rqQh&as77A~3=>*oCmPi~x)`6ykmCOWMnO0Smpn7t|ItkbDQ@6H<4{V~6PPwSKL`a{K@a$N<=JlW0*{=?mgag~eHF3wpf2LRX*e?TLbmJCrhj{9~jsvdC5a(Izh3PhYVXBHKe!Qgoo8_G7v8411Jz_sGYQfFW>H_xv}7c?g(ZG${4@1a^&KlEV!kaQ(5-jE7qY5OHa&#zXz?ZCG)ttnL4nbJe8Z$W+6s_O|yyw%p4?qbwy8fo*S7xQMuM$R`rd#;^8"],["9_519192",2,440,5,"c-l=(0TP2S2+K$OfcOU6>L0YacR2U@-U5`(P#`3<1sW7u2R#~nhEuk|)jqo0#y?~XM?{>A41xSuw|nhf?1DH8Wt#dQZJy^8ktnfd>(t{z^{g}LCKTvS312yLdCWxSCLhy^jHTG~)-w^eS1vNjvZfTuwmYg}+jIse)bk`qJt#C(SiYLC+T{b-;R#ia>v|Jb4EO!HzfqVzVg"],["9_519192",3,520,5,"c-n<giIKw~4BSSN0)m|qVm@CDF=Vd)Dm=H6z_Ihp2@6TP=)nLYD-LoxV?7<A^^DU=Fx#JaW65jgOWK>P7k8mJy3OF?9PKc;FBu=Oaa^5a9xgD|<(kza4*$u(<+e5KV%pJ-!^kS`d02c2H%vX}K9)Z8cRL-r9fi4GUoLjF6XSLAx-e0Mp&v9R3h={ix^-sD@7Tt{xSM7{qnH~vb!>XSfigaD%en&zDW)`gA7j@LQc^CGqc2!YiU!t<qFy}&tzZgc+dT2p+kBd7!Y*U0wLj_6W}OB1*nGM{@1i>kM8Rj-ee^Nql=Y_kOFr<U(&{dL;P_T~=9$h1<RoU2B)xrLUBRS7&KA#kpV>yr-)x&7^X$EKVrQlW1nm1Cvn=j^@@IZ_I@TA%7vgKRciTO7O3Sj8MK%?&64h#6DYc4k{LZgm@KPW3(Xj_*S?+i0(s?npmhzg*DPTj?CU=p=76nzv2Mos@C_w!!Yh6nd>nYlOy8*jd=QhP3fS|ZC"],["9_519192",4,600,5,"c-n=IT@J$_41;}<qV=`p=L(~+``;*<LwVS$N&759Y#;(i0^bzGc8j*cwPkwMJA0Hslv38+zwD1VDv_gdhah`_T85Pu<mWT@tY*s)queVvL#xb5*)Qpb%b9A5DObJ|r81+-)F7fNGIIr!3(23Y4ys1njQjjSJ5!{ey^lV|tI;;PXUmf}Velo("],["9_519192",5,680,5,"c-mdd%MHLV2m??rVm{|4*?&5#z@cjUxEKq7CVUx00(@1R&OrWdGbFjJ)T6;CJR%(tk=I(grtNZO?|9k`k5>=h"],["9_519192",6,1001,5,"c-l3J$q@h`3<7BcLjOfFCK~s_H2_2KjQHHR)r8cI)NWFh?XhH(3e$%JLB<Nw"]],"aux":[["10300001",2,490,0,[-1000,-1000,-1000,-1000,-1000,-1000],"c-k$B!3_W~2m%?xFD%gRKb|Q{kAz%MpfRLTRohue&?cK4O3GVnM&)J?JD|_!ng`T93TO"],["10300001",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-p0p*%5#s3`DmGezU1S>AyL~9G;BehYym0%|QU1hC2<VQ&3950MAsmmxw@waUyur)t1*Nz7gAEjTlYHL7J+?RCU-z0`_X?R+>KA@3}mg&Ud{Te`?DdEI(M?ob)I4d8^eeIiyt5`wSbd11y;"],["000700",2,1001,1,[-1000,-1000,-1000,-1000],"c-oCl*%iPb2+I)u!UniR?fx6(6-3m}#)~5f0s-cok7q5THnY|QA{Wmgx+;KXgVm=%RkWH#+gKhNNHLTiPs3tUcq@rw#>2h=KV}`~IBfGB>0J!;OL-8iunNM`d&Q6Yl-|zYxd&eoEFY_UPRsfEldO#KI!3JDc%H!(@&iOEKtT"],["0000600",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-mD=+Y!V-2%?DmY6)u(n*K|2F0AIV;`jhjAVE~cRh2CTB4A4GL^(96i)^ln15LE>_F<_HI)1GaU=oL9%UV3|J`Xy+X@*U1rTt&7ovdc1RCD);@B#AJsM#MEoq@Rblt>Ro1hA7n;O5N_<t#0@"],["0000600",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-m!7(G|oX2xExer*r~=9q#rY$#)5ATWzQofslw0O`bpE)8xSKxEjn#DYBuVrb^<8{wS8Dv}I025x7<J?09b0jhU>I8mgVU@v~ko!po&h_1*oQshm(SH^*(}?mR&F7>U3aHDLs5wKhJb7x5mmy_-Y1412j)e36f4yBnWc9gqjWPG>G7!lOH&wi#8cF&6lX_ly|*{>lvbjkrSS!qb&`*QvJ5_;lq9BECNc@dp~JLdO"],["3000020",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-oy&+mXaD2vZUF>k@J`M9u7_{{on^0~pA9Gno~W1oIFw0R#j3cKnP;YY}k2b*I^(d%07tEDi9&1qMlGi+HofCfD4AT<2~DK=rXLfS!VX*HEIj$!F%7{XVX{x6tf@KIzW!@UxB;bV_)81{OZlXm2wDsSdSk<Z#wd`jMI<nfin0?dg_J<6rpvVK5yIB2@0$JNd)++6opXJrAWiM-_xeCJH$(Yi*h_^<G);FuRHPQXr)D*L!Q`MC?`ryHTYb*gWSc|Bw?_!5BH!VD2fjC*`9-;+kYxnJ_K$?@PSyl853E(Gm65b=*My0ov%mKL"],["3000020",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-oaw+Y!Sc4AT((tv3iW#F?i155Uz=a2qad<Zu`x$)*Jq9d#@D<MX0F1^9+mA)m3RD<MfwyVeV$X)JuIS`>xlBm`2HY#}6ZpnmF2v(M=83o>E$G)<Xoo5;L1$Oo%jc(#BZBJEje1I53Yx7JJnQz9zOVzbEI^LuetNK<Q-uh}ktD(C*|&4GQF<tcVKcrX^hu@<3Vj(;Ytj|5kM`^v=~=INX*<{6%$WyA_6PS2R`h?U^t12^I<AboUx)hTzpC12|{#(dqz8<vrNBL"],["00005000",2,490,1,[-1000,-1000,-1000,-1000,-1000,-1000],"c-mcz(GkEP2tzYOe`N$Sh3-EQ*95#?+b6_aK!Jp5#ib*)<QRZjija$_K4h5opX-(PuQ?4TO*w_6%2NWKRPwy4RdjHSdab=xfAR*=3K>2"],["00005000",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-mc!(G9>L2t;oP`>8U4&?UP6M5ZUSk@x~??hXVN6PZ~G8zo8Qstu?l=KzuB0PNmyAQaKX1329EXD1TZw}tOLeXfhVh&o2%bZ)aTR9RT2!Yqb#?vy)9%?tVy$tUpwUg;bL"],["00005000",4,1001,1,[490,595,-1000,-1000,-1000,-1000],"c-l40%MAb^2m{a#q2AiMfctMp1V8UmNC`j*+-UfEjd$&%C4fq=mSKB_Cq>11kgdtOgHCd#4Wd{H`v"],["11006",2,1001,0,[-1000,-1000,-1000],"c-muN0D*u1L>NRwfCPhxtSkT{4g;A"],["11000000000",2,235,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@$qm3T2n4qXe{lz)3h2Kh6bOqIMHvZm3>XL$tDh$!XG<W`4Ym-B{g7sl&bznb?nP85H$aBg#!NJ5%kYm=HEL%5L%832s2I}"],["11000000000",3,280,2,[235,-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pN{QFg>22%JOYH+utduVBsnkK`*1V%*epU-xy)fD9-^z|d$n+@Wn7wq0RCcbAG&U8SckQ+1r#G0rL<?bq{drSG?+v&93SqrI<4E5I%AB6=(cU6K%XhnSr3uV|nBlZ~Pj-!IT?a-V-*hD44(vuncph25U$r>Tp_;ORx}m~eQ>@`ne>WTuZ>7(Z<~`W#5|7Ks1i9HN}p35^h0ZKHjeHOt4&Kgd@^Z!kY3WZZDao_|$yURFOR-swx`PK~lz?yR##w4rBRro}4dtD_X#_ZX!B>ZnFd<Vi1sXHY{qQR}d9f2HZ@v{-Mc^-x~@q2Hj|!%<IgAC2cBVlhwu4T#H_$^"],["11000000000",4,400,2,[235,280,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-qBNZF1`{2;>m`Yxe|^<Rio=_rH<nu?v!AC!Y3YI_)xu4<U>|76CT-20lIzIZYF-Nv4-kQv__=Rm4}ACBDN%(~!62{!!TH=1(Y}n}6-yy8j0AJR66x-5TUJ!nVxAklPujeBn)Cp!t)ynjDh4|3|R=QoFV{&y`$C*$j5~EE(V<->g%q_nTc#LMyc7Iy>fcOM4GVmXR_WwVl-W<VYjV-t?dINRme?SOL4M&7(j93;BuibCW<z<Ac|z>G%p{e^D1Tf3^QUP{FyMF@fHbbNs1K1=FIH%`V<M?!6>NL-v8*hM_jEt(nZUl6ODP=O`R8K5Lgb=3e@hQW{@F+SlMb@YyaWe&t&rtw&4ts`z*Kn7NY$uVY!3h`Qop5sQOoigf9;xUbvp8+&!=+w(0BHu~3mqkeJAZ}ag^A@k0c@#B7W&dzpE`-A#B;G3}5(_;Fo<J*eNk)i2Qj_5yPxj$odsG2TNU<rL9sw;Q}(^AI8NiG)JR^jS-D7qJ?T?^K(b&ph4$XZ7~5PQ{3$cF+IZ1vPyjUTqEYh(=$`|+qjj;8tA+F&<YT?#bRII!8mn$%-fy+^mAYo~a`M(?6h^Eqp<3_7akJ-uSD-^tI{+N3($oqeyvET;zSf?AY@t@R!gX5DtPI~&cZa{AKVfEqbe@EBBDa?8S9s~Rivm{!%lBbei=-YuRMR))~ZoL(1g#tyje1?<o$NPWdOye@X;3bnoO5&r-tmpxJ"],["11000000000",5,575,2,[235,280,400,-1000,-1000,-1000,-1000,-1000,-1000],"c-pOzTXw@B3`A!U{SEF00)i#P-v5#~osncW5BDS=y<j8;384fK6VJRV_~LgFvbf+39Tw%zI6sd%g&CzVTV9DOS?}eNjC*8RzCWwOY$h+>Vaa>my|XB(oStCG^7t>N_qXVcS5a%#C$9G#s)LH>=+GN#tBn|UEy%O54RF!S7z`M?b}j^+^DjpIsHqOca*n&y!8usdiz7<)EE&w{|C3x`Ozr#3$M)!&U2vtOi!8dN68-J^F(Nv~p)$+YZe6~))f&H>yd0zcUS)^12b-h0Vs;}d*|v0cwsi~Pw(j~5G6rH<"],["11000000000",6,705,2,[235,280,400,575,-1000,-1000,-1000,-1000,-1000],"c-mcx!41GL2m=`+-`Gr0_FoRw4wYK<LM((Y;-&RItoXBJbZ-;>25^vLq*`Bqr*?USsWVA7n!O=WDkiB^C6}JF&4uQwsvG*c6BP"],["11000000000",7,1001,2,[235,280,400,575,705,-1000,-1000,-1000,-1000],"c-lpY!3h8`3<4b@eQNe!QexXj1U(LcjbYbn{a&1)@|vWiETm4JwmC393J?"],["0002004",2,540,1,[-1000,-1000,-1000,-1000,-1000],"c-m!*+YNv~2n4qXe~%KR3+=z5jl9q3B(M-B0ECkrM|KY`Sqrd|ysfJ7DY1)#p+;%Y#|n-dKh8$g)*c<p{;A3y0;Fv_#z8nNVcQ<~a&7LaKYS%042URi"],["0002004",3,1001,1,[540,-1000,-1000,-1000,-1000],"c-mb}TM`2y2+JYtC*TFP;{ET&ltA~<;s`Mh1XzLRXgo&taS24P5d2k$h$@2yoT`)%KR!V7WLM?YTT-Q;d&*<&yK|UnH~!GEXO^neI;pK{cJYlYikfq#mS|<UvlVdPb%EWr*6}X>)SMh=CcHi5xcmFuAC;>j_W"],["106000",2,1001,0,[-1000,-1000,-1000,-1000],"c-l=%Q5FC&1nLm`%>laq`FaccSV#!a@bb3f(;1Nh@lZ@uaqR7Ez4KhT-`Rx)%aWiU7fUk_yZ"],["016000",2,1001,0,[-1000,-1000,-1000,-1000],"c-l>i$qfKN2m&d>uM|N4^_d0zEQyQ<0@1{37Gag)LK7!8$=+yE>2Ka!-=}wWVKkDUUk@t}4~q"],["30003",2,1001,0,[-1000,-1000,-1000],"c-muN0D*u1L>NREK*T==23c9ze*id41)c"],["110005",2,1001,0,[-1000,-1000,-1000,-1000],"c-mErxe)*{2m>jC6cxbr-yU-ka$s)&=ouo!czRK#uUwT;<mwSSYeI8M5oXU5oTl4Kmx=<c_9GYMR8T{GOpEWuhWzdyROc6K"],["1030002",2,540,0,[-1000,-1000,-1000,-1000,-1000],"c-l3H!3_XF2*Nr9U)g_3bE3J1Kqxff8cEwRMGb~Y*_pBVcl_xG4(13$"],["1030002",3,1001,0,[540,-1000,-1000,-1000,-1000],"c-m!+*$u!j2tz$Ye{BY6_a6_n97&M+6mc0GAaKkST%#TW*MM6ybCROu5cJi=4^Imz8wISzcshGZL+;<&xv;*9Sw<}lE5YibWjXKQc>#~77Iy"],["0000200001",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@%MrjJ2t>CCuTTP{i_m{TOn~U9qfb$m&jOC5Vg1lrrbJzWorsu_r;~fm)x-u@fhV{OjqNPEh-d*RB0<TGr|6R_)m7->KP@yie-k{XEAZa1xVC949k2O_5Bj1i7X"],["0000200001",3,410,1,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pO!SrUUF3_x=Tf2B8&B&R6${?~Du1(2#R-QGYTdt3mN&Ey1`X}?1DPxCy>#bskR8A5<yUKpd1K_dfrsOO2j6F;&Za$LOy_&d@s#)vVR#Knn=YT#B>Ym7y~5-pG)NJw7J6g{uIF?Oe5&LON@*tDwEs?|L}HxaXRBHfp4y3Grev(>B;@vS$*GA+@_-$FJs*s74X98kus8ngz{cKgSlw)8({(jbGm_n#2eCpuvsCLXcAkk;RMJY*RsdviaM(mkD!dF=R#t7?7!6Wh#^lm"],["0000200001",4,590,1,[350,410,-1000,-1000,-1000,-1000,-1000,-1000],"c-n=IQ4+%-2t+xA{S@Q`qUQcbb0T1qHlyux1YB4ZK<V(Lhlda#yZ~a1Xc1N*suOME(%=`|ktnGXZM$P;+IyL|4F*mLI$ifEM0ce%-GZxMr{RBJ#`~8RKXC(R$yr2-1}UXxJ&rtR9&1xUYz=BLs`qMZ;!N3Q<zr@IPA{7>(_fBbEuX6BF`f"],["0000200001",5,700,1,[350,410,590,-1000,-1000,-1000,-1000,-1000],"c-m!*Sq{KJ2tqx?{0eygJCbVKNxD2^5VwfI@#WW9u^i53+}0a)mRtroJ4oOhwDA3hY6=^YiKnBko2euc9S7HS59$"],["0000200001",6,1001,1,[350,410,590,700,-1000,-1000,-1000,-1000],"c-nQ1!41GL2m=|SU)x=v`)`M8;L-BPNd!A_Afm|lx0a)?SYSE2B;6Gy(_dUb?v!kq$N)%+Dq*QF2F^)(j`4d_m(zMT#-c;dkr%n!8WI"],["1100004",2,540,2,[-1000,-1000,-1000,-1000,-1000],"c-n<e!3_g32=fsAk`2lZWt`jpjS3D4NPW~`;sA~mz>(M$uRdHLf~4e`*rG1mQ$EP;4#=X1Bf(nhcV)go{U%f+m7;-2;x<~I5$12obwWq|8}wh@tg2@t@oAV@YtjsnK>~K~yBF2ra~7<qjpLl}gnax9Ot?4c"],["1100004",3,1001,2,[540,-1000,-1000,-1000,-1000],"c-oCl?GeQw2+I)tD;rd1sP4ZK_axGme%-xr3Lyjq9EO}yy&S}=#mWHgU{`2xbss2{4A-RvGCgca5(^#k0fC6%@trV;l=+hQ99}RcM5q?u^geff&14P*Ti3Oo0QO?C8&s{<VbDO9j9r9cr_4N9Y}U%5@xo{5BmWWH2+SL-E?<A&q^Z)x$SYc4YX{IWK#n~?6}?;Q9$!dq_n`afv75fp_nY+(!s=5P"],["0130002",2,540,0,[-1000,-1000,-1000,-1000,-1000],"c-j?+!3_W~5P}%Ox3~Y2O~nw2!o%1ZiP|o0LCkUc<`0;X20#"],["0130002",3,1001,0,[540,-1000,-1000,-1000,-1000],"c-l>k%Mk!E2tsLMk6-~w|K&OBC)xE~a6l1A98;2K%p>46_+@5JQj{Em#mspM>w>J1%27~ztU~Hv*7!l3-o_+0tzn%ESL(YuPsh2E{Q`4#7Fz"],["01300001",2,490,0,[-1000,-1000,-1000,-1000,-1000,-1000],"c-j?+(G37V6u~-#-(&wJUyepJz%kZpq^bL1*P$*rdmWQ~Dfa>469?G"],["01300001",3,595,1,[490,-1000,-1000,-1000,-1000,-1000],"c-p0pT@rvG2!!_#zOtO4=>CUu0<5ei>!ELik>yW;pyEtLxhW{6V1QSuvOZ)4BFr11CtWjAd?S9u$1p~a9Q62p&#4ZlNW#0Cy0<n@_F8VdzOHY~|J3OnOh1^zg60qG8kvPTi`gzUrTKWn3RfpAU;"],["0100000020",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-no9>kY#&2!wBl{Iy5uO%b#ILa4x5QBbXZ7@6Y<IFbvEkk=SMx|lu$(l)+5%6(pP%&>@M2lo6_**`A;dDHCU1o`eE)tW|<I8#@v>NUjN{)gip7Wczi@f!C}rm%ABIkN>bz&t`voxkEZCT(9G^*L("],["00020003",2,490,2,[-1000,-1000,-1000,-1000,-1000,-1000],"c-m!-(Gh?!2tzZ3zc2#0gLVInI6-JdeKbwe9$W!KkUO@=j6j4Cg$KlOsE|EYnHh}=?6>6N1V4;lv*Zgz^?t6b9$lh+h}PdlSD~F+dGkJ9(F@Bb$2b!AF?=~IO&M&Q7t=l`R{"],["00020003",3,595,2,[490,-1000,-1000,-1000,-1000,-1000],"c-n<fTN1+{2;>m?h4cg!JVfq)BBrcpCQQ?2H!cQwDG}gwg>PG|;@XIbnV=;SA}%6fnOW#Bgyhs^_nG|#zwy09GP>r-KI=X7f2@D$)Bt_Aw5q9U>tD^hwRIdHVKYvED50fb&*-~3qEvyaRoAT0V~geX6ET5RYRnM|MkDPx<)AeRg%`IP`$60?GdhR?tdA(XL-060wURvP"],["00020003",4,1001,2,[490,595,-1000,-1000,-1000,-1000],"c-m!+(Gh?!2tygdUs7B^tozT#Nw8H<-?ax#2o)hA@AB%G`^_#w6Zx~I3NRA%=ZKaN-)XZ|0ckBKaPgR0sr&|lkJ%VyUYIotdh<>It);c#)|f~v&!Cz6=Ds`Gi{ATj%(oAP^#s_h9P$"],["0002000001",2,350,1,[-1000,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@?G3;n2t?ly{)G{+Th#prA{DBs#y&$lKJLH?3hPHHAw@=ux`?O{ZxBA$T(Y4#&<}o&raQ)NW;MZ*F35J{O2*|zY%BH1pOe~sZv@ww3HM2BEo;#WKI;L)94Yh"],["0002000001",3,410,1,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-pOz*%5>w42DyLud*FTk}kyl+hH~bxFX8z^^HXG=Ntu4ve^j=)9VT)KF#wi7q<u9YzP5@MPZC)2F(oMsa_}gP5wwd)wufz@ONZhj1glri;EK%^}tnBHOA^-%@)XCNJ!q!9DQF;W4zshxumcjA!}FbwRiUfJw(hhiS%5O^;i_BRI98O@vSezIz>zAF5Y+s*t0`EazI^o_uwc{nQi*VzqZbAD`}7~71vv4{obWtheeopL~2;m?`)eqMyDU{XV$bf_%`3})3xfO$tOMm)!C5j"],["0002000001",4,590,1,[350,410,-1000,-1000,-1000,-1000,-1000,-1000],"c-obaTXMr73`Mnw_R|<P5QNAcVzU4BbgBn(z;VXynL(04k1GQRKXByz2EM-GinJ^tNcGb3hxzM@0Bh_uQVWas2xHD4NT2Rgg0#jMS!w7%2(A_OSSLxm{%h`wIH^e&a?`9)xQ*oLgHeNs>N(=L6p}-g>RGMS*Z}=tpCO-#p>vHW6C5HkyHmL(r$FJ<0{n!YsETTp&f?`9xLelY?VcTOY+eqa>G25P7a*WK!n))jV8Omdwi~D5uo-LDbvZ-(qpqZX3x{b%cZF_W!^tedL)ZpdYmfP|jZxe2?9S7yV1C<v0o;ONFa"],["0002000001",5,700,2,[350,410,590,-1000,-1000,-1000,-1000,-1000],"c-rk!$#DcB4D2BM1ttOQ+7Uo9&OZan+(;Z_wrU@KxaU9!9W5as!ehj&!G~XIg-<-!@b_k0T;cUlN(Y!%9F^{}4zk&Ko08??S+C2Opiy`~RQUvS0$!=mq>3WVi*q+ggQQi8B0%JcyAmxU2E%kn^*p(r;F13wQ)I|UIomeYW5P3{SrjD=CRM2R`TzWkU%(d&mGt#If~ga-Ky#~dL+SLIa<$1v^z_aJ#Jg5@@U%++dh3MNIVh$6%6A>3a%)A`5wIt4&dI%XOFPKTz@lpNdW@LMxgs`nCUx&7Z1XUxo!3xdF54ZpC*`-2TaPZ2CuLmc7GbhnY5OC0?Ai7>o}rWrW;@@d$ZuIj%OtyIyQ_^e$4TvWxHYb?*9KXtWG;GADYxO|)wWyV6TE1PIPTdb)3eDQ>%47@-Ash+X_4$erj3M^S1NlTP1}3{i{TiwV9WPE{tSKqWprsO"],["0002000001",6,1001,2,[350,410,590,700,-1000,-1000,-1000,-1000],"c-rk$QI>-s49p?+7uXAEuaL|1{x`_mBm@Le&~~@&zUQDufk_4u0T2+BMqlIm7Zf1a1{s5`<7;agNw4!>KSBunpzs~XxR?7qfpZS}aC&*3C?sJ8Y2q)sQg;Fx`f8y%)Ingn=jObjoy#F6222wj^Da{b^JH)KZJ1}i6gp=val1ti%vq7_R?xH+b72nDWxHrwbW8833`#G<cwH?kc2rR9nOMvKeRg!oD2@Topyi`IFpk=I*4su+-#uabt3++dKDn47AFHT!>$0*;%Uq=ycYU5sPxgjOQ1cT5?`7@mMxC3B5AY5sz(x@^iNGBxb#kIvm0#gARdH4M)~(Dzjmk|2>$%x2On=Fe<l?`wMH9RU_yX71{(JPw_2EwOv{kV_4|0BfZEta1D_ESbbyzHqf~`X=@z~xCbnl@*`f2!IYA;;4@YnbOB@uVf"],["000200002",2,440,2,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-m!7K@Pwm2<szug(rZ2Q1|~Ak%18BvNjY7NCXUlR9vayj6j44${BGKW%7lsIlznqW!SqxTKNa#&n5Xo6&@NZyQA<BIqtMpe-|ybT_LGkHP{p{vHXcq=v#ZQJjU&54x9D>*0(2T"],["000200002",3,535,2,[440,-1000,-1000,-1000,-1000,-1000,-1000],"c-oauK@P((2=gO)E!ztU<o|Drh7%H{Q@d)m0@N6i0z}0L+lIQGrEu)~juBU#QABuJAHR`4futZ^y>Z{{Xj8Hb<x=7$BKQ;a$?&d9nA&k1+H12+Hk9~qOI>^H23YK96>GDL8%ovtxA`#floGeNhv-Da(H-yyXrpCrL~1Y|EIG(On*=A9E@!)o*(b|4+YLooP0cT8<C$gI<{w(YNg@"],["000200002",4,660,2,[440,535,-1000,-1000,-1000,-1000,-1000],"c-oDQQ4+%-2t@Y~`32zuiQ4;L%_%4*Y3;OqijM380#3s_OJ>7nIU?#W0%1iPGZGq2oB6@`j@oLR#HyHWvlkH0LIx-NMD?|!i0bGR4M#8k9g>LjIre1yh1_oWJXv*j4v&+ZvqdR&KN-T}>Sr!)F5PdQ5JL~ka1C2fonvZ|%a>H+dU!kmtd1`X"],["000200002",5,1001,2,[440,535,660,-1000,-1000,-1000,-1000],"c-n1_Q4)Y42t+wVzknCWy8q#rcG+tD@HvB&yj3$&wr<_3KWxRZHVl@Cpi;gWDX;Z2>Eu9~J2be3k$txAb?Z~k)1VZ65=o3@bXX={KqSbH&@c4uia!KCbN!9hh*HlTQ+#`K&8xXpA0sItEd"],["000030001",2,440,0,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-mEr+YJC92m?EWzm@@X|M7@zKobwjI{*peIP5m}lZq{hNuo*KIx4XaMGp}Em;15y4<KoO06NzX9R"],["000030001",3,535,0,[440,-1000,-1000,-1000,-1000,-1000,-1000],"c-mczQ4Yf}2t$2{{MKgwBfJ0Q&>X6@&7NdHmNBp>Y>a`jp47lW;xJFwiYOJq(-HB<D?%dWlfCGSpgmQqsOh|mgrJ9P-Cf&P$7hrIn|T_aIo~EP)@@bh7p=q?Nd"],["000030001",4,660,0,[440,535,-1000,-1000,-1000,-1000,-1000],"c-mEnF%keE48nLs&rQJp|FLJ;G)o{rX#5nqs@}44$vqHRi9S9-c1s*dGKJ9v9J&X}"],["000030001",5,1001,0,[440,535,660,-1000,-1000,-1000,-1000],"c-no8K@xy42m|v7Jq9@Q|MztSY8^U`?j>oO03-ul$~IpdXMYVoR@KZx1!@&<%Sh+tOeIlKkmVSL!o9yV3bz%qdQ(ZfkbReowsCj(CqG|)0Xte89s"],["7_1171727273",2,440,3,[-1000,-1000,-1000,-1000,-1000,-1000],"c-lRR%Mk!E2tp|$CmS#n5c{vpS-<-nbN~TIa&k#c;E=k7$e(u?(gDzkFK(f&@cU2i2AdH~TjE4~W|mq$kJk}K"],["7_1171727273",3,520,3,[440,-1000,-1000,-1000,-1000,-1000],"c-noBOA>@I2t@l3v%=X6>^1klm^Gw>F<Nn6<pa$x0V)U24;qI+aAN_Lht4WlL_%jkMC7WN@LdC-?RxUorc8(l?#(n)tE?<sdxa{D{iY4zgKg$dC5Dr{RIOXkObP|>yvE%8>{)lGsYB)I^Dp>2EMHx_=NqT#=2xZ}e{Nf6-(!(&&i=?4{G`Mp>6UZ{Z3bgK_tvjuLhu8a?>{X"],["7_1171727273",4,1001,3,[440,520,-1000,-1000,-1000,-1000],"c-mEtOAZ7f2t+vt&R&ZBwD-Rl8H#AjyhP<!g(8iJ=$UHX`sNk&f!kqgFd8M&rU?C$e9o(6oK<sk2WP_)UaT7oK#ll;x@@!Rh$$wlG&7-=eGq}et^6`^I&(>_*;~4@G!9hcW_PSyZT}{np5ps#)>=G2vtlG<"],["7_0121222371",4,1001,4,[490,595,-1000,-1000,-1000,-1000],"c-noA(G9>L2t;oY^#5>#y8l*9!D5Rh?L`#jd;qvk<Rj&BUuwK%!>&@iddkLmdE>PNu-Xc$6cPW9%3D88&}KEfR3%gaZK@Uxd`hFL?Sp8(l)e@^&5%m2AQ#en9Gx~O(`e)}OJ>b%g2}@K-?~TlJ%nRb?{LH8xd5|)Fr5"],["7_1121222371",4,1001,4,[490,595,-1000,-1000,-1000,-1000],"c-noA(G9>L2t;oY^#5>#y8l*9!D5Rh?L`#jd;qvk<Rj&BUuwK%!>&@iddkLmdE>PNu-Xc$6cPW9%3D88&}KEfR3%gaZK@Uxd`hFL?Sp8(l)e@^&5%m2AQ#en9Gx~O(`e)}OJ>b%g2}@K-?~TlJ%nRb?{LH8xd5|)Fr5"],["7_0111717273",2,408,4,[-1000,-1000,-1000,-1000,-1000,-1000],"c-nP~feFAc2n25tJAl7K-6H!>A~kJDLZAoA`~E{RF)VAkOw5*V-JN%DTs~NB<Sw}!aeS&FjgSy0y8nrYFBDlaH!pbi4z%I{RtFpi"],["7_0111717273",3,520,4,[408,-1000,-1000,-1000,-1000,-1000],"c-o~>(UpTR4AT(z8wQAXz?mYj{~&&6JH!p4z0#f@q(+Vvi2@kJ*B>-ULc$3PoSAr^T9%ZQ_eM%-8k~_0y0*$0WCBRq(*-gU1R@<Jo$H!pbSCQ%ZbM%1E|Og-AA;n+L=*>D@yA*6!iZeXl@A;%)(Omd8DMwYp<L{|DO<Rs6!6?D3Y0S*ZG$`-E3a#)MeSR8K9-C524cJLd$^3tViXU}3v=^pQ15(-W|akxls$S>Z;T!?{ry^0OWgB@UyO!Z<B|&h!SHvDQI3Z>pC@w<5x~9+%~0#+sNbSZHicL}#J=s%l-<`h_}l82`uqNDuGU}V4!r;"],["7_0111717273",4,1001,4,[408,520,-1000,-1000,-1000,-1000],"c-n1^Q4YW$2t&CD?%(1W=I(zdvX;5HkG((wwH31undy7;)qAtFA6!pO(~+9}lSu!KFypPY_iSI7^(EDcM+FdUNJo${Mg*6!>3pS4szu5S>)7`wRPu?TtToH~VhW)2x>P?aCgUmQoN98hE*7}~6tN`8"],["7_4142717273",2,440,3,[-1000,-1000,-1000,-1000,-1000,-1000],"c-lRR+YJC93<4R#uPz{6!2Ks{6slg6@(4gd488Cj3Sl)N@U!+c4MBFv<O6(VIknI1g%o*;b=fpN4jT"],["7_4142717273",3,520,3,[440,-1000,-1000,-1000,-1000,-1000],"c-m!(K@I>R2m||wJ)w7L{r~sOf-do}lTb(*AXz&f9G1Z>21RR#2AAzy)>rt^yZac!9gfJ{0paBSpVX2xDXQQ{T#COinXXbU<9aW83lZ="],["7_4142717273",4,1001,3,[440,520,-1000,-1000,-1000,-1000],"c-l>iNeaL~2n72bF6WGz|39xuXMst9P+|%EAZdHEZ$#Q_H0;2EP~jeT5j5%ZC!tZLPT`2mbllZitEzhrQC&SV=LIXj4le"],["8_11818182",3,520,4,[350,-1000,-1000,-1000,-1000,-1000,-1000],"c-oauOBTZ*2;>mm+U^yu5HR;Yldt?tZJI1P@dE>l69B{T^8tyX-xmfvOS!1{+-sDqYQ2=x=oxh);^3e*037vt#9pC{?IuJdopFUjR}}z*y#f7XL@P&V%BJ0_%hkA`DfINap`XoJXv=tm|3M=i(9}|W)E_~22ipQ>UCd&kN1Tkda_V^_Y)7V>Zy)czyJ6pXDhZ2W_DGKgCpD1CDA!|32Vy3AbfsF>rklgH*I>!K#hVqGPPh|$I-FW;9(a8-z43`!-SL!{bJxeW$Qv=FT?Y"],["8_11818182",4,600,4,[350,520,-1000,-1000,-1000,-1000,-1000],"c-noA*$o6C3`5fhv;R2I0!RNfMH`bvnoIj65^RV;gqU18#M0HV<VF&@QSThaJ8_cs=0EnaypdI$3_wJc5|5EmxJs?{WLDRvg+7pd2y3YVE9{ZuuClAcI0&^a&761xfyV8~!pom_5=XUQZ=Ke9Zzq1LZ^mF@cjlOLegToaE4u"],["8_11818182",5,1001,4,[350,520,600,-1000,-1000,-1000,-1000],"c-mEr(G7q=2t!!}@Z0v>f4W9EqQ)0UX(5<3vJtn3J%0A@UJkD?G#}hzZo@;aT18PoX7+8SZ{N|m0jdB4OG$QftqbkMC4o1^pA<C"],["8_41428182",2,433,3,[-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-no8(Gh?!2t(f-IDljU_n)jMfouIUKp>C<7KS-0BixSWa;xa&IPXCw6($fhW!HA4Mo7N4L(Hh}*YkrH<0cX("],["8_41428182",3,520,3,[433,-1000,-1000,-1000,-1000,-1000,-1000],"c-n1@K@xy42m|v7Pt<!MJiz~dtRob4s^cCK$OM37Ox<uH5W&Je&@vHu<@2hwHEZ}`S5@o1t3nYPZX?ZNe=$gRCeCtN0gH)X^*n+besK5f&pEV8R-baugvY}PES(s8"],["8_41428182",4,600,3,[433,520,-1000,-1000,-1000,-1000,-1000],"c-mEpOA5e12t#v@ME6za{>PJ!rO@evKz_i`_#-q)@N1gF&O9pk$X#YF&8|l}F1B~a6_HU{F=S?q%h%RgH@!#<ga"],["8_41428182",5,1001,3,[433,520,600,-1000,-1000,-1000,-1000],"c-l>h!3_W)2m?Dufw#K<e#C;&cs#Bp1&YM4j!8;9EeP6c7x&QDp{X!amQ_<rE4(gZuF-61m<(h"],["9_118182",3,500,4,[350,-1000,-1000,-1000,-1000,-1000,-1000,-1000],"c-oav+i}Do4BR5}OY+a71tVO9bNv^>L_z{=#=gw0Ef9LF763tQ>lX};zY8k9ox90sUv-w{ymL$Iil6E`_+%SAd;mgxXp%X}eA!csF-g}1_XkAp@fp(KwNn%%mKBD=p!`7;g10C>8zd1vn^&LXNtL8@QgmhC&dB`dOm>3BIFzL_<E|6iIII1Gg0eG|^S*+yk7_+n>_vJFL~6}d6tz~m%bG7x+I4ulWs7TO8|B&RmH*wnOf`u|CUz>D0=r5sHO4YJ2pUoSUF%dXY+cIwe)Eb_YcAzB8+d$e9<{!;u0)ICbF95`*L?_nAMp|s^t$61-cowY!<~)8xLzmx0l}e_ZU"],["9_118182",4,600,4,[350,500,-1000,-1000,-1000,-1000,-1000,-1000],"c-nQ3Q4+%-2t>JvNxua>LaN^XOip&iq-mPI85I{;RD^W-W|1ClQh?xEkb7==tmq0Mob``oH(qOBmbJ$NNM|5Xql&2c?T0j0&iSHc-YtQQ?xT+`Di*OR))N;M?ZX}(7tyHrjFjP`d>#DgNNk>Xubfl#&$m%+a5Va+WP>!(`C1>#3Qzi<6Q*z5o0L+v8In&_3OD8lwN~yUsI}GBn(K#)-)4T)G*s>QYB~P"],["9_118182",5,680,4,[350,500,600,-1000,-1000,-1000,-1000,-1000],"c-mczT?)W32!p+d+GnS||LMZ~DU9_Kl3-Ax0`x}+e66^4NhZF#`T)$$S4z%7N!OaVpeiu4C#NiFargGgQPS>BMC|<n!Xy;r"],["9_118182",6,1001,4,[350,500,600,680,-1000,-1000,-1000,-1000],"c-l3Hfe8Qr2*P|s`~OMFiWb-u7>s+wv-*{wHqX<98XSSm3<G7Va&C@y3?c"]],"sharp":{"7_0102030351":[[2,902,1,1913,"c-oy)*>Qw03{^EyhE3YQ7S$x7YE5+7^6v7J$AGQ-1VBLP%jXt1r-j@SJx@}$$+ivNbrd`7#9lU5VWn;O+SE$z_ORPw#Xe8*LA91Tppqh}rGQA1Wd$Y+z+_hA!l94lSi!|~2&G=1ACJdwg(?uYYPK)AYxooyB&xp7T}<p+Rb07N_FY_IejXuaB|8dcU3dq4MeNCpUgoyG6~o<<bV{{Cy_XED=Qykbb*b<v(>O|*y$LVy!NZYzbR>}P8ub;-Y6AZD&d1;~#?dMERD|bwwzC<sD?~uE?qELj1{jVQtU}{2B9rpNa4Fc0FBiW`u?45sJ>1EJfLR=cBU%jcfJV8)tGTAiHIP)P98z7vgjt`JZ+=G)25;)2REr&#3VWVLc+C)-RmV~fZM2u`moA?=8jim9T8-kg@pWm5<<)hP4F;!M0X;Ief_zRrk9<_yUrLF7_>?RQ(8~MA?bXSB=z#N=xu;%*70>Uw@_br!f>UW8QcGNyd8ujL^w9={R~^p+$){m^jA}LV${Ubt#yLqCJ8J_apDDiXgKCPDkdX2YqHlz`U3*|%X!^(6oLY;?{SN#v20_bv|NaMTdz0R7x!t!@Mk|7L>V5z{N*Ld7kV^glNScMK"],[3,1001,1,179,"c-l>iiw(d)2tt`gZVSEcKNBg|URq4>!xLy}d>TXrJ_+x3@?jW^Ao)wipUc9UjO_oxhUhyxU4~G*C8@Hkp3`M8)0_6yKT2Dfa&`mo<tO|"]],"9_414243":[[2,625,0,93,"c-lRR0SW*x2m<{}x)&_}|FT#SOhFD6D2z4{BqE?`2yO{VMgCti#iRD_H%InxL#6xY^aEg{4vG"],[3,767,0,119,"c-l>h+YNv)3<Es`us|MWfI9n6R*{M#asIlKfyKn1>o_sZ0Q<_FH23fb@ZODN(jAC=L!|d7GPxb2k*bze4Yde8=>byQ3wH"],[4,891,0,75,"c-l?L!3_W*5JJ&kgdH%r1!(`J5uJG1$AJW(g};oDNF}{teo5I=*l@cj+|O#<?6nWbW((i"],[5,1001,0,445,"c-nPO0TO^92;(o!4}`z4|38O|1!!K^NRi1#iVzliB(L%ifUOd39$PE=Ab_WJlcE7u_VC+7K-9H=Sj`Yqf`ulgpE}jKwh3glcj}BGJM_iqqqCG-R<@q66|M@9ClgLZru;i=`RMizw)*mX#$Sfl<-z2rX*`GdoHoX=KU_CT(}r#"]],"10_4142":[[2,304,0,45,"c-muN_{RVOA`n7VMHNV^sjK}{RRc2ARn^o$Bv6f+nVC5Nbu9)A"],[3,439,0,137,"c-lRUfeFAc2n2tKZV>g|K-2x_lA4h8!~-AXfkkaUI6N2w825x1C?XKkKkJ_!n$kgldQ&bFWV=^O4YWEPWSP6ab7tn;L}W&Miy9VR"],[4,675,0,121,"c-mcx$qm3j3<BxJ273$G{yVdRl}Dt&XE=b>;ID}Q;>#y81!N{nF7oYbzdfoR(o8fL#)N8l>qF72#x4rd-1`6x1`{{"],[5,849,0,147,"c-mc!Q3}8?2t#v--N4lDzxMt&lbNm*wg(!LAOa%s<@zT*NzXJhxe@~OT{^tqFmTfpz8kIZbyT%RzEn@gA=bp4Q9L`H5by"],[6,1001,0,195,"c-mEs0S>?*2m|{U%09sU|1`1!YTOY7N-RK;xQm)RZQ%+2gn`;T#!E5uM7j+2k8HtZ0;@EVX$9(`w#_nS<=j^dg$R+07~Va9WI-<S"]],"8_31323381":[[2,683,0,111,"c-k#W2@wDw3?hULWF`>pU(AzD*$s{dFxoNY8@&$9gd{ro3NYe)Q+s;kY{c*9l-4%G>PKoVm4Tgf0V!S(PX"],[3,838,0,115,"c-l>h!41GL2m^13stbV00EPWGiwciaJz)u-48!KneQmZG*fC3C=H7=sw^nq_K|zdCI4<?Xr|HRts_Zsz7M1w|cajUu"],[4,871,0,357,"c-m!7i4nsv2-6VV0LTJBrs)3TaOJV@oKzf-g)jhxIAZ3{uKqv_@a|rSD}r7MN)1C!PSOq;6O}Ag{Q?)BzwGg(MMN8+nvA|-X65J}I>Q#+-Qe)M$+QwAdC%zVn5rE!qf2RSzQ#tstb^5>UX?yweO}jheG@-nZz*d"],[5,1001,0,245,"c-mcziwyuF2t(P$b^_RcG$P31=Ux+wmMW5Xon>+RCdie(I2<QJ_l_ao7+U%09<DzC?s0?)f}}p=#-3GeRn$zZ@r*2#7W~@P+f4EOBD("]],"8_11212223":[[2,891,0,207,"c-l2ffepYg2;zwC0&x$_GrIr3X(np1rBnbAw&*Gb?!67j^YouEV&LhSk#sMY-YEk!qy2RFCR#^AZ!Q9<nq?rAiQ&HK<21W1Uf&tatWQAk5=#B4BpWj"],[3,812,0,557,"c-m!9i4nsv2-7Y}CIC-Sy8kx10tP#2#1Vmb%mr|e*qHG#c~_3ra6Q_yb~;+T%0qX=cXyuW^p&F%l0w-?v3QB9ntD^)7{kdKqe?YioIVYjthptDobXxIK~(F5dk-LMbH5WCq)v*M`Qzk1lX2Z3>yl7q*ON39nK!9tbs>!wi0(JTI<r?)_%>n>{@m`J4*(wvGk+gO{s2PtQLF"],[4,1001,1,2795,"c-oCt33lxu2xT`(S0PE4fp0Z=>*jnWkxV@wYqT<7&=x?6p)R_~Z8G?Ll=QPQEDNvC?DcBOPeq~lJ4-A}*{|?Q3oP+nWjwjRowe2wK}V$xHbmTn_Qz<2G0tOc0IDH6`?jMP5Se}d-S=}&Pcgak=gd(8)EL_-K)j6Y#r8-HV}F-u>3>Tre8P(#il62s=QM90enEVqROC_9Lab*vCt}HB%Sc`+qkxH(S;B|-TLjDOP25b|Xw&Lyec?HCtmph!L`5DSgSCNwcZZ6eyfpo3wS0=CXKL%+`;bCI8z;h>Hu>E<zuy|XrxCfJLGAXUrV@{_1Wkc?U>%XSYeCp3I5;jEd-mN?;NEkuEA;MP-3$^b)>A#!y_r=_9tu75{P(E{Zq&Fs;AHo|$@~$MlI>#vQ3rxfNxkd5Xp`%5$cP2HP^V5eMT@t4MmJ1`$P;~(JWjavb>P&!cFgtJCwDTz9QX|Y6V;3g;K}(%kLk?%IF9pAjaS^HJ~|7pE6)MZ$OXb~xCwGGMT&al<|uoogpG*|7|(~>bDQdcVIr+6RqkSev}p2`c-cxdy0zAT)w0?d{oHR?uLqPVF;~SR>X4bUHNmK!_W@P(>Du*rK&85o8E1*hrfXIn%go#Ic)uo&8E0?%OkQ5N8TI8K4)SriT_G`b$YkKuwShYLor8K)(wk$KiJH{)b?5OOkXsd7<rdiUVljHV8a6Pj_?u%rnw4fUYn`&1QDO44OmSuqHM5?giV2sNg2)W!dq$8Q3FXP4>=*4(h}B$@L{DVWKyi!wCYeurkt*kF^E*g)a_|L+-|fYa6;k3%A_#D#zJ@UD)b*?#Hdz&!k3;6P{EcC%tmeg{NFK^Nj)?i-;~#Y|)Xx"]],"8_01212223":[[2,891,0,211,"c-l>iff2wU2m>=jH!x0s-9q=@#%lt#*9U_M3Yh&<&1>%lsA=0}$cBSF4P5T-l)d>w#swLHxP{#ip2{?1Af0q5(YCaX_I~$K*<7da)?5au)8y>|tA`wO"],[3,812,0,557,"c-m!9i4nsv2-7Y}CIC-Sy8kx10tP#2#1Vmb%mr|e*qHG#c~_3ra6Q_yb~;+T%0qX=cXyuW^p&F%l0w-?v3QB9ntD^)7{kdKqe?YioIVYjthptDobXxIK~(F5dk-LMbH5WCq)v*M`Qzk1lX2Z3>yl7q*ON39nK!9tbs>!wi0(JTI<r?)_%>n>{@m`J4*(wvGk+gO{s2PtQLF"],[4,1001,1,2795,"c-oCt33lxu2xT`(S0PE4fp0Z=>*jnWkxV@wYqT<7&=x?6p)R_~Z8G?Ll=QPQEDNvC?DcBOPeq~lJ4-A}*{|?Q3oP+nWjwjRowe2wK}V$xHbmTn_Qz<2G0tOc0IDH6`?jMP5Se}d-S=}&Pcgak=gd(8)EL_-K)j6Y#r8-HV}F-u>3>Tre8P(#il62s=QM90enEVqROC_9Lab*vCt}HB%Sc`+qkxH(S;B|-TLjDOP25b|Xw&Lyec?HCtmph!L`5DSgSCNwcZZ6eyfpo3wS0=CXKL%+`;bCI8z;h>Hu>E<zuy|XrxCfJLGAXUrV@{_1Wkc?U>%XSYeCp3I5;jEd-mN?;NEkuEA;MP-3$^b)>A#!y_r=_9tu75{P(E{Zq&Fs;AHo|$@~$MlI>#vQ3rxfNxkd5Xp`%5$cP2HP^V5eMT@t4MmJ1`$P;~(JWjavb>P&!cFgtJCwDTz9QX|Y6V;3g;K}(%kLk?%IF9pAjaS^HJ~|7pE6)MZ$OXb~xCwGGMT&al<|uoogpG*|7|(~>bDQdcVIr+6RqkSev}p2`c-cxdy0zAT)w0?d{oHR?uLqPVF;~SR>X4bUHNmK!_W@P(>Du*rK&85o8E1*hrfXIn%go#Ic)uo&8E0?%OkQ5N8TI8K4)SriT_G`b$YkKuwShYLor8K)(wk$KiJH{)b?5OOkXsd7<rdiUVljHV8a6Pj_?u%rnw4fUYn`&1QDO44OmSuqHM5?giV2sNg2)W!dq$8Q3FXP4>=*4(h}B$@L{DVWKyi!wCYeurkt*kF^E*g)a_|L+-|fYa6;k3%A_#D#zJ@UD)b*?#Hdz&!k3;6P{EcC%tmeg{NFK^Nj)?i-;~#Y|)Xx"]],"10_1181":[[2,433,0,117,"c-lQlfe`>92x6CN1I6|qj0>;+Q9uw78dovybkgWzn#=ZpA77a36@nro%uIUA4%_Z0=^Lz4k~&y}5jF"],[3,497,0,509,"c-n1Fi4nsv2-6VRz;-4G$YZqKe->YP>|WefoB@fT05}FV90x|(lylTpLMo-~qtG_mHa4bv!&z%Z^<?<2|Iu!xwRT<$_&gEK9`PKj{z3_`gXq0q;=7`%Ap2!RB&^}<PQxqwRxchp&AKFC=A1p%{Kzm|p9mD1EL3BD&J22x;b^*DB=?z}$he)dV9QZ$lzGBj{O>7cb~|^EAs>ck;`IjGdN<D"],[4,733,0,541,"c-oCmfephT4D&ApdO%6wjQxL1H7B7+>!fL>ki^7p02~*dxXOblkjk@UUhs_u5mYM6t@smHI7<NH%2I^&Zjj&l#;@V{puDa;fukL@)z%Z}{mjS=SgZo7inDLPx#)<yboKhq&1@()F;y2!A_8nM%sI1T&ak}o<hn~VejNQF4Q<>o&lqh6E+-jj#yH%Y9j>I`9tyCvhWD@@IbzPZ9arwJ@NwKZUt)pR!W*o8IWz"],[5,887,0,169,"c-mcz(Fs5?2m`ZA)CFwae=>Qo{pvd~kZ=eLjh99@--V`wf#gp{M0=AarYc?bEyCe(5_a+VB0<ZsVJ?mrv1@HnDS%X|%9ZN_ZzL2v"],[6,1001,0,73,"c-muN0D*rH5<&ra|Nbc}!-bXqDXRd1Do6xGs{;A|Aj-g+AOHYSk`_7"]],"10_3132":[[2,508,0,87,"c-l3JfepYw2m%>KaRRaX4`!ZETL?!&02Ws-5s@Ic-$JKcEIaWlH;Bsh$8D}OPqzk`X|)bQs}BA"],[3,578,0,133,"c-mEr!41GL2m?JtJ3$C^fk4=QFDvAcRy|o*IuO8y_;KA}Ye0L=Lsb!hNdL|V8oL^-BFE{TW=gGHS5%+><;){<&P?|Rz~_h&3%cDF#s"],[4,752,0,283,"c-m!*%Mrvd2t!pwI>5iXfu#S!JS*_#kmSu6fdmGEg(t_yS*28p<RBvDm5)Bgk|f4E&Z7sdZxzHJWrKf3ZFl~rGGpZe>8<xM6E)&fCo}=n;wi#6_U`8ue)NH#<eGck60Yzf)Onqb+7Brq9JK"],[5,799,0,471,"c-nPOff2+Y2xFIm3m{JM`;Wst0ejWHpEd*$Qc48)5}|iC!A$?*r{Z<h42x{{LahnndF<s8<oY_xes>=QRwAu=Kvi8yPeAXgh2G;$tTiCbLzFrMk-Cvta12zCp>qr~*SU_uJtbIAdZE#h;gAR0H=^2`bf!^@-D=Pu-{j9PcK^Kb1&FviGy"],[6,1001,0,431,"c-n1Gixq@02xFInTOf7+&3Ho6>UlPPpa~{u)=2v;f2~fLeQ)tC-Rs%Q@f18rM%c&QgPyq!Ezi4ki^oFRh(Zr~I|jc8eP9q4XRDH(Z((2vs@cD)UC<0Lc}vulSmVby%3mo{QGewslu3AlNt)<=Z>I&h60<)6t#VmZ"]],"7_0102030361":[[2,895,1,7791,"c-rk(TYBp#4AyGeWyD!W3|`F%WHC*5$T#SUxHxIg%;Sg#4Au?MFS!6n#r1Xk&?lMq)5iA+A0PPe!2^7(xQISc>&L($aw7fNwD$DrbU?Yl<#O5T-$vtBslMBUr><S3ukXB;4YsY<+vKjbslQj}eKi1cyTEqZNJ^UL2YbJn-K%+Wk>57?#XsER<|Ii5*JSs8N2VChicW*rn%r~-G?L8q>fc?3VH39PI*4t?<>b&IvNxQz?!t2oPBaT;qtgev=gr;mhO26Rai6DDhJDfbz!2Ei7c+0;O0sxb*NHb&+L^*0h-5W5J<LF3*lk`{c4q6C?KzmotoU}r-|Z&m0_>_N^aR>sr6y0FX)}{J#%|ZK*+m`H<PAP)_9(o1gPr$STU8o&nG=7A*r^_NMm!URN8=C1fg6((z=cvhf_RX9vVN4KAg^h$QFjS$uk98<^wQY}w!}Qm2QM+*4K3XE+a98vskj`04|uqElb3!GV==;y>5TQJv4q>AI0T9}wzu<j2fU1+Hlx!f&on<cQl0N4cOXyP`Lcp}9+~*!>IEIg(e^X$j8C@3URa#Ap(Wsk(07h!Xi*);bDTAFT306IKB7cULk8Ysj7t%B3*qH01%FTHw_8HzJL60dJKGc-#urLU`w>nH-WO#Y&KI!D@z;*A5(4z00CbIf2IL8&?vQ&H4bb5w#x6<lx~!q5Lny{>GplVB4M)pXmP##F*#B^T2Z#Wb?NZ|uEx`gyvNp7#O9)}YwYcy)5^z7HJj7^Fsplm*TJi^W<E_S4Us}Azb=C-{ICv4GW1Q)Il-EH!#Tln~(&m3)ksRLwL8W}`k0>}6wy^?5IK#_siLBMf=t%S)T1O~@9WxI}Tm1;3MJ1smP*&_}3|Fqe_%7a>=9_k2ug^qorMCNulIwX)_bQN50^_N3>=P~uC0=_)BK4BR7*J=m%uVNawx@QJkg12}4?lPF=}mH!E4eA{H+39pF=u?rG`lDIfk}0~skKU_>5zBQL3fJ1$HMy#c4hcasZ`&J`2i`j9`PIdg6}fzLC?lp$%BEsKxu~Y%a^t1q6dmUT45@=QC&@9pJs!Od3Vf2FUo`F0|D>nksr`6^Z2MjP`k$?gRq-bT&{w~Prtl60Ne%HDSwP6PpYlQL*L%-?a5;NPi?jLagQ9hj?tgq&>}Q{Ah9Bbj9@2m45T3@6nQ=$bnz)t*btxhJ4fCf8(RSNU<&3b`hEO2*d+&Fz9ok@XMZ{t7$&`b>lbdpgu1js=S)r4ninG|O&JL!eyL@}O~bHh%riPc5WYgLF6Q&M<dJirJvU*_AmW=x@yeDCxl`CFm0N5GM10!PLp39moH6VkCeYp$=SP+dMM$MAC0R!PQ?I??vNo<Lf&~c?t!pi2(s;iZwXm$5$*SiHZS$%{)mYb{uQ@s-b%)16Tc(^#89!UbdYKm#WiEExh6Q^)mZl2VM`$0@X{fnlJ=5o8xnPYNTF;%zg*L1yW2k98(tUWZsRn8;ag{2yF9F-L;w+t_XvSmqRS`~r>AB!kD!a)DsaBV?zB5|NV8*@@vV8^6m%yT0!ke1RKphKkmQwCYa-S0(!<T}qn9@5;*T<3{c{(Fkqha=<?V)1)PfGXnJ8Jj_t1CWTr!>P(J|1QJ*pJo6P||0U1X{6L4eP%ITcoBnHawD>k7L*_5yjS9O;mSZg?DyYDm7%*Sj$jSZ*_%>^$N$~bPEF-!Af{TK~9stbPBU6s4bo}qURVFH(JyUHEs9=9W~^!0{1o9zC`)4oPF14k3l{yXc<1Aq?hcmp2x+(d5zu?QT{7^*r#6`i0bd^tDnxW;1@K#LyZ5LzJ5thA|30~(;k=fULh;}`aO~L=0T^E=g+UN*WP(A+pct<JOVhzdQ(sEQ#XU>|Ma)?UE9Bu|Negamd26Zs{VeG*wb-?&i+E*e|&JKe*DC*@9%#AQQ;*B"],[3,938,1,205,"c-mErff2wU2m><>b_){spNVU*wP)W`LWlrO9j~jw=~u)OF|fJ1Gl)3ckKw>rSbJN%?myEhuPREaB-5~QFRTmAOxPj7u9`lMKXd2hPpxP21{duiVg"],[4,1001,1,55,"c-k$9$q@iB5Q3~m(tm-@UhyHQG|6@RxpJpLgkC^i7`Omgh7MK"]],"8_01118182":[[2,622,1,1153,"c-nnZfsw=@2&9^%jnhIRrkhLjOLiU>QIq-kHK4Evs3B^kFio3`Zo#u{+fE(3g4Sq{+jW2(!3#b?#z*H6R07Gjin`uA$f6XJ^+4gCb59az?m%ore=S7M5M%W7HetuQ?@&!~=I9wCY7s^H8{x$qM@sUMh`@bE(lOy)Ggza^yo?>X24ODtOupOg6|-P6t0m@^5{r$IXe6ZWgT?eO@>+wQg%gh>G4k?qL{3YJZ2fU^uLc7-%U<bpzDO2`Za68bbiQ{gY#x7M!&+uNF~XNjL?>qMkOm-fC(!5t4R-&4T|SQ&@muv3^JLJ`<DTru>OIf-CU2aO%WxY?xt@;OS7mVD@AZO4S)9*BP^%gvkvNsp%E}h1<()`5)Ays(QcD$06*pUdBv(@@ZRxg+I^e_!k%|zh*sAGT5&H`uhYOM"],[3,778,1,871,"c-nPP3zCH}2+L`-dy4{|W1q$QU%^=d)%TlCRVX2$79dW%VQn~<_tLqdDhuA2R5rA8S(kOH1Cwp|LW|l@xUU7&N?mgQqLsEh8+sQJ@FU<-h^T7RJE`dDU`SR0<!jSRXD}FRmW5(9c4ncWZwSLToVt`kJ`UAqMYLGK?UC`yET<qHxfAJmJWk>8=NZ3XREf+HH$-RQS>9sJt-b0^3FBR<@}>F(_4m;cPo8+nUYw??Zjn7!@w!gEXPIpqj}rM7>6U+fnK2_pfLvvd{RZ~2?<2wf{my`je){<vcm&3Hq}08{?qj$YOP|aUo@rBT)W-+h;ZBw_M&yj1Gx;5;1JIORB{_WfrDvOC(4^ACpNRZ8{s6RyhoJ"],[4,889,1,235,"c-mczfepYQ2n2r`kSPkt{v(ls+NA9v2A_*SlX#QJO!`F3#GMd`@g<3ilk@of1;JRwSX$3Q;B7Bs9J4kxitM(=-7oD@J8!HDS{Mv{N}6+aM?^Xt6XxcnJj+m1y8-zyAIJ"],[5,1001,1,73,"c-k$A!4Uv32*Q{~aR2?diZ%}*2M~N|e%o<E*9{b)ybRX%oRrk+2iq+U5d"]],"9_011191":[[2,612,1,1215,"c-nPSiIKw~4BTqsHewfI38$JE(lT>;0E;-c4*Fl102K<Sc*rMMy5%82!=gZpHeMGCcjtmTo(AKqek<e`&#HXNSf3Dc(=Knf-MAxE@XG7frmRC&Y-8s-cF`Em((Emk@{~>{!D6?lO87SUfqmbJXy2WSWRyT)2Dtm_3*v1lAXZHT=z--WlZnBmb4nt^?Up`}+Hnxv%L0mHatLod0uCDa(Hdws9e7Cttv+qjrZvu^9qTkqx&SLN=90Y*8&7rKNCGN{H%z{H>K2LDPIY=`=at3=WMhV5tVrwc`<sL`HNRb04-0ped=>)#$QzGwyw6|AxeF>gnj>HOTX6mlT$N(J)XdNixm?wX>JVOTWg0Fi8!e^CaZADHqqC0rYOX!|R4tosN77Y?hM81L{|{EFCz|gKkMNEr<uc!Z;}6P~9I5"],[3,739,1,1109,"c-n1K339|B4AW~u`io%GXS4y*|34v9%RtUm7O;(wkC_FC9XEve8NnXrX`0-eFx_sr&6vW7P9cPD&UnLOUpp!Gbs{Z4L-_RKlZf+{h8PiT`RP^^;T;z97vou|Eip&lYNCKDcXIezbkNlAwCP540je(XsnY_|Q^f8^h+KWsOTKrlmbdwqC~2}>(xB@7Mb8}X3FE^TIr~w)u;k4+iahf+u(IUcx5iIWN(stJyq?}oFBH-RZF;nXxjK3Vd>;Mf_I@vy3Ele8qZ4+iDUGVlN}c@e1JKbDr%FSOt?B2tVO`hkE9YFwO5_72!(w?IUMZ!WKtZiQg~g0>`n0S48#ddweWV~t9!}2YFk4ftd`sVejVg6r0l!7=o<&QeII4x~wv~FqygMv5?wdA$rnB*|&osb786^Htyc_f>a2l`z(BBW8TFRmN$j_5?bNvH9d9*("],[4,842,1,315,"c-mc!3l0Mz2nFA1KzoTIu=l@_DIeQ(cZep84+N5pe|8q#6!SQSaDT}>F@@yHF_#;UotPyjh`9M>c?|UQlYxAiuL{J1bx>7%%OPzaMIALDbhzH4W^UfMU)PpZX=oJ?@rCLIJ(3?JR=CTO)&2MXY(K;6Da-"],[5,935,1,125,"c-l>jiw%H43__Wvv{QJ|{Z}G_pD0aQ!XpJD{dTTYg-;YwDB8Wzq(>I%sAa&1u_Mi8@~7J_z=e_4er)TW6M~}@&H"],[6,1001,1,47,"c-muN0D*rH@*kZ32Nnd98fxl5@K2pVT|?vFKXm{$3l5e"]],"9_313233":[[2,563,1,57,"c-kF`!3_W~2m+a=pkwI%D;cRgjw1mW{Fu*0@*G1&+7l4s9tx!-kE-qk2Z{+K"],[3,763,1,83,"c-l>g$q@h`3<9Y}ay1eAuPLLM_;3dvEI?EE2`XwWf=_suQz&8{<9e&9%`e)`%zd*DOI-;h"],[4,788,1,2173,"c-oaziE+dr3{*9-T?N=l7m!q=X0Az1^dTPmGL!Z32`sHv_y7b1BWNR<EdxF_fNl510mpGa`2ib0`)JzvdFzrL@^53;f_*ZFn|<Gp{V-yqr^Mhcr<}8!viCV~@)@;dF~fNRH^y~d*Y)|8WqrXVc5*?e2LMV2NJHFMn9nxmr~IzLAA3`$-AhX8_C|8DJs(f0tuz*=pzG7pk$hyPE6&W?t-PR_1cR8Rw-suqlWLfK2FVg;^}#oCZbIiAqZHuO#?-iig+S|An2QV!neiUaNV>4kp!+>4K9t3vGqKhxt(2-ztM8ko=*$;7wpPF8`To&cN8*bnCggX89vBt>6<?J)k@MvUC!l=FV6@lj0MXDCqWFMm`IO60@iJ=S+6F<W_4ZO}9P9IqP%YI*X+j%YQ?exkQqRz-^MU0?-XhPzl(19xO8bS;Q5AW<6#Z<_bU~r_Rr8rEVMZ%p%dWU|?H;w;qVbUwh=c$LIH3P)t^Zz#_6=}vC%G*zJDzNRp~q5>3+5=gk7mah{~7O%akUdzZ_HRLr0Mp`gV<OapV7T(C7WcYFgiatBpI)P=j%sta;fzp@rsE3W%AfC@qs8Vje&5TS$M#nMc2LADEv=sG_on9xyBwns!X`n7IEbg5=}Scx!%w;8SrA<#+RXu|Hm)A)fYh"],[3,904,0,689,"c-nnV+Y!Ss2-6VRz}~<fBOavt|L2Mj#$4O099}{|0LO!f7cL~4p?82*Su{pt#h-3xr*&^8+j}Y{wwf~OTB?p5AK->j01POb%xM#t26lv5>q#@_i9ruOnfab)9FiArT#V_kuT4J`&+&q|v$Miz?C`&!`%LctSY|N4C|*|4pD6ak?AP9cci6KJd$p<qae)=JKmQNk!*|C+VfGzAxb!D6tb3VD^7_IX1u$5P"],[2,804,0,421,"c-mb~+ZDwi2+I(6gW?9Vh8?8)|K?l>T0M<M!dn2ui{GnwU6+{wwzDu6^;X+#j#9!Zhjz4ZkI!*&X`FMFD{HMasZYFr03-o-vQ#3KGa0Iv=dO%H7R#!-GmZ*_9$WNB*WQk`W7aCdco|#w4^DJC$3iG>Pr&Ki(J+z`M-m*An_7{<v-NrYJ}Oax"],[3,912,2,839,"c-oDRff0is3;=%%mmrS8K+Mv4du@P_py2r`knjltd@+t=EJ-Pe2m=4nkui^~C`50n=#ezEu)Vf7xziaZXYN1_XrzLVZPier<}C8E9+UCJf@)X;?_sOH6_4ZrE9BzGzq<KV%Hdvlr|(Xks;B(uU$(G#-q1Xjeaf;2m#;iH@35POsAvRh*({&E`gVoDC-4KMqMm2"],[5,809,1,2541,"c-oy*33kLF2<0?QdWym6F>r3vbNkAsf-#-GVvIX{J}7`l3x8>Q&*eB^FQ5Fiwp%$s&m8TH%jYTeycpQZ$Dww)9%oj4x`Ffa9AH<Czgxh<zXuD-Km<_RQcB)gv`T^J^9u?e;63Hp5@EksTIg)cYHxR?DMtR;7~?tAvwdgren)I`?Quoc{)9RJbGvsj+pv$}d>Y}XUa*OO76**}Ma$NmCyNHaTJ3T)bOw7|49}f^&3$>t1Kv#FO3*^rwD5*ygqxgYN><hGJmO|PaE!*<$ZEt#%9{*3WM4m5x|4Pp>^=y)jko|2qioV^wbfdQYZc_Ypq>7=Qio^N$|7N2wT6|v&-B)zFs#F{H&^GN`bn57VQ90}EbJNe{9tDZmTWPd5WrYVb$IT8rNg|KHc@4jbdItxlOSx;fDbDNb!c|w!)x2S?tZ;qRf>yPHy)#o**9%r1x$&yuP#Bkia>`%Y>)k9Yg!q&uTjo1HRt?jod82KG4@@TIF6_hk>4+Z_&(S)ha}*g9LRhOdX21uMRrCIj0s3-8FeOqRduBrGjZl?%+=n_?opnAw0qo@e1*o$CFi#hxe>h|p2=$-E5CYa<nQ!R_lqDs2{G-uWm#q(HD1DwBclxtyEQ#Qb{P;b*Nw;HmDuvI9lN&ft;JpQgq#o01vyCbnIVWTPlyJrw43wqg7N)N`2n6@^lA"],[6,865,1,391,"c-n1G!4be92xA-U6v7_ee+;fcP}FPu#3TeIDwx@1v}k~@d!RL<2hQbjbhMgbZU~$4nJvy-r5lHV9S}?+YvNe0PPIdng&~S4sl#XRH8&KpYO1QxNBr;f@UrhGk&`scP$(B4kI9OSZHYJW0m(>4*8"],[7,1001,1,45,"c-ke2#}NPk41(Ck>^~rv#!Cc{LwAVpiMf}WlBF6jJ`Qg"]]}}
    return capsproof0(data,True)

def finite_height():
    from fractions import Fraction as R
    from math import isqrt
    from functools import lru_cache
    m=R(347,1000)
    N=10**9
    stats=[0,0,0,0,0]
    def require(t):
        if not t:raise ArithmeticError('uncovered angle or moment cell')
    height=12
    def down(x):
        require(x>=0)
        return R(isqrt(x.numerator*N*N//x.denominator),N)
    def F(t):return t**3*(3*t-4)
    @lru_cache(None)
    def chords(B,lam,d,mlo,mhi):
        require(0<lam and 0<d<1/mhi and R(1,3)<=mlo<=mhi<=m)
        k=1+lam*lam
        u=down(k/B**2-d*d)
        x=max(-d/lam,(-u-lam*d)/k)
        y=(u-lam*d)/k
        for v in (x,y):
            require(d+lam*v>=0 and B*B*(v*v+(d+lam*v)**2)<=1)
        require(x<0<y)
        # Clip only where the transformed chord adds area.
        l=N;r=4*N//3
        while r>l+1:
            mid=(l+r)//2
            if F(R(mid,N))+1<(d*mhi)**2:l=mid
            else:r=mid
        w=R(r,N)
        require(1<w<R(4,3) and F(w)+1>=(d*mhi)**2)
        return x/(1-d*mlo),y/(1-d*mlo),w
    @lru_cache(None)
    def plane(B,lam,d,ml,mh):
        L,V,w=chords(B,lam,d,ml,mh)
        a0=1/(1+mh);f0=-lam*mh*a0
        T=1/(a0+f0*L)
        require(w<=T<R(4,3))
        # Left tangent chosen explicitly from the first end, independent of the second plane.
        Y=2-T/2-R(1,N)
        require(Y>R(4,3))
        z0=(1/Y-a0)/f0
        return L,V,w,a0,f0,z0
    def test(box,a,f):
        L,V,w,a0,f0,z0=box
        if not (0<a<a0<R(3,4) and f>0):return False
        p=(a0-a)/(f-f0)
        Q=1/(a+f*p)
        if not (p>0 and Q>R(4,3) and a+f*V>R(3,4)):return False
        z=min(z0,p);Y=1/(a0+f0*z)
        require(L<z<=p<V and 2*Y+1/(a0+f0*L)<4 and Y>R(4,3))
        def primitive(x,t,A,C):
            return ((t-x)**2*A*A*C*(2*A+C-4)/2,(C*C*(2-C)-A*A*(2-A)))
        # G and G' at p, with G(z)=G'(z)=0. Continue to the right end.
        U,J=primitive(z,p,Y,Q)
        clip=min(V,(1/w-a)/f)
        T=1/(a+f*clip)
        I,K=primitive(p,clip,Q,T)
        return U+(V-p)*J/f0+I+(V-clip)*K/f+F(w)*(V-clip)**2/2<0
    def large(low,b,m):
        # The root cannot be the last pre-crossing vertex if v<low.
        t=R(round((R(994,1000)-R(5,8)*b)*100000),100000)
        lam=R(round(8800*b),100000)
        d=R(round(95000*m/(b*b)),100000)
        u=2*t/(1+t*t);v=(1-t*t)/(1+t*t)
        require(0<u and 0<v and u*u+v*v==1)
        box=plane(b,lam,d,m,m)
        def walk(l,r,k):
            # j >= 2 when no first edge can reach the lower bound on the radius.
            j=2 if low*low*(1+l*l)>1 else int(v<low)
            beta=low*(1+(1-u)/(height+1-j))
            if (v+u*r)**2<beta**2*(1+r*r):
                stats[1]+=1;return True
            if l>lam:
                a=min(box[3]-R(1,10**6),beta/(beta+m*(v+u*r)))
                f=beta*m*(l-lam)/(beta+m*(v+u*l))
                if test(box,a,f):stats[2]+=1;return True
            if k>=21:return False
            mid=(l+r)/2
            return walk(l,mid,k+1) and walk(mid,r,k+1)
        return walk(R(0),u/v,0)
    b=R(1)
    while b>R(1,3):
        delta=R(5,10000)+R(2,5)*(b-R(67,100))**2
        while True:
            low=max(R(1,3),R(round(10**6*(b-delta)),10**6))
            require(R(1,3)<=low<b)
            before=stats.copy()
            # M is no larger than B. At small B use the band end as the inverse depth of the apex.
            if large(low,max(R(2,5),b),min(m,b)):break
            stats[:]=before
            stats[3]+=1
            delta/=2
            if delta<R(2,10**6):raise ArithmeticError(('barrier',float(b)))
        stats[0]+=1;b=low
    return tuple(stats[:4])

def interval_proof():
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
  covered=cap_paths_proof(short=True)
  print("Height at most 12 implies M > 347/1000",finite_height(),flush=True)
  verify_paths12(covered)
  print("All 4766 rooted trees on twelve labels excluded.",flush=True)



if __name__ == "__main__":
  import sys
  if len(sys.argv)>2 or (len(sys.argv)==2 and sys.argv[1]!="--supplement"):
    raise SystemExit("Use python -I run.py or python -I run.py --supplement")
  supplement=len(sys.argv)==2
  if supplement:
    _,_,covered=cap_paths_proof()
    verify_paths12(covered)
  else:
    interval_proof()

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

AFFINE_LENGTH = 501274
PROOFS = b"""
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T=cXBfmt6oYp1?*CBybQC=owwA$i5>#X5<eN7qmY*u(;b6$q{ikb@I?;H9oEG5;QKMSotVl
6mtP!1fxkUiC;1P_4!Q{y0(qURs`8UxK230S5p9oU|bES)hj2|wSP!MXlwNa=D0Isr0|Gcxr=`g47CSHi+Fgjjj7xX=kxd4OZlk;
4`o|iMk<0hmK;H{LYFqi$&42lfZBpn<v^55a^|QU$>HtrL!`Qh`8eUffASeU`?nZ5$fn@}Iuv$=I0s#~W(90Jo|MJRI=zr>O6FGt
>vO>PF9npjY7;cihy`|jNH6?lq1Q=)ev6Hf&%{O6P{NSEa4(i<%;vn{q-VpBJ=I%4-#RtcgqSvHrV!-Yt>fAq7b-fE-jOAz-28ts
e#)V5WC^OX;sNYFg2qJ23iU~6;sHiSkjv3E?jNphj@TwljzmbEU+H8r&$P5D?^iu<42rLVvG1B`CI4)HY;U-NnqIn?@VrbzbGG<U
2cZxfv>GV1?tVPkshRL2$5*iD88+o{weLBmxNGJf6Ui@(`VW#LQ~8&*!(7#rmRCSCBZuBj_n*`=Kr*`a1lba$y1P1)c?jqW8o@f}
J2@$I3H~GBs4-lAuan%Gu8Y>jQ;t3ZHX4Cyv#NFK5o-tQlz|B05WN9h6T%drzQ8J@$;=avH6-_6^g*?h{ch2@MMP%|qSqdf%)h1A
a}i5{=|kkt>&>K$WD2jI{%@19#m4zz+0`H3ZWj_XR-@C^GhX~P0A&8IUpnqKTjftX5t%Z@-7^S{k;c-a81%(;O*egNp&Qr3Dl@u|
UAoRAmYSO(NV3?Ohb^i_eWA`UP|E2}AuzAK;Z~1c)mtV~wp&2dLLuYK|4OYt-ymeX7n4D3+T41;8HbVWTqMvuvItg5%ib7QZz6&|
WUVbZKM~$VQuVVs@qg;YGXySFzQD*G7sKeExdPk&T&6_2EpA=~`o59h3a1~1h;ZHm*DD`Ya5~Au-N!s7RZ7x|f{;gQ^u4kD=}>#!
&(Y`JEw!LG22kZ~G#xH>xU|8OqQ%i^A+RSfiH^`FMb*RpiH#}br~UkbW%p$Fr%O|>c9sETHAp?_msWOR*B3k_iWAejTr|FZy81_4
3UVm0N9C&z{_oWj_RIyl*+%mIb&=vGD9|Air2abx%~R)<)y^cY!0e;Bi?*P7uVrhTkuol>$xTe3KwPT0GJ&biiy7Y|orkM`zrF*v
alV#)Nogl7gw`zp#_rVw_Mtu<(>SOnS?2vT{J|n$w+BC0piuD`;HD`bD5$^*srTW^OAVEO;`ClscP&EqybG6qY6WSMS3S1OT#1r7
vm*8|wdDnY5@*_|e(LYpz5EhIt<=y$;aot1vLu>q+SS3i5M6VYx;f|GEQXv>5uiUB+D-i)2%aKzE(MRh6O^@*0V?lT*pLEP@7AB*
@E76VyQ6`L>E%H6Ha2Hev(6CUmr<m6vrR?W^{F(`4AyX;uY>SLp>|zvymy;?%uqTb{-+9H+{dp0s&T0OmeLGSm`|Zc$r6WIBDJ)S
Z}zN`DCqqLBt+lG-3pitXD?T5$O<*KW>$RR@kB07;65^_ci*^eI&NoG+=T72Cm8}tN0YMPe#AL2*u9$vp;9<|$`UadrT%UcAv~c8
0bQg(o4>Cs4)7@}EMwfE(&0D`ztOq~V1Aw$f)uQ8|1p+Y!`JK^h8Q4jUoxWm0^=|qGg2(7M2mBWnVqeKSvB3nlj(#GD=(m%bHDdd
g<>XIm7wZ<?BXMvZ@YQOZYm$SmSJ`jEY|o%A_kS1FrWfOd?A}S5^RlVK*e7LQ>(Dw6t(uerSLL=v(@M00a2I%QyTGF|7|Tm-_FH9
l}5?ifX26FCG|s836o@kRuA5?t?1%6FuBahYMisuuz6iR&+3SRT=h%LRfz8^l6X_Y72KUNSZa-FBPa~woPnKoc3x6q7nk5jZWCZ9
d&$E67p;$``Y=qH7+C4-Tb<$WcARWPSE)8%cnfv)AiI%WFRA)Mn4kvjr>-BhOuYfSMoM}owsGURbZbC}caC_k)`W=tLehg2@G{lR
z)%^lEq79D{wbPX-0<LK`cP{?lohDtC#d+%P!>^pXC!KVq6K^uA;d4tb4?s4b|9CW6LXcORZ4D^5hcBNGoEGq*SYG{$c3^S-v>IB
!)mbiO#soMieN3-RMy)14+V~!fa>75yqb3xHQo(AUmlgEg>mYmaokrr{nTtObXRpHjr5hh3(YA4j(t7d9508!jK%xDqU)XN-0a8E
5cD2*Gq<YlhEhlqD{dsYAuih+iq25=z9WnJ`!lBA`LMYwA7`c-RF16cg+TWY`y{P#;8OK)1MOEmuXS2}9bY>VjaGTse#ggP9!Kik
Wto3v94mJ<7KSM-$YS>^c=ZWPf&{YgSF5_o6>x$1Gld&}y&3BaUul%)%PgDWop7W*n=!1M49Vd9&0}bwbDA`{r(D03?-zPZdaTJ}
3g=oxO|Bn7!{V58@`AqUhTD(n5MOg~{o!|^MBh$6?so&`E2|{`%vZhlb`DJ6o#Tsb@&)ClcNLLh-<puKgBy>Pf6&}hRAy)sZ|3&x
-uudsA0BZeRnRk-^5tBqcY3~NLSKb=u`GMqB)4#>Duf0F6F<Xq+r3f>yHjp%)>!q@xU^+3dW>USJXT5?4V7>SSe|(*s>5?J?C*!S
YHLFpThfh_l3;pj&vRWWc4k^{^!L*rkuhx0N2ON#$VX`B!{frkkOP7qO8x22@hnFIGdopN7$HyQK=YB!Ipa@lD~nWVkMO*0as>Kj
tvFvtg9yZtSr`4twEdTg)*7V;`i%#TZXlf$ai#j}8cSLsPS+$pe#cWI&PfL11zKcnB~uC#bx%I{niwLPjsagyBx+W&=0CJtnHEMa
mAFbP`e6^jxl^}Nf9P5bw&YBw>UHV;;*}p*pT<m|qS~G2?Zv$FvBBoT#?56^tpl6oUSX^k@Sjv0lWYZ{5q!{HVJHds@T*sBL6KCS
4+Y}G3~uJ<)`eF{aDWT}0@QTI;T}~xwZ-v;<@t~49j*?li77JM;cjqr1Wxp3`E*Ig(wdU}$^a4&eH%<`Th^5FPJrw{v?iyS-6w9l
l2%m_I3z_98@uv3rPyc8Uxx!=KQU{F=`}BY2rI{AHLIUyuge)k??P$@gq+X{#^*y%R=Qt4!GdfknOL-`D%a}*i@r#=e%1wKHtB3S
Ga@)Hgpgz|Ulr&SZZtkrb_mjg+g8G4dZnPoM$;oj?2_Nv|0>?#90d<4%$7QMW)<&(;GGo62aKgI=+y?Lx9y7GyKF~mJS;14lrd3#
iV*_x6v}VL+|QQUMw-%vzgfyxEhL0PUU`}+tO|KOP9M;AlBbYVZ$ewL0~)6kNQ@H63tl>DPm4u9xTu%x;GQ#knSC84PVM5Dut}?u
;gWW>%wszu%5X@6B{uOvm9f|x-wml(#s=`YPXyKO%9i(*OAC<Gpm*5RD5u3)XK2`zl<3HT=D{-fZC0ep|NG}FVj^ewE^{{h&-qEh
=2{e<vs80t;T@Gx)h{jTxFZphoL-Gs#$g_OZWWQ$&L+n(?(;}!kbWJ$3so8+39cHqIkJ7qtl*=q`w9^@Dnow<Q#P_?`Gw`85~fK=
+Dc}ocjT?3KBffq#u(1M1eGdI@9)sbW1H_X98+ZVK*{FIM-&jmMe0NWu&o%Y_}S$TYfI@MlsP>U%z|t*2y+6c!rZ9s5A?qWs)g2@
Ov<j?e%b+xF@4}aF9?6k4bLhpZ<UfAC=5MWSZBr7Pea|Q6OuBIl)@ML>?<p#EWWl^*50ZlH!$wXE(f0t4MFv9<A)5sHW7%X45S0m
3u|FVVS-T&s%wHb+7F0z3?{JZVQ5Gl<wiMsr71jF8`_hb|GiB+^2MPP4G%nzLRu*Xv#DWC$t^>z)!9FkKTF$M;qSx>zGv2LzCWn{
orSfNE4hf|J`i>-KN(zZmIXD#;@16l0rfA@Z|@>q|J5a6(cn6Y#eaz{Z;#G`>;l8K*%gp1e(0ryz4ric+)LrNjXYT}f3CSY3}mbz
E7xU@5L}Ht)zK8p-l<^?sra2nt$ZM8di#|^)DscVhEO#DQaus8$r~JuM$<;~`NbO*hgi|Hgs~WZ$MLWyF^bFitasyy9xh8n9pXV6
p-BlDV`@?sf*jf3<!OysUgn~vAL3}u=!T>Rbd+|@8d&1XoTs?Q7-jTOwu)6D^a@yUa4%X{5j-g8k*;x-I@0R?bn%J+`KDXuc&x|c
<`!&XnM~z{p2db8|IjEOQpUI=h(q6M1^;1?pqaAab4!Ty$x$e*N1SD~aWJGWyIaD3G6JUzEVzX_X4sc0M);Xp8?5>Y;H^iH_KU5z
8-&%YaZOMgjUFXa$MMqs2gUwk@wOAgktGinp7n~OL-O-XAuWo*Jek!C&ZuC&+1MsGbA|KSLyDV=RyKa1YU=7cTDfh}QJt8Jfa?~`
L*$j2KTiq}buV2JnWf-W-dlM<4**@G%2Uzkv-FPGCO@b5;&;V79KXmJqGnt(KhQ|G+})6SL!C`_#E08z%>wn7TNR91B)`XW9kOJ)
8U)V?t{=1}$sl7DUPh_^6kNw$fMV+%XltF8NVq7*K^6)VlsMx{$sMUVF@=x^RPc~LTY0>;POA%|LB23jGogPkc$!gAr^Yi9PBIy!
bv(>AJBvn()GSH)Iy@xp0tgL#!lV=q3Pp}>h?Ccd>$6T&Rl{p)jN*OkE(BBPad{~&^0(Z*EL@>Ou96@A@CWM$s%`ZtV?zey1EzBC
2fJ|b-LwxUlXR&1&mCZZp@FQp1>cWiC4Mu!JTn=UH<QN4xIF%ccG53mmLw#7@2ktu=Z#gJZe7ABzpu_Lu-q;1o$efR5$EbTi(tJ^
I|JTfFR|ZVfEr>!CEPMaN%`++zEr)+4}E!csanr7>lPcth=s^aifV=a-6d4D`VW)sBKS6sMj9ts;eeq8OO8%(KC(JawX||l<eTyC
#%?c@da*hC@O=;W9Q(&|ZSsFMN{dGp!uoc>#e}>Fe+|nG`C=o5J=#vJ_^!;4Yq#aZEKktVr1+EpG@6)~s%Uk*A#^^n{!6*RL6t6Y
S`9EJ;J6e(Dax%ehohsRuQF_}0u8a?MPi=bFuegy#{nA=^eav{tHjA8fPufODZ0rVY*x`os=23}b1j8r_bLx)UOGUcU>3x@-#P}U
!W3}pX`%P}uEOHxzRVm;0ls$qn1umkg@5>tq9L#Kl{LoYbHs1cUG>?s%nO7N$@QfLzLzMK8rZwwx%4f)Bbp6ngfTlKJt|+0)m0o)
M<Q1W9p~5+uXfg7xW?o)dvwNyDM=&f=tZB3FmdH{fDY^!B5GW|3}xJp4lC>cPX-uYlj5JMV47DyfqNK&w(o!k{bIny&m1;kJNB(D
(zHlgr}QG6**1s;^UTsevW;lbaP@wu`w_A75A0;BO-C&oowe4fJ$s=E&R+R`y$zFKEV$G{{@-4QbYMF|24Pe>4z*`yH=C}tZOcDx
W!lH8<o6EnI?suPy24{HJJ*zdV?xi6Y>jA_!?x>kOnYB~By7J=v#O@oX-OrGwX`rvY9r0j)&spOP9jUv5mnT%%gR!P5?%0<#T79<
OPHtj0*OcpaRHYmp|9^cC8XnZy6Y?`69aVjIV9S~gO!cB3)GuLF`5C)in(}}SGfS0W53a~-nuJ9T(JzKqBtocIDNX${E-KZRUAg~
rq+YoiaWzOaL6h-T@{HXOzos8Tdeoofsqu6Oj9SGX5I6IpkQ8%UtE3gK|?g^>Bp)ST%IRaCLj10VLUCKZo83{fb#NwI8g~PM+n6m
XCMdCixKDahY$P}64mv(@6i{|+Me||Ofd=6x8suVGC7F#+{z!J7l4s9fBPB(b*QKtH;#YtVF88!LB)>O0ld|FG<EuR1$6&$=u*Az
?Zw%$qKR|xqj!aC#+g99T1YAqc%am0cH!~c2#(SA0VYADSz6A&B_t{CKfsMP@OPyXk%qg^mj6a)PFvG!-@lHW9HRr7=vVN+?jx5)
rlpi+4YD?{!4XTwY${1PGK5&$-l9_N4fz4;sc|!>@MTq;1CC)Xz+NY|^DxHN@KAa{t4Qb`TP+1NaEnVVlRyl>6IMiblkn!XtMd#f
gbLybF=&#7MbJz~(yhsFt*WTbj#>Kb8q3thG{Zn4bgF&`6JLt*Ww6BzmN#R=C9FkC*Ow)aIo`i}*Q-kO2bT7*fAz)?kkmmmbuO?`
rP?EhvQ6}D`qQRH=Kc;mG38!&*pCno$rmP$^bF0o0jAay;Yvx^!S8ZaQiNZ~3EUhI$yr|GA06_7EOrMz6<n#7BT+H^sc1Y$S)KqM
NEe_nXwkc_UQ7sLhZWcf$2k9KO_JC-uHyt|R;l_ztskLoW-T9#Xw_aKR!8`6^-e_awASu06YH)fF|_L8sJWqsT*i|(Y~(PTM!5~O
AWhaiMOU_vMPEZ>W_$(RuC@JLTJGRye%0pICHG4otNx*5Z`wQ@U4MRF%$dWN_+-i`1cq&GW>&o3v8{M}I8s(TQLoHpYb2+z^Eq+-
>Wx2}`|S%stEC;6`!3imhM+yg0EEOAPtsT%-zR27eP|Cs%pR4>JkV6_Ouro59L|+cM^xS7AX#=mSn~8p)E&A!WU?Q&m!vw;?41ek
m&+WMz)Ug_?T6iFf-Kb3m~F2T<rEI0jK_H|>dPj)-t%D{Ho4M^-G(r#ro6tvS{jq#`YV#9DwLbD&WE9$TkDs_jxA=&#@qQ*1<ZRP
(p}L#Qu9U07YN(GZMZoA@|JpqSI<R7V1e4iwRE499TF0fFZyIVPk|r#5>(X6Owz$nqJha9{r7(3X3>4pRzXWQJYK{Ar=v-XNzePh
<52#>Td73^wPu-8e&l9nEOPMnIsxEDXQ0sPG(}Hd?yUQ1cDm3-<~Z&buZqPt^LO+(mAfeBUsOQ^U>QeWP!euOdQw)k6Y0f~2VXD`
wj)rVqeWzxQW}dHUB;PwGyUq6R`*E&w3~1N#~)eG^IX-$@o5~hGn3*kL1>_Q-HGzr(6h9bx9cA*@LLm96yc>lOpF_sIV|s`#-}DW
%&~8@y*?@RXRX>DdA)J;ktL|EM?^J};rs>6fKqB>?$xjMQ0u@IXxLf?$cftqRm&${s3>Lm2u<ntV<kzpTY_h_W(#es_eYX9%`+gZ
p1_xhSvkc1C7cES;9ZN>XZqgv{E<j04`gQQ$rO|S6Y`fgDsrfL=M3)%6H>@xL+`3!nx;}BOFuEkqpYYONZL-969rNX>JzzwG6RjQ
Y#-2T5S25z;%dV3O34r|E~S(dpJ$}<ZCv5oFg}Qih2$HUm|WDy;OhNmjW2I{DdU9wf~;^CKO@X{37&dTA|*?D8t@rv$fLL+igcN=
`#(A3k-m2e+~$%i<j;dfcTaqi?Jue0RDXj{Xflz!=*>mAU%{B^KtH8>Qo^zxngJ5_QqS;2lk)mAqkM^n6}X`MlXyDg)ws!dgs8=!
D4Sp$-COIf?b;7`Ax)AD8pd2pMBM;0?3og&vzLzM@F@_sGOXd9W#(-<8xJ;X^?UOdAQ<x@ktd-K+&q@#^h*d(%C!d13^of1U2|je
2)R36h*oKklGrkGVp%+RTgtP5EqHY<HJdXdiN`+`PbRHs&Hj%yrzvYb*>C{0ZA2h)Zk!|54)-L&L9vRo%`>1w2jPU9k|Q?0jNd8_
1L(JkR_@10+pIf9(8PQ{9{?M?7=Z7ATK_C2JUCU*P&_Gz+UQqb3{z?md29wCu+O8jWbc(yFmY9KsJCKPe=8dANoTSVrBn2oza&IF
h)&AVN6+ll<}@$pHhI#MUi&Jqm_duTM5b;Eu!@WTikoTZ*+eA)GRx^=ilnIa+w~h=&`IwWlwAPU@C{YzUeDhz3p}eqv!$fPG)A?I
pTcSetWhN}SZF#NMIF_=;4Diva^2y6G=54Eo<Dd*3qa_oXTi$Y;xzR?vokGZ7c1ZCiA+?nG22c-&T~a`J!!wqeIVry1t;TL$?7AU
3gaDS0ao0RXwRfC=t@iT1Prn9Rk=ID=k~~-By69ir}mn6V#H5>TSzc%$DQXp4QI~e8zgW?Z-nFxx`CDAzey<0W!OP_#HWS%4~<%5
l-MF)Ta;T^u!Gjnlh5t?VZodTc`Dh)X>W>PWJIw*8Li`D+<rjeu4&bf02>N$5LcUOM|%72Kw@lP<b5BseZYKCbZJy&l@yNdYN}`e
eQBAX!#bAI0C#fYEMm|uPGczTo%A!~2XWG#Fx26h3}6KB%mdp*CK8j>>%D%|?ZAY}yJr(u_Yr?jTvHYId)AAXQC{Q`T%CoME1S$}
3{7#yvb<<d!Y2C6aYX_)R%S{3DK2c*y6-eD|L1z5c0PihWU9-Zi2(N?Rxi_br)o)l#;tWn`V}G=6pSRK-k;3*5}+Rt7n42&din5*
jm)5mZun*-vj=)&F<ooY0wd}<C$*^-2yfwUv-AA}m3a3^xiB%dfqcc1GVp`I1@5q+Xatv4xpI`91zIJ3OFo1cG-P=J(rb!q*;BJe
e%n9!WoHiEa5`3L)Sbw|<FdBy-&snL9jYAi30Jm}rg{SDcIAzD(Z&dK#9EF6@;5O`V>CM&zg>;L`6oZYZ*t?h^JAmq37TVT=Po-p
6f~&cc7CYZ(8mWyOZ|^Lhc%KtstJ6rAat=Ij_uNECrAYwkvB)P*HCxY%o!_tpqvM;x^>ED`<AIhi>-Jcp%q-}fZQ3G5H#Uon<I)j
pkf{M7l#-c)ZsYmU)G6`hvS4%Zl=n%+zfs$6g|Ia@6*k#fGSp(W`?AQ01CXBuACtXSSl*2JX&b*(~$3AET>YMWR{2M$)#nTl^8l+
0SbSqR|mnB)<RweO<t1Hz_xDil1-d+;O%05>iN{-+eL<A`BJ#YX$MJc%zMDqM7cr+ezskoIKLEer<L|o?JLqvbRJ+$=yH-2E0Xb`
62?32a%j)~<lnES&#Qo?!&+n<VetNp$1Sbr%K<lajxJ0c!1&i*(mf~{MCdd3?^Kvl3P$HONIXepQs$d<tKzFeRI*IW2%T!{??)Oo
;eevM+`6#s%{KF5-|l!b)xJQEu$C^PNO7;3-`GPoS0~uPA(6I(%!t4-T-tB|*6z)9b;H>f+0!S0b_vx|ldU9Md<{r3>6gqVFkhyc
i6Mi08H=@2peHY=NZ88J0jgGJQp+BXNh_8&O`l2BLLcLI2ZeVj^p@eZvWAa)*ml?`7k!%9`0r_~oCu%F$-{dWcPH-dd>=ur`^X{0
pSxU1CCR1*vs|aw)B{2k+0=C^47@#>EMLnEAs*rB3|X#NV7r{s*{bWjnUtY7DEJRyaP**0Aapp~+HD!2()N#`M~^qysj=(Q*;PgA
d16D*MC+w5y#32{X$c__D;+1VE)HCfj@RlT!KH2f5esNI7O1TVN^rCJw))&<vx@E{?8Zjbp@zBC0=lBwd}&2is}~PZKS1O_H|)V%
hzn-MUznvdHpQ5fQ<P`cIP`&jXgCX|2jex+mD1m~h-=DASYQBtGdN|dvTN8AJG(NQyC@{Fjx%ZMF(1(KroGI=LX%8o#dU5mkm&iG
F`N=V$b3sz`J|w3Rlhx!Ch5${!oR^le0UW@Dp8LTXS;JmdeN>NvNlaCe>5n2O_C)FllDGHRWTHbiG}{bAC#;BU{l&rK+t$uiaH#i
deIGR>on$re+k|zbL>0GTT{0V0Zu0i5VPg<7cL2L-&7rCyjSc=LgHm+2F%}XI5QUzdA}!_EBA`|^u%mw?ZWa625DAr;ZXkJhdF7f
t4L5DCSikRirPLo)QCFq72$fCN$J~dG_R$j%1ecSAN79+`NYe49-;9d4GKt|3vN59sN|w@%blbBdZ42hKT=|s!Z+rVaXixs#2~Xp
FW!03EpPl^>)f_7IS2>jOCHJH$JuF{HJlR%i;SI5sDk8@rZiw^Fur`e>k$$7b|W*ey-kN7xE}Okvf6G_x_<k<R!nU=_r)}b1CV`j
9TUK;{>777Tgxl*LhpA^V|pZv`16YBXwopo7_(6?4L{o;@CnhFc2dlI9Jkk9JvC6$U~gSf@&LEk6>4;Y|7d>UGy7}gOV`#5UuDu`
pqTU?Vir1vnBjDEO^M!Ai4#;c<m>W_DMb|YoJiw?hhRt&+7H{83gNZDtU%O!e!mB$DsO-fxSPM$%9vcKplENz*-Sysd}D9^d22yr
>zf}V6Z!FqWb_4U!mMy>Sn7kxCa3lq-8MvE!Cz`lLqN{(PIms^?_pJQcka1SN9JJrz1Ok%!e7nkes2rmxD}Wt{PW`YwCAlRya9sr
wlS;-6%etsn$RcSZ8AAoAZ~ef@Ed<At`Z|YV*-i5Gh{A{$ilC0wfo`H%;N}lB_^j`!5U+FLXOz&1aX~G&8~0gUY=<07E3ptXR>;A
1kF3Th?R3f{tcuMJYJ-l0sj;!R@`=6-Dn@}9%Jpu+GY$(UM3u`sfn>Zr~h8WqD(&{UKJslY3`;x;2d!lE@Kn5I7k%oq>dYpG|&5@
>YurhH55m!SDbCAJm$&dVnbYsZB}D?hJ@v>Voeirnp%wqGaT$_ZuI}Bd`~BPcb6eMq2ay<#~@*^2eiC1`uOV|`axxam<HiH^Ovrv
V*IW0c0R<SeVC!Z-WSzj;<$1*gl}C^O#s!~-}ypEe__6*$h-mtIHUhKGm-9N3WCqV3&7@<+Oj&~bh1%3-+}mRZIR!_`>&XScT|jq
A^?&q(R|mkzdsp=9ICTtZRs8<?^*D)%jRwi2|`O%!JyF7Wl<{lP2D#qZ^MDT`O^QGrX;dteopBtz6Zn+^2E+W^+2&=L}SB!BkfBr
+vuaG7!)`&j_wLQ=&h9q>{5r-*5|!<8vt8m2J{1vMh9Q0m!MOj$CvjzVLlAfu(#<)cl{%sFEAkaN!onJYofkqND=K^`b_(1WzpA-
{v%=yIp;P}o12h1mbVX*eNV3HV7tQFWXgVn{lgF=0^9*|bN7nN(`am$2nuTH@0|#uBiewlDR7O5nA=bA*_|!oo+1bU!s#sEbuoeB
!^9QwE+CE+V9XKLaN12LcMtq+cUyw5Dd*alZwDqhX*26_CkDWD!y_0Wmt9+9?zo6Z6A5YY?jeo{s<b0Izoa9W6e`q)&BigE8zPfk
Xh-G;#5&BjuM8@D>YvvgNdPjrn-F0B&dPu_r5f4NHK=7FH(DMblT%L<46pZEx8_)iU^d331ljJMgWs^YFLu-3dY#25RLoJin3)-a
D==p`iRP5rsX(qe8`(8ay3IPNOQ7u@MLd8M{ANhBWS*GQ<^>u^%=Vw3L?C&woRAoH{2pX3p<$ft8;^vo8Tub{-UPDaC-az*6N1EW
lA1t6*ID-yT@q7pf*{Q%7BRb?QiO%5hfsCbEx#^;n=|sF0$>naHyUkk9DFNJq;a)7kc1{VFUBIXk@E^|z@Wcho@w8tQ~Fw~fQCna
H_4a?elS?_>rW?(p%Gv%Pl}ADNeO`bW!xY3ud5wyI7|2g^e5=yg1m>)-(tBwp#}>RRieObAOk{i`%*E;uT&fUI>FvTgyy*q>if?s
+^`S78Cig?xxeG860-C8?rHYV?wqH-Wa7Ua0iFVvxoDxtKjhHKQi=i8g)yH;qb-rWHPuw{@v;C<;o!QVSll?0nOf!WN#$Bw&!QTL
quB1jKI0!}jQ%TyCd@erzHF~Y!Z=Lx6a-oKv0_Lt_RzNf=5LO-JefV^uAXo@<<(ZATzVkFY+#q_b#+}!4-H=q8H80P{h7aj{Dj%k
to?7tbvB`Ur&mDyneUCLRWrVL{CheIB{`A#;MEeM+evhoPmsJ_UgL!{0l7Sw>E;UC+IP6oEwHG48gwobGn3h!#sGPAlV^sMqJtc(
b*K9WVDO8_ncbkbR7A9^_LQ&Ay2)+6l!14cIRm>*sSSCr(eLPZ$965B09;29FsDn{h2XrpI0samIpFjbnOHK8abl^?u61bek0pV{
_cLX4NGKx*7+8DA>=86ncv$Mm?*1<DP3l=*=xIg`a|0<K!bnpyhtpf4Skw3UxwLGc=X)loYhu^*H{k?rYg-pNGPCrn%_D8)!5Jsl
v!jxb$L$5GTHvxY6NtJWRZsv+iwCs+?_trraf3HoIT0~GA?l)8{-8ppJ)cM2w@>k2kT--vylN3c4jf@9ExMc|L$AsLQex?R1o@l*
r`cRk&~A<PoB6suW!9HE{(BJa(7=mVVx*kwB{9047IhU~J5<nPoA=5FvZ8Nj&tIG<uBs;cG&ke<TGkQiZf1o5k~WlSFH9e1^i#4T
o&Y-7r0JKNgA)4q0;jvwnu|DjCi;5&wsb{v6x|Gl@Z0(^*eevDInPH6a@DBo@_>YjlZ_Z)iL&Gq>*cw&h%w*J>fk{O{i_${yTN*^
_nmeJgGDg!P7a^chWd3oS#vDF0PKuSeo3JU^^kj)38|M6S@65|f<$`3f!gj4fp6^|Mf;1NyM~X8Z>lqs&DHVUOgep<tLW#10z#oC
2NxTGWq5?&ttcyd7&C8Z*_uSdgm$pNY_>PZNEvQ967M!duobX$Iu^rd>wc8F$W;BcX4;G$`rC<f=bh}i5svs}JIx)Iu`|VksMCa<
QU5tG7o<u@MseqOMhfH7*)5TUKc{B&vKPb0SkY+{S93)9l&lPfh<Th(RKFGWRm=2z@c%*_V+JI5ckaCF`TL}F7wdZ|Tr8JC#ZVi4
v#TK?`xWQPo1{s*^+4b(EgOz567xRE{kk0U1QrsYbmCEd-qstm=6g7p|Ep#oCAv#2K6%9@G%Y6!uKoV0Fis^_Dv8=f@XP4zXMPPC
ap55bU3|O4x}6X30#nlo2L?K(DPu;L-C9FG{)NI8pxp~?;bHKbWal0X{4SkCF&k=^zfl#%lIs27n%;DpI{o<Zasb%2>7c5QUn8zJ
Co}^J_|I?ZdM5t<e*m>d1x+XrG$uUA;;Y_Q@<|lv(Z`OZM>uh+Q%S78jf2b52@pYr$Mg@m)+mNZ7llaATeC;qXKn+6?J2}oVH+hA
=J}@oD9XVl3r>55&0a*6mpFY=6%wA+aqA<oyh)1ZYC8GkPU5(fC_dN{;t4_y4|&tVv*D?e1(AfrA%)~Q4oboopHZ+MqFo?so*$`}
qCl)MGlst5j?e~T6FE~yGz$xY15C*N7ci)}bFSg)mM>G8>`Ju2gMu&Cj)wj9kQn^wZPP_Y5XQ-rVn(`EY5ZQ;`dGlYs=(7C^7(WS
@E-oWHod@+Z7A7(9y7uN>_Xb=sa33dFGkGYVAYIp{5@v)yVfP?D)EX3!_&f(xA5_BeguVLd_(6H!+G}=x*PTAzqO;4CFFiYhp9#1
$C~4>{`!f}jk#suef><m$|=!5P|Ix_7AS2Dfu?@c2r)%ru6(D1Q==?_3%27$E1TIT5F^G;Od_}=QBdMZ)AgQm)bO-&Ru+tJk8FQP
?+S<Q`70o}2Iavu_nCUF&c+=G_Tqd<7O6bFV`uXeN9^PA1$Sp5H_aU_XEnG!U^Kd?xKZi+Lh%;BTayM+sg$$UhuO=3J<%Im7vpl-
{k33z9zU$v%|_RpWltDy+~>1>(h{P!^fQPfrv$1xmIjmzAUY0+=O{~4_&gaoV50r3qyv5P4z^t49}(doV1{U<5%ZK_L9o5=ARJus
EefhQ1?(ZK%E6fOKDGapPy0)g<l9g-lqlRv16#~Xb0dU`3S+l6r^iamZ_;`3e{47|+20*!zZS^$l-mrqyrTYkKkQ`v8SirqC*Q9u
wBsnf{j-V0zka)XmKBRq0Dnqg_;?%31(^LvL;W`>ShmvzjP9k2z0yub!@r}_hk5appZ5Jp@(JqxejRM_Na-0Aeq^B#WK(jMRxrY<
_fl&8!vu+8mrPoFfhtqU9YJv{3Wi(x&eK#lNZ(bO&fPo~yaWaX89?vZDhcDzeZbY^R8~{rH^Vwx#G7+)g#9X&e6Ek(jC^NE9*5rJ
9K7>n#tg07f`1}fnZ?<i`-iNY@qRAPHi}l9`|#+y{DxaViw@NMwlc9o?0ETR_hF)2p-8kE+D9Jd?>ARIY)B*CZdS{4%Uyw!TWet|
VfOcAE08oM#zuzGBLq&}A!%^!h0vcxs|s?p1L@sSpqvIHzKs!sW#|pmna<5=|A2TRsEOH^Wb2k?&lRqB@lUL6x484a5MBx~6O+0>
`o(`Nr_V?*%04Wnl_etKQL%uL67g;$z290acUNwm{wHq$`YKZE<f615T`O8`fi6U8c0AAwex%2S2%0~2n+>?!b21_4qA|JVe;f`0
!Mx5&DJuxhr7k38rje)NgLWk_>Eg&;)cuYq?yInG@cPs&^a9#XuQr_c!rhj!UQ0NT&3sy#@sMR2hZQeKv|~WUI&pTmB^${ppYjax
950WP$q9WxBi!5NJH=CrHsRb%(@}^zWntbuv?+eU2nP_#s6zGV8$4e_N_v2HW%O}>_s?MHehw>b6>Q+f|Nr~%vLywnQ<LRi{<<k8
Di0UB^{AaOyZSO64hk{SK+KFE2HQ|*+vU$HtAhyb9i%Eg-{}KP&7YzRJ0|WQ@Uk5Ztr3G2L9~WU#fO2<o`%97$&brY^A&yfPE(o9
YUZ%{)05lzhnhKGb>lHbv!2lP9~oUk=azL1Kz;QX?1^~BKfg~qGrButT!)e|a58?*`X^J9(0O@Yu;6#FkOkt=SbX^C4B+Fv?YOU3
*tI)JcbUEd4jBvRdM%#`zSL<2DkR<U2c8GH8&8<TAL*PY*{XnwQeIZ7Fxzl1r;h<<F^<3a`0JRiSi)}Ty`m1YSMMI!-KkXr_los%
P)Pph4uY+C)gLhT4M>hJ7+HTimDs(lO}GR|8^jv|Q89|dsHs$c6XE++r=XWk`_Jw<3^tpxRN#fzQC2k=k^Vg%6yg&<f&G`w^BQ<X
m4Pd%2oh}JShGa>?KUhmc6$N!7NG||%;;M2z!XHd)Kt<QLK;n=bGc8rbg)h|7-*?c!U6P+mA{H5L}=ocT8zZUaWH+)g^&vZMh*!A
2#L`)ebyJ%U8$<9U5z**B&pe{m(v^SfoXx*%(a*BuN=2G?)|?To(F?jYeJIN`$ha*<yDtbhmV3|l}HV1yxG`pmU>JhjJ5T95XGlY
Ns&CWm0Wl$c90N1Q|u25z^h$^t7|pFnZesZFOu`2w^b?%OO!e`wY%5PhXFy>A3-LQ=`j55<Wf3u0x_mnW_bh>;_lFBIIM&#1J)AN
=E$^bvv`w87w-R1J2Ea}woL?YgzMs<myeBMdp~#nOdJ!z`vBk&V}7^a0V2Q4Eps*DOZSo|EuLg*0>x^8uq46oy%=`xv5R)6$^<r1
#0pdnpRA%-QwxPmK_QtzUTb_P9b14A4!OB3G{9Bgs-;Oz6j4nMpPU*PM~a9DGD--RSIuM8eQ}*Wejxh#3vv)3he01U5Y9*`r#bk-
!{fp~(w08Iwb@}T@ae?4L2jW4=dun02gpa*9?`JuElUr#mqz*Kg@Q@Of+RSWrk=G3;x;o@H~?LD{7Ohs`fvhLt;x4H(n9c$n)SkJ
rzRQ39dZLwA`^8Hivd5(IXhq7`{s}k8{db)x|2}!G8H@S?&ymDN;@d33vJCkaMR^Dd2SlW(%aa`tKT-kKB~Z**_hIy%e&X(5Bi2P
xZ~-?T?c|llwy6^aFZJdGDOxEM<H%86uvXHSShV4kSIvPv`I*-{=ueZylc>oB5H-y@PHJN98<a+RA3aad3$=KHJ=0GCrwKohkMwl
n+K3P8YyQ4ZD-`3H3orKPU>;s5cfzrG0M1?#q>Kq>Luj3>~;J~O}sJVvpq&YnFY);RX>eEsZ}~~XOFi9zfHDMem}(08JGu-mHkEs
oj5kMh`(H4Utd`!^q_!&CP{AL7_~w=2(g=V4F<Tmqh<C@D3V@J#7E}@LCo`f#KI6j7ft7RKAwL}leIKRIWQoMfs}S{Q9DK|$v~v2
kTPF-kwL(yb0nEA&y<60N?t<5ze6g?`#Zpb_tn4@$!-u!96TJrOrnzEgYj7fx`T?Z*KwZQ>F`Ebbf2u5Y~pDk<&sAQfFc&$G4(+q
8~ydArfT?Rkx;*j|MGOuQyvo^(+v)RUbiRZlsBh}+xFX^IIwx7%2mdJYjS{uvZl;%fVftU2><rF1Wht4D9Yzr{q1d5PwAmsxP_TY
PZg=GEp1YbpI-N}p|W{O>FxXId{2lm>A+i3S4JxI`^>hG7yB*W0jZ9Wz@m7596Dw4S~0|Z=oZApGFyD8{9UT?E+cs_l-aM|vFB#`
9xZD6DKY|`FMK?n<_#`jI}A_}t$X78mD77gw~|y1iMFB<?e~}3Hk>!tk!a7JmR!ilCRxR6FH7%Ux+Yp^jno5j-U}^&c5fupDm0<2
C_Vu${O7%>S&(J|{KKRK|Hd~Y?-}KNGl)Yna9v9#ghCXjLFtjVCQrhWXrCRg4(8$|FI~4;-yNpkudCI(z}+n~@{4c<R}|x#T*H6>
auIsTy=a}1D`rGQeTT8hC1fB3_{j*#`UXG?{oYf{l~e_v-*|N(Rg&p7<-X<->C5kXH;gyFCD`yiVOT<*u^-HT6SPf20DHg=MPg&w
vaFx|C^ICw`m58I*O>X-+lP$~gP)GV&n-wTWcqjKsG_cU@n!<O#mTaz_D#*Q{$0)Q23NqM%6$O}9h_sQ!Pj$JYO3#{>7OeBrV5=*
Gf&2xU3iQ#yaa(nhL~1fe2506?Lo8yf7ym{`GJ8gdpj_%Ad*rGgY~1B@Ws2A%$Sn>!YSysqWLj-e?|bN1ZxFRT@@g3_v^x!Fo?(R
os`D86DAzPTP<NHdh9e;XL-{22yosJ{QCaMq^#*v|J|#)WL*gf4tF81=rL=6txfpW(#$(#Vr1k^#n}QQm|{Ga4CJtp!cOv!)6%y#
wXYP*qFWZ{M?Ra9ZH&X)S*9Bg$e)ZwJnv_g`(qUJ(>?6B_9$n2{c;IH&*W{CMK(&z2Ray^@j*qDWfIueZHZq-s2EZ9I>lDKbjJm?
Qt#iUj3y(A<~}YFO;SZZ0}CUh-$m>pg;&mfcD=DUw4sXkips$<XZ)A38}hZ<4c$JJr-N{4OqZ>Xewb<X)6ai5@B2WRn!BFWJLuwx
ulK_IJNopL3Yy+z)0=@!@uQFsCN|t8j7=Q3cj%z32D?R^kdQ=|S6Tinp-$)!rEou7+oethcB&H4lv-%BMidR`C9tl`>Uu=oRXK?Q
t}Vndz<h}a&%jEjgs8NKFGYH$FBm{a;A<E?U`3HvTkkouB<v?Q%YV}wP%ev_dEPWx_1u(N$)0oeU~-`r74<?tw`Bg`S%r*ChXZdc
(1G*)6RwqNLW|F~TCBmqN{o&`k~us^WW_7?g@X~#`+L~+IFlJ#jp@H`Ha_p)8a~k91Nne3<)A$gag2p|laXlsKy0NwF8m=1<FtV#
FNmZ96eF&hWGF!HBOLRD!B7>UL2)!zUQ{|+Y5K+B=kczxlPlSoq;AlTr3Zi=BkT8y4Wd@@!$|q~N^Sho!G4u&qkkAf*`_%yr-ti;
66^$%6xRhKlQSw+IB{qz5~4Ag{W(WhE6IlPB-#QH<`v*6`b(W3w^LIUDREo-*xQp+Zww9Ru=vELfrBos4jRc4xFo~%{$W}caNtUO
+ycjhXiFfn?Q_3^>p!!vEq!QI{n_)`K0jl`7zbBurPqkbN??m@w;I^J+DHR?9Yh>%kdu}Ms(&98Rhx4Ybo0%cuB7Ep2LSh+;1^>E
=A3lYe`5NuGFu78K}~@eX;A|a11z~uy%UL;Ska}j2C8%2&~_TAiD_U~dTf_PL7itV3zh|&_-sLPX+I3n_?uK0D3)_1aW-ITan9LE
L<q_0ioXb!u59tLAF4a2w3cY)&|rXq1vh#vB7X>ri}>yHXrl`Z+f_$TT4oJOJlC|8S3moxo7df8jfHVJU^jY(W0{ekCv`j#?`3<=
g;P>L*QfJhN&=s-Uhc5d*9@pU3m~#01B$iYfK8Mi#)!)RL3@1#x<V?(39vY;&GJY~g_SCtXj3A&sg7-S-~L_^{Pd*M!Z?G?{wok@
WB1OXSWh_SqGwe-6jRR^Y5+wSHb&Twy-|50yPd}$AQMe~u!|JtBepG%=0rG<AK|l-QUt3_I93cy?B#bH=aUW)?q;(j8ReWXbKb`?
x(zPW?3e>9;PJ%vkEb{8-y#>GseO!f@Pi2GdQnVkNfJh6w-M#}3jqF-+!DwEJ$fd1TMip0pFND^qXLcFRhD=0_k;LfcgMLxJ&}2(
-rB-UhC6Kj4Sh1~V(oGyG&ZenN$9`Wahd!@E``Q27OVvZD@0o~s5g&EJz%d&AF&600O|cw%6A~PF#NeV<>y=6z`@(*7kAoPhp*&U
oTff%wsUY!7bVFCt+IK=R4(KA8u4b!&SYYqZwj7N`ZXOdI;hTPqihsq<b4$4YtTRqyJU!5+0rd$Kjdk3a$DNnbLdTu{r9?azX>w{
GCl(f%DU$0>55}i5fLZoiM{7?X22h^lUwQt%IJM91b5Lg=7^N8IRb&ta<&~9XhN3NbFsqmH3uU>#w!M7j@2%{^f7~#>fYt~)U!5Z
?qv&B&rcjQq{~xA)<ARoRKf5P(i@vvh04F<pP1thWG1!@h%04SHZ{9_SV|7FaKkaXoa)R-(9W}6t-$LiKsNEq8(JL~%X?7sM!nBD
ZkhNcZLJFjE7#QikyRAbk=ZBQCIL&Skk$81k#k2;#InuGx^me4fMW~eN6+3Ar6RDRrx46Sp^3sn?QHV>V+{_F8!Et0Lei|z*gFvF
+DzE~1AI+~h=%(>GC&60li|CLnod}iXuQ^}c$SQ`jpSZ`&Q`z>Z*COW&rw!Dl+^zCg4o}s9rj527u}|v9==@qWA|!&aE$Z*SbR4P
4MUiKL^LfxNgptLQenNb{yLfXqVQ8R;H)|pah`n8Zq4K-MCki#cm#Q3y?L-VY&I0_+IeR#T$ekX9Xpao=|(6VL~Ici^O5hF>7-V0
V=^(RS#*~Ys$QZOSAeTw>fVvaRh=-eivkp)g|6hSaJ}C~V70tUuc&i0Cp5F|bM+TCAd&Poy-HM0LhV@7QxZ$p2wy<8W*fzDx|)x2
0Z+FR-5Rulh2yrFuWI9wyRG}wK_)>qNduIK$roNj`H57BHmDMZWimN?aq>zA40}xVL*6lZ1!;n+M27KXN}iSat=eCUFO%Le9tR*I
bm5pkF&&blzL|M3w2rVK2&R%3*hAVvL?t9iPm;M<ay+9Aky92Vnn(DgReU<K;)})ZN$+|ky-$6oHV!l@X7g8q$iXrh;Ew?FTO@Nj
oWmVc9;JQ(Hu-ht^;c#?L}wjrvfgpHE|K<dSMg$tDxEAa_a0gOI<Xe=lSSc(R~f{OK>ozYmrfd)R0m^C5mW-=f0^?bO5Vh~hKH@+
u2ojf%g>kbWAULFS7Q#vGoIHM54;rH7?I=$d7*jTLe1YRr<Nd}62L|cQk5^StqZ3u3r4lK#`-b&ywU8tU-(~_yJ$8l)i`a~=z{PQ
f*?=TlA;l_CDrny_vu`bdHFnKS1@^_qz86nGIz3>dV(K(umW=4MRZP|G5JIv?=YiPX|lv9F~9CwaP;wGi>5SGh_eS)0$IPhH8?q!
=C(=~+BbHiFU?iUZPtYyrbe^4Ck$2WL$KrhuCFlAl4<aryg~2{`h<VR+xK;=7j?yJ4b%hL*XZDNc;h#T-z~wdVeBzieCHwe@d(;O
nCs6tFR0a&?)3Mzol|B_d-|23#z1w}RCG)~>F?lV*fr)5509*-A~<(3XMu&4;A{W~C?e>@swq`m@s$0ZB9jEEFNJVF1$XPB#2T0>
{6A&XFg)+KxRhVM<O*SV(~iA{Op8|~Gk9@fAwCgvjvIVdJ~Ld^c&1PPc;Z*UUd69YtGtZ1Cg_Fc>sWaYGIAd423DMp6|F85r4zF`
P~Y^<fa97Go;1KYBlob~6niaF)!Yk`RQ6r@8#R3nWEm*F6lS~rGxb8=E<fgjgPT4SAnpk20y3r~ZTk@ow)hhD!IL3x)_;gKx(e?#
n+`9db}=?GOW5(QsM#|QF;mS&Q#F2dJWQ8t5;m;xGLs%udgBw8NUO^y--il(P$l14q&_|ODvPqEbV=J<f3a)3rVh!}4D1b^m3o6M
KyVI`QqEj%ei&3H;EqW_E%rH2+9ANU29_pEUAiPj(QiSt5H_X+&m5p;kidLv^Kba|XGRY>FHvfcW!N5mSmP|C;-MncA4-!$%HxRn
sO1v`Mq=Nck}>Ty;jbyp_gOXJ+W5Isk$BXyDvGS(Zka+?gvuPrjN$9)korZ7eyaBm*IBLhGH0QpX~Um(nDdCCU$qj)g@{N9UFAMY
)@5)D$yg*tx2q!=@@=Yx*5?wpAh%NamnGlnkX%DXP?fcgz5z(XI<M56M!egXJrTJP7rdTGfeL3)pS79qFL-+|iSUru4ueGbXPF_~
6HLXks8d^Qb5YOb$00v;3kWtp-AkbhT8}nD&&&>(Ic7WQb==%(%QPRv9WV!2=`a_9393}+Z3eA5vXZ+&>`U1jGDNv|i)Pv1Z{;X9
PZDcEyR<KCAhBhSp#)vTr26oWY>9C0;XhuLJp3r+xz;p^V{*6FId`7~Iw_f@A85|6M{4g%stQM3Zw@E=m;!{C#aQnr7^59UUzm!~
wnnb9=Ue#=Pan2%f14okHvd2UrY5Z{MZOA_G>@ikj3LTI-y(kCMnROsGH|Hx4cHGR;{}NVV+bhlZKkYnIBpq^Ua&4#S}3m#f&X;6
FzRL$gdrD&!aM@pIf+M&NA=0i6=kZDW)6I7rDnIVYA{-L$5Tf38VSLQgZH&!kvubX=+PX3z;bM#0AK8!>e!U~^Bgk5FMA%@K%9S<
-$le<w=)ofSH(q*|M$5n_DTGp6#~0pd0S89)tz&KByKwa-xVL^6^&f@M*ZBu&VJZoP1|%Wj*{Ft)fk0e^U*xT`904hG)0C1bThOb
fC-JjDk(P(roSuz<sHIyE@Sd=L14Pawv{-l&*SfcV;SOhIEtW==IuawN(LB+_Yux259pOy3!vR008{C8*5&jqarLvsz=D$%<Jnuf
%s$tP6Y+P{ek+{4f;812!Vntk93Tv43QnXtU%V6dCO%AAYB;Qi46LUKR9Z!H$toceQQx>iqdaC`j}Is}hfPCOgcey3*5h<)T<@i#
19A<?Y#aDw#C6!ysHVgG>2Th>!e3{K_RLGfb~RFFvn#aL@!oNv?SqdI(zB%&?dI?FCalF$(zdqhj%a-vRQ2WUbT(aEtiM1J(|CTG
_RFQ6p0aI>IALfgD+(0mBz|ROdyXNH6<WgL1nukB40(o$cQd=BnG^cyh$@r4#|kBfN5ju(T9`>nW9?(C@(jtfd?HS@!&sf2#rnA|
kNKT0q;C;u(nr_ncPHlu+4Ib5*wCrmMwX6$<Ds~y?(?{VSpjluud^qyP*Dr|3=nrhEq(wd<YjwoSJVphEYg}!ClEyg(>j&&UpQqG
Yil;CS!EOee&cT8TAt03`XZP+E@w~dP?q#KxhjC0%uZ61InT6xx;>>%7sky{+n+%#g{W*Av2CXV;N?(6s$Z#Kiw5uM_o<XCLF2g`
Foh3|oik6mB1nj>A;dfJwB|MlsKQ|$gZ}fZoOrTmx#?dC^sgb;ZhXu22q2xWA6zYJKu{lP-tA>bB-c@LLGV*;A&5muHS*~hBajpb
68-l1Wq=l)f}h}A7N3gZggj2+11T)+2eLipEgp?2fKzruqAOA{1*2(UVa=b=P>dM0%Z6#;7~o*`3(Ua$vQ}Rx9YN6-AG-Hl##fX8
)GCK*_^fQgD-eXdI61_*IL3>w7_9HZ&N8Wyf**~hrQhq9j*89zLN`wlA>akYg^*DhgyqWB3~;0mkWjCoR*<SYU1@iNVbr$Ib*HD6
4A6ufb?FSbH2m>Dd0Tn0`HH3`AXh52!>NnONJI5~i(%P%?flu=3A)Nj<4#x=n?+<P@m9ksJ(QvL`>3ZBVZ2lb6vUD9^*IWWQ{d6H
HkJq_BE@b@L&8VDnil33SgGL~vC-~u&MESazDsXg(54wCAMISoBy+2Bl>TEr#=s&m8lnL~E7_h(@bWy+$_$QLv!kwQyD@cb4jBUQ
Y=pmU)sEO|z*~Z}%Z(M#-BcUz!G3k&PW@aiXY*=}1#oRawD5S6=t69FvoexpHPqDd6GomwZsyoKEvb3jqd4`doO{Ub2{sKKRg|dg
hoVv7x90kGFh}EfjhWi0F8e~Pu2IILmqG%vP|>=R+^X$pO#9KLE7$>kRE;a6IRO%p&(S7*={*_R7Jh6O%}fL<Zc}l7b{MGdz=aMM
dX&CuWQ%xkRf#aSJ_bg}ML;<aFE3^01$wZueX2kbYUdX@^XMJLzD@B7k%}VPHbAz}?)qy#{3wrT)`fHHwbMa5Pdk|-#rFY*{!Q!5
q2js=XNz8eKkk9|e6J?I{SoU{N2GIfekv<`O_Y|#_pcxZQul3=5o`mrxM`nh>dc8+FooYybq%o1%Mbj7?8U`~!EtE$H2d@d=9`2Y
@Ej0d8d?zdme8`qpqae@{C2m73}~$J8aXTHgcx6$<X-Ff^p|pwo652+$Ub#;`u-wzfVAxBAyog|<kJu`?OX+~f6~IPxo++!APqA|
u`v#q@P3rKbL$T+3HVU-s5Tt^(G?otq$84$d)L4(G&Zd+R_|<Rb+<IeFAUk=QthzlzeR@)TO|;qS1#slH%pG_gj3bBLckZba^RRm
c5)9Ow0=`!?X?FHJ9EI{p9>_@v)}`kFHE*ATKwS&=yjOpt;OK~fGb2qsNJw3{n$oz7e;RhVWXfR&-Ef>XZxvQ)3&y3kio*MpY)G2
5Rma%iuzv;KMOuZDKh@pgH{#q91~t@UHd+zX}Ybb@oC|G4z1>tAhz>E4|-FqJQH%8Ej|Jpz-ygu1qU&AhVgCMX$WL8t9g&Y(eSZA
O5}{rNwzEj#Ro2ogt}(0?27@3cAfeda-n>oL<c%R|9xRmH;XKeKb{(dTqMSM&t~35?exl<ic(yEqAm9;soZ+3GwcNC)oCPD{FbC&
5E(F3pWKrzXW4P54D$87hTqmDm@Gg|wR&YHnb+7@Wp!`%nQ3wJue)P+<&M<<bqIArZiXGHErI8mhEB$@rm#$e^qxnKK@UtO!$f-T
HlIQxfYF3HNk`7#wSeO{+V)s9il{=|U*vW99IY>4k(+0>!Xyy>UQm=_Wr*hH=tbKafzJ9%na3=YdZ|<`Xv7vy3oeDg2(7oZ+#6Tk
2NjtXjY`8`;b4diV$T3w{mDDB$#YHi&J(Zrem&<p2a4n{S@YnL1!zA1(JNVGd>+mTHM3zTq)H&HKDabV&I-BuL{eOy15_q4B+m_8
T95E1v%zE(2tK){c9kX7BGBJBmPKE{P~@#+A%6H@grgM1KDB237{lG0I%M#0?0bmA1!XOLYrBK;aZ0FR3ojh@Zp&BU2&UNBxP9w4
Au--0+8D$08NnKezCkt2+{*t5AVTx5_JniFw=lr;I0+A4KA^A6VyAkd>0Mq4QbG+FWkO<$917i7TvhLT?&%TG1>U|G`76+P=P8EM
a5e4~suCm<wa24XJEX63Y34_!EUfh9WU=vS%M=c7S#LnpG(<|^2CU-U29I^p1*y>1iGsnMyXr`%)y)7-yKVU7*xP7$81mJDxpTVv
D<fDPQfVQTmEbPJN<3ysx$yB1Scd|Fs}0PW>0}hhmz5A{paO(Yg3f1djhKe&xO^T2AC=|-2&F={6f8U9(vsJ8(1pV@M4e^kXMK}5
;3?KWiwqER+|08556k>r3?U$9?NSfNEupVkw#>gIn9RSuRG_Eq`TpkWMCOKzJdYsSN5(>1z=4yfT2<nTFY3`mC6a*cCVx0!$uf5@
%Jbgs?iNXx-!X=0@xcu616K@OE{E-8r_t^jaS2*Ts>9z@{K;FR1<QzjfmS?N$8FlAK~82#K>#^hal#FOmgVk88$<jfm7mOvG$->w
gsl1s6TScDO&Q05zVI8=nHDq9I5yrlGD&4t{fe=mbcc|@`q+8NK9r=Z`UMJ}ekb=2nX~HBO16g=BZHX3_6zbY$!i7V>Vfo337iru
6b*iEUvKb%7g&jg`_B0w4I`{5q;%kfEt!WJrE-uO*Y(jg(aJo#AbRKiZwA<KyH{mZj(|ZT8OP6g6ebs@01sSfBG9N{N~)kf+3Tso
ple0GrSBQG1ZesjO^eMU3u5PZD!KvvC~H0_2UOCnT?>d2PT#G^aeuFhYFO0!oaf?Y6Ft$kj`-ohh5o4Db&i{sRY4#eG*~qIc~JSm
!${-L>*|oFd%^jG!5*WC*8u7%b{J<7K<@(cLZ0TQAk9Y7rqPdyIm?*+ks&gpJuW1MEn^c6?QxOT#4w8urBOC@AoWr~C$H}pr14zX
#>?HzG?<++L?#?*@kyk>P$F_XnyTg1ohari1BF_tTu|=Dr#nTet@xD@O)Y|{FwIU}$^(;i=B`I@ixqwq;>n$Hhf0vON3q~C_(-~m
Prgx;HlIk$b9Atx`NE5@plRPa6;6(j2WN9ThE4EFvsIb#mZ_bzf!R{~ljOO2shIo#<H3Ar`hx#%VZRC^s&PTLO}%*Fvz)yP8x+tw
nhCp~>@}e0X~6K!BsCqK1rwb(V5~ZjHs58@(MD0h#=Ygv`-hneGgh{T2b>{M*G7@PxZz_iu*CPhcb;u$!7hUE*3~tqk1?K(KzRk7
#USc=u9l&RwyJlgT+V!OF_naqcEgb=?~Ss8w?<8yN0A|g9YoLO`5ht$+SP=^qnf7pBxo1L`k>+HCa2KMTMN$3CO?rESFln3On<0G
9^5t$zXkx;E1K_|!zsOY!e&q}^1e?7SJD(xEeT<?lm}@vKn2cv8b4D=jE}Uv8C#puZOx;?IJW|}z()a!9{njr<ebo;*Lk}!PMtc0
vM0raR0pSODHq_e%C0J9!q%3Ps$qxJDYFrgY<Q_5D%?9+xtjic_ZgN~xUzp@M%5geVYa!l$-zNlj!jkI?6e+^yma`mWa}s_fGc;_
vRE35Vl|as6QHNQs_M@nS6&E{rCEI6QBQ3AQ>wPyhpq1gjB!<~P`YQPg2g3=U`Zbc*CX3n50iIW9%hO#=5oQw{=LGzl3AoZ`7gE;
n&t^eHG%RsP<9=OhHori4Y>4!q`rcpm%eVyh!Iju5kYEi<$;jpWjTt7;CzsgRR#tZm_jUgLIfa4UKyJJHiQfNVj1Ig6CB~Qvt(=N
=+ulWV=sHL9o{DQ%y>*&Gw<I{CxA!Jm6RD}VwhUB!5f#_L7rjF*w~2$d2@3CU;0o;-jBa_s@|nOK>}QBfk(CPg1;ovPLGG>xFKM}
y1QC35<k+y!dI(0oqt;%${u?D@Zvq<dpM2GltpaxWrPC>4}L*wHqA+`{#7hHh!Yql-$xveaep}xKVg0LO3io{^&t~^x2l5u=*<g}
hfHVoA*<T)1%c`U$NooQ*vqKX*}jzfY48gu+U;BBKAYiVxWcGNq%u}?rA_-KL_5<5T5oW>zId~GFQ-onU1H-QVa_6$hef#hE+!OU
!u>^T&K0p5R8)=AvR>BUlUY@IiAu88*}7F}1|$+V6gEruUvUEQo59oy*{?z_z3O=d{waCAq<fdLaEw;{LXbnFLJtXy&nhe2;MNmx
$R5@oYS>kwdA4a6lG{7)tk>9T<!oh&K&3KLLSSvE6ood?2%Mois?VPVBBkw)L9@*cR*qjl4V_>66<=|%Bev!zTs$S$#`KCVz7)a2
0kiS)*VK`kLX9iMkk2qoJ4HVbq#1?z8962Op`oUw?creS0Yv^Ddu2G4w8A@v<+uhk**`!BWkS)86eYj)3FPsyEh6wvt=KRU=cK-4
D2vhr*BB~0Kb5ifK|0#0E0XWYccgNy`W5BBl7J#4Xh*>&5=`b}yB<)2hx$<sW_n!*Ihl>w=NBGmJmX(B=i4$Mat9$?oxZK{c&zq(
Bb=#KC>)lA%?*wxMliX5vFL}zB#Oo_{Ffhav}_>BqS(p`7(s@QhIytUWA!GUrc)=cSg`w3S{80Cc8r;L$24e&SsrPs(!&ZR>5|>n
<HPF-*Z&qfG>g2C$N&t*NZR#P1Fc%NtSJX&bNx=-!_fOaL6uE!>VJK9l=jpY9i|k#i7nR)fNE4|{xQD6zHw+3uWVq$@=Z4R6&JHb
(gA-1aR`cIr4bh8xALzNkt6HusF@g}Q`8W$L)fBDNNXU4WeX_MVIKf*9y=Pe=5Bp8tx2wAFDeS}oad025U;#-QMevA$kn#5<k?`&
Jq_=kP6H3%bWz8ksG(ek)_UXsozbX-`4n!RBYFjCVjB@9!Bs*2?iKbIc$w1iGht8S(olrjc>wF@Ho~(=qAULUlpf1g{#sY#7;!xw
L8>0*Scye@6Gg(1I2346)@J(|+h=FL6^s6QT#IGi){@l=!gWoZS(|p?ug069^)(a!H}wt`lV_V=OC0)wQ!*(M%A|Q2hY6YZ8M6p=
jwKt-OcBX5v$=T685C67-bV`Zq=bnfK&a9E&^ej|11q~cIktLGZ#{Xo*!M!9zQuWTT(J^su^jA?k;hqdqATQ+a>9cWEe9=U7l6Sx
L|ia(E*B-zK=`9Y5>5y%l~WJJ%F>X?)8n$TCz`@-+1EI_e&;b}jTqyQ%3OBRA1t{+ATM5(U5%Cp(q8&D9znL>v6~|xFI_ED7x^1e
oDllQU(_TNLCKge$32imB}tH+ehpmv3$3DnqKdaGi-sbIjTb9l#Ob?EGrF5&5NR9B{$KN6xV5%ngCv@Gsw?>AX1ETWw1<{l72i&D
cv1Y1R0MeJ8?T`}4&?+p6nNhrl&W{gl_i>D%_SiY*(*!8QEh6E{m#L5pu%?3v~X<F(9A9?G&ffAplJo-LBy>6GCkk_*2Im44=)=2
$;JR|@Pa08*DP7DKUyuVwFW#w@VLeJ5REapq`=r+RL5+-s7oL4D!{!;VpW=$RJCrYsDrwDGhR>xeBTwZM6SxOE!K^Lpc8q6$RJN;
#m2Z^&dny8RLQfB+QfuwDRpxx>Gc!g*l&_IT&zQYb+2s<Q3kbO&AxcRd;{2-{OaHSn3-!!gc;{e)#@>%5=9pxK@-PP=~~Kz`mmN^
D8|lp>E+2dandb&_d?3c{3xvIoNyohm-f44vJOv`M5oYZdtY@}Me%ep@HdteYF`wT3BjcmOjP%J%H|h7l8;?X;c&?r88|(&;~uiq
BysuIl7@~DcS117vvWN&!ObF>skq(X#zcJcB`3TsDUb23Hg%Z-So55!cBF;v5(}Gs_L4pBEEb4!&t52%Nd&E^$5ewl>|ItZ3C=TO
YLiAqI}HaID<!j9{oLr8gimdpN8lf7CZw2Vf?4-?1D9EbKIxx{AbBaUb|biuGqD@Fy+k_%PXhOvu@?toe@7TJ1{kgZgW{CbQsxAW
&+Znus4I%w*KQCN|H!al??@NjO!6O$gsmFVTMt+=#4H4qHR1LKswrYz`rE|dHTqtItXR8fs4rfZL}!7*>LS5X<VxEyW6m_&nYDR(
u~^>irEvx`1eR|mZzCLUxQ>_1g}{u?+D)}oG{pv6pM38!8DR3zAN_pnGNo#KvDtjAp6)@d@!_^+=<I;ZD6#5Wpy~nuoI}Tf=Nh^%
FeF6V@Ei=Lw0MulsI8p^FBx1^R?fC+!J4R0y%xfkk>^Rq&PDOxQ<2%POoqIt-!i;EJ!n@yX4DmsrF1-7@Ng)XbnWIPzM8DZ;%9|r
gQNmGlDxuMPmBBCrlZHZ9ZMpsZEcSp4a@t+hkD6{Yi5*T_>4bpc(y#=Z*)0WBz}4BLS`c;=gp;3<gPcsgFKNx;8olNoxRrQjwkgi
CF|PvI<U)zM2J)WWICbZ#(tVqW8I*O(#@B8as~yW>3uysw@1V@YBVhw+`US|yJMDZ`_xONlTIs^F6{<7X~e`d;lP||_BLP<!I%&P
Z3mUKOXPWMci*=D*B*B0KrIGWB|d^_cy?=C9b0Y`@t|?ksGZAANDn|5??le5;7=hR&FHcm_8#9d*i_Jka0XSJ8)CP6(AW)a)cQ;P
>{sRP8`X%A-;V%FG{(fy{FElY3G!JWT=PB_blAkB1Q=2TS#B%z|Hf*uz2V;2RfIbU@U>D$dU7R1f#o~f=22!JnhDf9+o&*_QZ#xX
b>kAj+K8z=Sx|ltmnWYiY=a9<89TReQJ25`sZ}EM&G9jN863VJE@Okzs3Va&h)14ar|V>O*!NUavo}e!{VGI%LzXZ;Yai71pRlLd
zRC#@#L6dY7$=qzPx(lVO1b6zYH7!moQ6KN2f^(kimX;Mt}=FTHKy$8nPOf6Pf%GV*~}m2w9XM?kNB0mJp6^;(jQSVnCI|uzz+nL
ce2)PZO5CF?U4JUjKd~R*OnLOeQ$DhUP3@_1x%(~kpv-%iq?!?C;U+~^^t7ra|;q%ID^+9JX@^&S7UN~U^CN&s>|qFA%hb`zqy?1
&Y}(zK($@kZXMTyZwo(d>1uGB9clsB!B9r<py-1+dAVQydwJJr=a15OE*BxB;F8IN{BFyiwSt_hXh!a93<i?E#1(eOf)V~1kNW7a
@tYTSx<oQ0ly>u8@p;~KJq_p}$}$6oP#uMxd(??+;Jp!`%+~J0x3KC6Y=3yG7Lacz(ycyx<M^(AeCeCa|NLYR5i5G<Nzn!DO^zAC
I73eaIZqqW4ih+Kj|!q1CL71y&PWW@qF!D)>4*+Fg<z}*gugGmCfyf&!SpJxIkfD6NsqhHh&+9qw;}3me%|2K6FJ#c@Ve*^>q8Hn
@#&FlyvfX6%4(pJVa~Ox+<M2#R{9JW?k+`1Uo=-}D>s5)z#YHXY|iHn>F-Yl!m0^o?oN(rTd+`@B@>rDV(`K4|50CFukY3~LBfr<
7!umP)VN(O;z$_bUr@Myw}3IDUdTsqLe%^f$L3a_B5%s&9;g2z)Yqqr8!&z-gp&i;Y>ysPg0M9>W~z);6IkLI5{AR#1wgL?-#5ZQ
dIGYwzV@JtA~V`894oE05aJlXfjA0bL?Ce1?J=pT2aHcP1Vl9)g*maPc)FrLYiZ|9Iwag!s24%DH)Td>8I<R8z9n*NbN)CfC3q_&
vwkkFocCCTr~`=Zd)Nw2(dBe!{fYD1A%Q(xJuEoJ_XtqZp^o^^t<&8Ov{pE?Z)=ep)@Lk;h*3HosNh~8C^&zF42JKxM7jGSjm9eX
;Ak&V!jBtpg({Ogxdtv{HdhJSF-tw|7XuufbRyJgVc0c;8g5&IfTdiEPnAYxH^_`ni0u$Jy;r7pot)oLKI%5Zym0Uw{aHYS#lp%^
*%Lw*Y_RKK>U-<i>VLl~+1~S`dvAn0nul6IEqLIb0=0L@k}7e~RHm`@o~6dBwVj7Mmti=;^uTT)yBUadi-4)b1qD|X^*kj1P5!R%
yOcm+8@f$J)t#hPZdR$ax&#s%djXWLz|D(~ls}ZmJv7HIU;-H&%2cy@Pc|DKieT!9{XtoR<zT#$R3p62ggfSckTU#crLNJ)lSP(q
86q6UxN=aA<@N<Rv28IWYi7R$^O#}_hyN^aQ!nS&)=K-ju)gkx5y=Q3?+b|OfV)G7<F1Qiqk>w4s68k5<g+m*p!7|$EkL@An6NY*
`O;T@(#Mh~Y;d_Oz-Eg2@jrR`&7w-njk(N4;dccVynw@Qt*RI19s`M4(c$8&THB3c4sYds1gdX4&{;fMLL#WP+zM026&OE~sF`+s
-m{p_#c`@wT)LP9Rjyi=dx@6lDCPe)lHb>=Rf$I*K?gtml+n9-SjN&uxtY{q>_MzMXdVrL39!|I9T-2~JzYe=!}9Y_@$0)ZEEIjb
(}5#VQE5G4D&YwjvRlK)U=CIbvO+ae0O*_YDN5w9IgAQD|11q#4MGaI5}6B;VB%alT_T!Phk+L;r;6@wpC}7g<Al#i5p%IQa$tT?
U_mhmKckTCpypd4PG@2;Zx<UO!wU-}!37N8kI<7p54%f7=6cuDAt&3;j?Gt&A`2?qPegY^Eqv4M7F~+P!s_kr6#=*n01pB;Pu;&N
^fgbl%XNHa9D}@5zmn0g8G@3kp+C|xntJIHVkMcl$eDbyuTJQ>RTFlc&!w16j{rDE3rni(>}~m*%}2P?CH7#3<uo7AEanFJ#^!GT
KlQDKX&KGI-7*GX;OfV6<8gRx>*$u&QS%wBTVzMe!r{rjk$6pgpvS55f=<-9QLICPE>pI=jiyHi2s{|v*MmBa(lI&16t9>D%}2ah
<JcdRnqpmdu$Gy|s6RpH#Z@FpVp~?27UcZU6GOMhvg0FkXjHaj-_(RdVSS#WGWgV)1hnnG9*Zz|Q`PKba-@V=&V~N%)-whi9fbX<
p<I}?{Du86?B4KB6V?<m`s25Id}2BamM)R7pj;-`E7gd15Yhw2z*IPIK(8;IiDWI2w~=m~GZARe;;-USak;=+c~TyJ)dc0j5jWkb
ZK_V(3|~j0zKm_kYbv)6rg$@ss8~J*NU3ywc+F`DU8j4eKzaA-lG)8E$98nQ1Q4S_R~Bz8NYpBCzh0DICS4+~7rSUlTFJfq!oOb^
fWirarskCnq{DGU6n%NLWbD{Z@b9~YIO&1WTp5XSO&Sp+AGIBWU$Menaj$W$x|N+mZ7|Hi22Rz9yC|yyb>Jbi?_dQ*M%Br)uwf)z
=-|0!sZnz+(`JP=Yeq<7`#}uZ*9{h`V^~Bf_2iE>M&4Bawle8r2eyj#jICP%_mcSGAkwSbv`d7N(}&c0rm5;2<yE!9{KTu`m=GGU
0^g1)eKA*^<$znicf?}odnd<S7T|kw8HI)=mX-CHR>HgZE;Dh^Me?2X;AhCQ8W6mS4_b)la(?WB(1sI=-mVxfkTzf><_HU8D*1CI
m;yPHV!s)3Xt^nPz0o0v4#8=dEpTV*sLy{so4uto)1}4U{89g%!*nstl3Io(s7J(4Fi-UTUg~Bx_r{40Y5MzT0TMicN6!86b`{UL
;!lbadZ>rT8}reRq!UTrb%D{yS4qS5sAvg0h#;*cH**ydD<jpOdAf$~^)+HIDqJ>4!Ep&S05Q@QO7`@|miv9Wi7`VwQmBWl*z~<z
MUMr|otpyUY^3H@3pMVB+ssW`w&yIIi=e6AS4klE2f;U<JU@ZNYYvsdqD|E8l2@~o%z~5k?QRVXDWJMQwyUqvlwN;%W@49vQGs?N
G_k~l@{QY~-8-L#3c)%3d<}Sa5vl?Q$vK;C1siN7_S1q7+BrCmjXmG+;lKNWZvd*oFB!yWS<CNGr{lyVmzMiea<=(2vBWeZkS{jz
)u?oVztlbaYR;$0*nrnjLa~a#-jHDZYz+K0)e7HD_siCxZGi%L;&{rvk_?vaQ(@mh0vR@0s^C3c+G<iaj8sN_lJ-Tc$;}9Cbnl~1
T`5tasL4wG^onLuTSb-<Iqx?40|VghIFA;zUXFjc(<AAvBlwyE$h;|q>N7DecjL*I+YV>yUtM)snwwB%sKdZX+_?20(ZioehV~2$
ZR>_8(4#mn4EVIVuBmO%-tFvgovYXsdg>S&UP~z1dgzTs2v4~zaJbi38wX3wq~TiShJtr#CkNm{-0D3WLOY-{<TP;+*kPr_>7dR3
Z9H2m+jbxD?z&}%m?Zh6nNgZoc#=b#Q1uIn@}}eOo6zkkCp!W~@Jy&AHNYLq-5a5uR`YyjjUnG}N+Hqpu_Zt3#X2T9_yD;)iIPxZ
;YtMp@Io%I84q-$HbQLRnzK$mFfXX2Onu`9Y!ZnCM|b$D6^$!NeG5=I0c<Tu4@>fAD-7%mf2nAoO!EF<?@_5Zl3fGT7QYFSkHi+4
h%Qv6z<0`}*o}fgdz1`VkXe^c!<)~d02-K<gLK=@#T24_gOce(HO6W<(1w4r*u~t1M1+;`bA|06CHBEj^pD3-C8kOYfQ@lX#|}zp
0hw-9h8G^kF%}8z#DD50bpfplzoX<~46$Y^(^?K-iPL(A($<6wrhvuzd|=0$xRBV<Q@EfB(q71J@@U#7-BImft*MoA!Fx7@X4j?v
@}2~Q(oLIDTw*3d&vztz%aenxT%g9q!p!J{@C@3jN?4Hm76k9?z=hsq`%hPjgybWGCTa6jIwBZo8p*s@xj>G7gHz4>?HD@87qZz8
6<Tp&Qbci_1nqLH2}zY=O|POaMHLPH!@7YMw{JDoe)78rHvT-PllsTggD0D{7AlMn_`=K`>IV3FaC)zlnzZ*zyhTFdaTx>l-Wh;;
!KEZ!o@Wh=eMpL#j~3;*g+<F~{;ieOg;epd?M_1_82F}ho!bINBOu8o#$j`LXrlfpF8&m-yxv?7ETM3n^#`M+e~fkkb??eQzpL=d
)P;}oUXs)+>8W-cj%kg-DUlc1!ic3!%vmZ65Gd_B;o4dul?+4zEjD7OGr+M^E5t3lGFPL{aBwk0?N!t4wg%KUKDx8Q)XBIA|AX~S
M`-~DApOv?nW`G_K_T99e_f$%dkipG;3h%XDXe93n+A+Y-XB^(I@q4w58)Dl^#r5C2Ykd3vea-SGO?NHkLF*@Z2K)~ICX4!k5p6u
_E4~cD7DLbauT}mOt{+s_&;!$o$njk<>P5XxAM*_HQ;@tx))ETjhl7|hm&L<S-O*H3@v;I51_fvQymF!NQW=PHb1R8lO-Gvce^<w
1pQY}Jv`9b#bg}P>&ynaC^%hBfd`Hi#Jkw5ONaf3(;XL98IjXyGrun$m}Sv9QHkZWHTrSz3k<&2e28NwC2y_Q&xS9(AfGC-alPYX
4k0Ay&XlhJ6BnVCP6B%M=SDi}ZKqP3pW~Za-c7z*Pqnm*Jbg6D>Sv<@O7_!BHIv`>6fu)auTa$oPBtrm7$_auTG&e5Xnt*<u%%U-
-LXAs&)XQ6pIM9)q7YgzWM$KFW+E9$h@-=0D4r#XU#9H{Nq%lTsf}Kh9jeEYa>r!$V{aP&HtZUiqvu(+!zJ9P(|^8N5Do0+0L7Kp
tyN~4(=9h35;+CW^-#_|gjiWZ((|*N3fDOS#^wI_%$E7HpfU(syNiPf*S9d{0Q{9kEsV$TDC0bqsQ|V54u4%Wkj?Tv37MY2Dsc+~
0*_lV+Rxfk2rT=sh$}Bg?zTWApkuQ(j%F9iw%EfDx3O;YQrVJFH-{E`*s^mlSbABl9Bogn=?E-D80PZvB`;+qhXFRsA;NDCniWF^
;lWb>O)&UH5D1AkrHGm1oww=;R)j^n_o*y_WtOH$*Uz*-MZD-!weYB4HPR3N)`w^Jw1=?Q2)3*sG^Q(3qQ004-HU?Ipougvro44$
>-7<^BqR<>gFYBNgI6G172x-LMbHzkZBM)_&Z*F*ap&ZZWj_?Aba@Tq4n1(9>R%ztCI*CKcjtdb5OR~H^t6#~NxB3#paoU~h10Q}
Jq;%X>W-7E+HT0G3XP|P<B=T+H(lT+_qn_l*Lz_X!<y{%Tw_O&fwGl{yKGf4wAXbANlUhz$LNDwA9qG%Myb2MCYkFK^wG<Fz@<O>
G3Bs3p?LogB@9n4Y&*>Y$ebSmhAfrw%r3QDvd6VJ@=`rHuh*atA$e$l*Og&8og^14Ejsj`)6G?8Kd`ufi)#Y|IcEnQ*cgPFW>U6#
%t2}V44k+Sn2cM(DY*G<8NyZ)?T4`YxR8&DEp%G4PWWn^VLDxkY9-rFpNwcS<0Z483YdPI8WRe);7|a~#E5o;3^^Ot8<}im0R4ES
$8(lH(%BHxj70vy0q$82;W6n&a#<Z^1~sd*Q;zDuFU-v`R`PP<de|l1LF9?-!>L}*U`KdfqP1z`;zrbV8ok@Q4da!u3n%LqYHSfM
s(=<Fdc|`Xi|RC5Jd4-5K?->^Vap?dC%w1+7X|6J6Tq5U=l?rr*<yEe)b<qzTh>nT%1RpZUo7akZ@vH9F9NvYjW1(FIcDUi@j)Is
LlheyLW`U77zmr4--n^3?+4mGh3O`xF4Zn(UN-Sc?~M*nQ_G7#f+LWZ-#^g2^@s5?{)vwO55ct{^@~RhXLO#9S{np|>g;PWBsIk}
9#v|R%^@im?$hTI6StyE?scz!$q{#M1K!?qLjCNIAKDMQHcVZtx?^S)%wIi9aQs*B&lSf&Ior!LHK!zB(tWsH&T)_$S^cIkI7ntW
rZ$2?BktVV93F5nYXPHljA=DY-$GZ@LaaL}Fhb$)(5*8})J)J?d?r{YV|2KNu$wT0FgJ7uQDjIqZ~f`#R3I)TzP;5TcP6vcv3bR3
^EFN(lj;0;eI~15sdt}KG`ek{{Ay4wer4TtZ@Wvtuc{3*fTmd3_DZ$M_VuCKLm3=KwW|C3ynSZ-Fb1vJ2RlZZsvRR34-zV|I*;-w
yRL~bN&$TW98q)Z{}I*RgO~}IkZ4d4G+}?B+2gd*6Rbz$a)YAE#X)w>O9P%;t^mp56Et%kj%X-ZB*4=ESdzyGJ1XkmEH@hSA0^oS
dZpLLgT%=k+7W%&$A(geav(93lF19;Y&}hK52n#Qn1a=RgF;Y}=zrC0dfx4y{Bu<iSlad*>V<JUDt;M@uGfphBk`+>kq+U+5V4ha
zqLY@oS{y6xOE9-3h5>@rBt$*#6>sg)Pv4MB}mucOLhs-Ob!2*w@nq#hrz(Iqbm$<n_@)!#EGNejw6}A>%GOudmLq>=E#4pYv%i0
osIfs%zUW>CmJ%qaBBqvye~I@t4gbql(s>(H&QI?G#ECL-r}7mZ!w}m_Iwfy&0^B%8&t8L2H};HU!~Y|A~?hOy^uuP1;bPTo-=~`
P?Rc&5mE6_9zw=fZ>8m-3-VjeN6V^}4CH34IYl)1cN!~*4bH~;XpCb+nA(Z+=tlET`XC=M$`Q+0J_}X(pJ2je`Fqk8>p8?jJf(od
UljT|_dWfc_68=>MJ*mCa3!iD8%bqD?f0;a4IBYbw@Fji1}^<u%e@(slsh2eROv#f{VPrwL_vpmGqsdOmgp*e3@yxb&34(EN4OMX
D&57x%`f9u;jaa8a9N#*+k!osNyPwo<?_`mfe{~*s2YD_5y<EX;r3W3ikYUTO9@N)aB`mq19SCGi8BK~I~Bu3`w^Ou5GnBZ75Oh$
x)EtrJGT`7=aZ^{&``S)fR-iRR4lKrS}Ztw*j6V@T>YxmsNLV1adHPA|Lu#r%6T093mx?9cc0TN;0h;K<3YF39MiNL@e_qfKZ3b0
IIs)65`hG2rH=2rehlbF54pnX<U{+Us)WYl`O(h^l`Q;CK^zWznal(55hd?!>-^S^ia$IH($(q?|5L0Fh}9QE*wN&RPf@ptb4vht
d*)rILq<i;?Q=)Nb!xFHcWXYn`?{WwWhZS-!xbEGo+^#~2L#mPJL)jfp|!Zofwbp5ga3V)S|1mYhX*fjfOJe*@*URWsEoxd#+3sT
NP2qv9&eRdp2GJ%q>guA!*hBPEPtAc1zbzW51xZqID}rsAh9LYTWPEIbUUth`K(eS7Io>J*0t+s^5)4_m7r>~!jOPTW|q1!iyO0K
7^(%c)nNgm@h$L`9be{87`xt^b0PE-_-!??>^x#xYu`Zq7el-=pHSCZ?|=u!w2b{FtJ8aEG}*Yw5GAMpFBFCqtHT}Yik^(K>PbYZ
i@j}O>81FSz|0KLQH|))1l+-P(<bloQ*o4W0NwYA8nD_w0|QD%cvW7y@A+r#WO(H_vkQ9*WWTSpW#{$8A>6jF%dm`v531_qbe>K3
t0&SCo4puC-DJYGW43@mqI1_b!r;T?1aZKbke-$BwBdJ8Ua=WU&;WLFd~sG--Q|)W8%Sr4qvgrdR9?3yShxbg&xS1!a_TxZ=xW4M
vQK-M%s_%CIKJLH=fz+%EK)6fODS+Lpkd_a&`9~4^yLPeG7eNvu;1UDP12pd`FR}Exi@ON`rov$8aYF7OP+f2Ji~XMeG*H2JM<5i
Y|MGTyu|?5Su0xkb{k9ix4~*pk=avu$GZso)zj+cb*lbNh^F=o%9MpOTigEZKwi-<FWNFD0cD7Xp^(^!-U{$7)G+|a$D(vbXE|A3
aEiIz*OIT#TcR-v8fAlW_;1qbZq}!?)uOl61nH286rUX7OGCu(UvI2WhqIB(_t&_buwg`^A}t_HU==XHavf8T!0aa0x8FYpkDqEe
0rcE?{x@IFk*A&@`_4(Dsds*@$uXDhp$$TbPyJvjfMz@Xh!*j*=(q(18}%}(RqH;Rw3KqAbmvM-UBvivWbp}13u{eJag#Ioc?y!{
QCPzWM$(^5SZewcNZbXqkvx~}C>cv~;=iYpjeQv=59Lptjai;>8Zh|db?!*My01Z>4g2<;AyDiR=9HUtCbKHto+TP<cn38u_7xDj
yvE703GKe#h}4nh%auJ5fxKm8B%BObiR92r@v^|FiaMT)TOGYWjo&?`GU2(G+|qd$d8!U)RnYioszjxS=OFAJ4ifFH07hq0LKZJ|
Sq_;Q%_V{l9T7b|z(sL6L<*h-bv~oEZ}SC)S!T?r`iH@-2G(H}w@DzOR)^0a3~Zu+J!>k<16E690j}kZ@X*yht?9tzhASA)z8BN&
$HOv|l^c~j(lRK=R5vumlXQ{rBG%5Z+pnDB!6B7G%?=yJ9+>6)yOo(TWLEOVqMM7RYU^xa(6uGSM<T^N)^~)p!Z(5uMKxakj|`b&
>8Vl@9_|mGi`32j-af&YT$tN5+GjpQu02vSNP!i5mdd1OBrfmZL1gX`@W|;*^Q}p1g^tsufi6bn%-3|EUs(2`DPaY?5#f$?!3;bh
y&5$-Z{qn*c;4zhUU*=G{xU^%H@biH8XexP_^49@+$HrfR~rJU-dXcqmU8RivUjK@5#(!o6YW3}9iz;T=Y^s7vSd0x(rKTizo$)e
<#h97Vg6j>c9)|Z!f}WhXn!Si?VN-<1M`v}U%asQ%I&I+4VZ`Q`RT-~z6A@vUdU%s@T{AgmfBa)IngZVSwdl~<H0S3EB<&&0@|Tf
jOvFgB?RThM?EaZ9yk+ZtGY@ynn;$U|4z*Em8cjPj1Sun9Q9}Q=zVJG_tBayTtr1fs%)<7EQ#r{=q)1$SB`)Vg~Vd010S-)M(Fyg
i@ylhazOxg>W6fdiBNF5tBS%)`LoeYG<ew550aHvQ($tDNid5T!9r_dP(VfR14H0X8-A3as<TQ?9qoO9sIQyn2{sQ~<=*g^W)7>U
;&6S|2d$$^cw~Iu(PpjK;M#;a?ur@%!Ks{U?Ov3jJTALV^+uM(lkeYu5&QxU0VU%e8y(IXmD?(|TSyiMJkv;eKp5};Di>(a1F6DQ
%Pp#HstmGzXX->;{+NFY%BdcWCTiJVRl$Z>3j5T%dQ`AJKASJyJ=I$ht`BK!5ue}y^dQ@CB(*bZN;Q^QnY9#|pp_(~A3$z@Db;L!
1W)DR<KQ*ZW$HgIY*`~X`M7-VP?MW-m=kv<=pyCY5vwc)UFg0W$-B58!(y|Brs=v{MLo)4(W(eyw`h$E7wjkI3#@uB=z=)9rO@Ve
PE;Pr!nhUK*|%~k3s%kGYUuWFM2ry)+&NK_yX2PF|G{<qHbGi-%3r`b*fYbLo))_=CP#Dm@XU%ucuziN!8TSCXKY#~3>oo-VNFhG
sQI4Lvj4(dg||E4bBwm8zT=MHyqkQ~f5DJX!Aw;Q#ek+*Kz5e}g};LK9itkT#|TYpLQ|M+aR*GvMBS*6Xaf4Ay)|Y9$e8{-XT+7A
1Gg+=&ct}r5JNyQ2iMyK_oiXO1;KV?Ak74@MvfY>b*sx_<HHG0mq6>UmB`FVVMRlb2BQmry|vdV9Da_ZJdGe~y?q9_xRJZWqaGda
(8xj++!77A)k9N^b1Ey|x-YtmV`bNzDNh}02bBeJJ|-Tm^7yxe{AKs-LC&u+pxgNx;7h}-5<3=o>E676-${|JyN5)Jw4DNL*$+gD
m@=7Gl<LzcaOtN4(OvdQA&^^jPCFF_j)*o4#1Je5XKvBA+XXRxYxTIhjj}i*KL{BTJY*wg2QM|v#o7~MDA}qmL>C-g&Q(>+rTn*K
hNp;LpxJoVUArRQrZd=(Ro!!KpkNn70hw7<j{Hmk!_z-8RIqjOfX=EmcQ@%Sz|QSYHq;omrBt2fib@=Mb4RVhi$4pE4yNJ1O$MjD
h3>EA|F<VIaMd*&!QA1xp#b#?0w0<pSSG>ggva0|jALfcaI<=hrm-NIE44Z2Gvlg91nI|-xTL%%q{c18#m~9k!qQ39UIaG9zPY%F
@ir>67dKs#?8y*HGUHAMQKSdUpy|t8^5$IqHa0+7uKY_^gXs|>7Zx>HI|b6^KuzhdN{1#_2A!D?Bda0^Q}gb@Nhh~Ypg<C9tD+|H
q;<e4U);&h)JcN=T4<G$#&02uyGvF7()h!}isTd3dR1Y~8xUbkFpr9r@9<q@#j)2td=e=TNimi%Pi#u)y?A`S_Zf6{2$)mmj8L$e
!B4Vh^h1||>Uwe2-e_Qs_TFjQU!ULp=M%Vi%Bj#wg=2{;S+rpsBSg{%x}yTDBhQ&Ksm;9iH<x=Lqq?OIfunDe@c96KGZ`kf+2LeL
t~U7ZhX)6>+9d9BPmC*6a{Q27=oLFPjX_b2)d;D-gJ2Cbqs&~;{?Z!6+FXCvQ2$jqbjMQa6+D}~JYEr8_}L8QEiKS`PV}*Rziv<x
Mrlm#WVjz;Ukwo4^0nF&<5q^P(izg6JJA})RPGf=TY(3A+KOy$RT0b^IcMgfmXOd&QAB61ZuI18d~2`MPYIhR+OBraOq-|cv8+>w
XHL)B(e)91*@8!P64Z?Yehs>JV+d9*9-y^^Q~-{|fWDEa-)z~uEJ0*JTT&7;uq&rvX8v9i@@&R_6sJ#T4qP~3r<}lUHj=8fUm`!1
Z+44nbg+CwA9h+eAFoJ0-}ualA%7Np@^!jC0{@%C?jh5Wkg#IX6;>*NH6jOMPt+el7yMOq9MNXopm?K#X5<K%m7N~E_Qec_$#wpJ
kNDT$?wB2-=Bz!;guP4RuwNhXrHOWW%~|o*0mTBJX{wBZ!D1Qdq03Wbt;utV-XPcA!76(9`^Wj4m&t)mx~|B%(Wgv#al!FDgV)$;
rlq-UtM(HCPFx3sil?heyWwcE6w7mbe6|yWQo9v!wglSbXb0@5Y%FZ!OUgYs5XT&Qh&tfIOhkyS2XV3$*QL>|3v)HcNN}PYU7aa~
Uzdr40J<f=NH~8snVCTeN^;}dBw&z03o#{2wWNJ)_Fz4npEkqcc?ROMta4&gH)*FwF12&WuVy3`qBAV49#7qRx|5a7YhW5lo8S5t
`W9B-l_G8Q_BfH4iWz^#3hoN*1OHMLLi}bc;XhSekmAeUB1XAk7al<#8k9=+-Ss%xz$ox69yvoR_N3!ES$aQA?DLJ`&E?$*f8Y0=
nH&l%gEX-j2()b4NOvUTcIgPvpVGo)Qbwcw+;7fm!kZB$&5Xc`xPmi%Og@XBhWNx&!T0zB0s;6yGI?qpVIynV+yroSE$-7FNE~sD
(o-~lh&Ds^?&?wEKp<C1(QGO);useQsFMkSyKDQxaX;LsbhAJ*KaX~1sLH2LF0Ji=F200l$eMX9j;br1{eodu#E5Xou0+c}1GpFT
pgBV*?-s7T;}jK?RQI*W%yQhk)7{hWZ68nDBRTwV%#|~rVwk*h6QX&cP#XEP%ab4UDtFz8<_dn?i9;hocbUrI>*WW(;Ro}{>&KVg
REX2Q3jkYd$$J=r+KWu6OLUHB>~)rCyM4xA`p`<`mz)H+@t+?$)ATCPerY!jn(<e8OeccJiNb}$(Rht@b+Lsg2mLfM{989g(h+i9
hk(opZtv*u1)J)vkM;sLlnq$vapiRbazhkwfmU~8W!C{;K2`$&fZ8`)7o0pmYVK{-bk8=qqHS@<=dZn(9+>YZcGcj=adW1Q#j(_n
i;TSbn=Z98gg&&R*zmL21AbSo<I+ySf!46h27G+@L>QAD^CR0dH_>ra-4%zQ?Ac($tQH0$S~g{SrLZUHb{HV=Pr_E?_~EUjHT(8b
Xt>4U&<20cc)K<P!+3VhWiTF05$ywcRMUdb(r|47JRcMj>5CRr)QwBjLj1Joo+sWPBoV<tddL?!?3%$11-;!h=MIv9=az46gUqo@
d}=Z!g6L~J(#fxJMrR02`{6nG<yK{LkY(>pd9$Dv2BWlQMLuhK<)(;)F@05kbvXwPKwSP?Wj)?@pH1m(-nNM7QQO*|O3H^m?%$HJ
JcVy(=l<F09sGpFi|#ZrYtd($VsAE~y*4<!>gzjoUQBMBTqEDP_xYkDhaE*OmCDQat*2i>?TE_;3YsS-)I7A7%^hSNN2<v~UowZm
#a%T4Q=h_4O!0r#qY-S6nORIu8Y=|~(k8EI$&sYr%wi+=PCy1<^BEz^=t*)LHY5?82497mtRXIfccXaNdW(!fVusY>IwT<#JXBoX
G3Mo=lz&y&1^t8EC516<5IcAMWT&79xW_IihAwX|_y#GHuF_`EDia50Yz_=2q^$ETR2W?fU5HPiLy7`JvkWs>5fHxQmK1LOH~4Au
H`v)qYG1O@<*8L|wegm94A_PwSdBVEwLUu*y+6Z$SUln}v{8zf!So~9cTihGeau9^)fwcEAACjQ7fg{HpNx*7rDsA%DdOx@gmc8Y
1;76C$N~x5NGRV~A1;@HwEEcLs<9JKl)=m79aK%c!aM*-#LNzut5c%1FBqw2fNp717@-I?4~U0MFa`3z0qGEz-B<L8&voVH#?`Qt
sl;UfMtU>SGzdHgF64+bwxCqkPnlIexjy(9D9oi^ZupllWbh6baRKShu0o#~2fn5KR)oXeyIZc2uss?=`rewIdK6ST_p2TlYL8N7
(EJo05;RdmAeKwPmoEN&V11_mca+m7@Cz=L3_VWN{R|40#`m>LGbn9O*{=5!Bl(cD#I5Sj#Y5LG_f8bi)~ZX;Aux{u;>E!ZhQ*DN
2L-x2ehG~tjEw|}r!tcp<(Z}3Gk;s6#<QAwv>6EtwPux7(G$<IVa>*7$v-L7VX^i}EVF9T6(y9nfz*p*wkg6izlaAWUxss}BQcuW
)w_(GyC()53{gwJ3_=A$rN``azwy_6*aq<D(_cO%C<JCJn&l2Pf5&QLoW4_xnCtK2r_2l1>niZDu(&xiL)2D|z0qQgYcXO+r=L+K
>y%4cBJ(CB)Fa9kn?_x<jY~wgz&%XzEtUMwyuQ{MJHgpOoCp>=FI5<s9^`UcB>C)T9H#Nc;R%+&Z8<S>PcS3>)yFm&h$@K8@!*Qn
ENRmYsK-QJ4EDjppNQvu`H&VSlXv{CiVzV=B55_&98Nx@++W+x9@8w$#_$u;HDwBJWLEqsoAua>n_rVet5hrXW!_%@B(d58tqqkc
4R{4(E}}M#(y+~K?A3}VGxyXzc1Lo`7#o%b)>&$^(eLM46U@B36G`Y5OwhkoLR1=MD2Y&bi3V7~Bs5JhvFiRAQ60VECp(57J-cXx
Dlx(u@ksfHSRXS_QsT)4Gq9a02zlR3*6X4fpb!AST!3sZ$b59F2aR}4cycKJgz+vL&C5pvEn!$&gQSkhWIK02E8xBL38R&HpzEre
*_+~Z9GC~{K41Al6FL@QDJRe{7;Z%a@@VtpMEVGmP!M~ISZxxs0i?zOuh}zUk^XZ^fHA3bx20?)vmXz_a5lz>uF3`JDbUWfo>R5+
hjMen)r@f_hbZO^@w%q*RZO{ZH%-6u;PkL6Gjg2UJhDQQ$UG~9$oZoB1`^YI38`5w$w$kA@K;+Lor#ZZ?_(p)au*2VN55Cn65oN*
j}WkRqv`RA=@vRS$0X@7>%E=Tg|PFoHk|zv5$Nb;+HinnLU|i<q{&`}66*x1>{mG^Qge@zltu%Ki=7<)cb3D--mXc%LK?%b1$cAs
H)r6FowIa9<1M~fnq9c-cO(|Fp${A*S{EB@N3LCNod_%XYE-1JE^$1=OMr_h`jzCim8^!&t+8=h1$|D7F+!V02`4e4jbr<jY4lyM
uY&5VH-t1y9RLN-y<R~G_?GCAZdqO$VmNjXdDScnDjd_4jo>%-wcQB5`_b_Zt!UpQ#Bzb0j+SExrOWBk1id3-9vz*K)vP`8Gag~>
Wmx^*DoM|g(S4WykX~3N?cJFDc{>h<q93Ki(^d12cVDdpqa<q@@-iqTap78$E>PA72(Rl`g&4jRu%UAKx9i~8B5-KD+$a8u&4FKv
V4z2?LYc6RFo&J(o1}TLnoe9Ox$<|CkgG_smlm2|hEaav-v&(~j@xt?91$0C1L8VfByNk*J7dyoZA{Ip9f!>eFxRQUWeEP0$dlkA
$Wvrzq6^0y0|RJB<EXU~Ke)apuIhIYg+3wiFM^q5a&)IAlhM3K9PmNr>biPDaOI`6*q~Sp>UzI4PzRCv|Nl`U<5|GXfU#p@MzZuT
-MrDV!FW(kn%HceHr~Mm%5_S6Dj6Fg&leYdCZG_N01m=3M9qX9WTi)xarj_A{{gA?(H~pzm)k-X`~m0?E?P9kA%$&WUEnbd5j$O3
ih$gQLkUf}Qcl0rLO`9RZV4>EsDnZtlqxSA&^DM4$NSr-O2r7%)38XUZ-tpZOW)Gpi=R`Rkg#eiILU?&wiZOWd}wN1Srvls>RG=C
_jsEdWpS()ey#Y#!6a^yvs1V=ljYs{!74z-TAN-Zi1+UcQWQcp0u(S-D$Uu;*#>1B-5#T1%%<-~5R)Lfx65-Ef3h5y@`Z-t{gzjt
l_kO8;)*i>exj}AKSHla2j9eZg@%GNknA>v!rk;UlDRs0uc7=VmSb7BNy+D&6yQTEEPBNey3mGiIc$}7*Z?o+ftZ$`t60U8yV9xS
+sNbQhi#)}Ohu!*K?TQovnm<8Bb0KQ9!u9xs)_L{si)9lcoe=KkT-CVq7B%*UGBB~(`r_Z8azN@*wS<mDq7*fo?%q-TdZXoH%1Qe
dOIeYV_Sp!<xRT4BG9@capOoIGpkcD(AHf|4~)qG^5hXK*$vHV&9rdrlq<&aC|{2jy*ko&AmtHSwwlnsRZmH-!@%2+*?wVZKdr8u
M{{z->gYYVW=>E+S``c>w~Q7q5h3g4c@syieQTL<WklKiWbA!lXKNbVQL*nI{BGWV&Dey0npIrfgarSKjdvYTh3BBgXc8DH=rL43
E5BE*rksnQkS;ZEd9*&~n0`!eoJJJ}rvDlyt;h&+3YvLC;tL}0S*h?+J$LyPo)g)k5<p3FOrJ~U$nVchlX@f>{NWW;DTG?GhCi_-
nL~zOtW+-#*+_Y<L&f#!`JFCX={JYceS|Qn=d=)VwIm_V9IJ~EG%||%RdpM+-<+W!&Xr3Y?EQy<3@wJyKbwS<Kk1U!is)EAL)I}8
CDmPs00000E1_jlv0rC#00Fau0-DSo$S;6yvBYQl0ssI200dcD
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
    if len(wanted)!=len(bases) or len(bases)!=69:raise ArithmeticError()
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
    if not (len(excluded)==27 and excluded<=set(survivors)):raise ArithmeticError()
    # The other three exclusions are proved by the interval run (two arms).
    interval_cases={3446,4185,4532}
    if not interval_cases<=set(survivors)-excluded:raise ArithmeticError()
    excluded.update(interval_cases)
    bases=[parents(trees(13)[i]) for i in survivors if i not in excluded]
    left=[covered.screen(i,parents(trees(13)[i])) for i in survivors if i not in excluded]
    if sum(map(len,left))!=227 or not all(left):raise ArithmeticError("new complete exclusion")
    print("With the interval run and the 99-shape hypothesis,",sum(map(len,left)),"choices before old mark filters.")
    size,queries=check_relations(bases)
    print("With the interval run and the 99-tree input, at most",size,"tree types. At least 8 unique blockers including a run of 3, at most 32 assignments.",queries,"shape checks.")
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



if __name__=='__main__' and supplement:
    new_results()
    section_proof()
    radial_proof()
    check_half_turn_witness()
    panels=half_turn_proof()
    print("Half-turn cover:",sum(v[0] for v in panels),"tests. The minimum with nontrivial rotational symmetry is 15.")

    print("All supplementary checks passed.")
elif __name__=='__main__':
    print(json.dumps({"interval":["13","14"]}))
