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

import json

def unpack18(data):
    # Only compressed data is stored. The proof checks use the decoded integers.
    return lzma.decompress(base64.b85decode(''.join(data.split())),memlimit=67200000)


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
        import base64,struct
        buf=unpack18(encoded)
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
        import base64,json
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
        proofs=json.loads(unpack18(code))
        # Reuse only subdivision and test choices. Rebuild all inequalities,
        # including the common ancestor distances, for the destination tree.
        targets={(9641,10):[(7389,10,1),(8933,10,1)],
                 (9016,9):[(9009,10,1),(9016,10,1),(9020,9,1)],
                 (4764,8):[(4763,8,10)],(10805,8):[(11806,8,4)],
                 (12484,7):[(12483,7,9)]}
        again=[[*t,*row[3:]] for row in proofs for t in targets.get(tuple(row[:2]),())]
        need(len(proofs)==43 and len(again)==8)
        proofs.extend(again)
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
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T=K3>6{apYp;LKt>Ya9kZnlPnAX%H#ub<0L^NdiGhFLQ6%!i#2vkjw!($&x!~?V)Rm0+KJ~
Z7w@TpK$f~Odq7FF`Nt8YM(BMF~Q~|j%4?uMxS;Hg4d-_w1}mTcw^%dvusBAz@`%e1_bS#BJ<jxHVHs#V^Q+Ecn*Qhx&e_g!?Z0r
;_1TKVt#PDP09Ni?EzVRVaE%?NGMMk^>w3>C|PVjJ}J{6)VF)bHW{TsEX=5!;TnGe>B0H-E}5-0Jx|NeQKG(Z&?fXQls(yD8YsG5
DTI}vQk}r-f~j9Hm5nvKgiNv*!Z)&Bysj58O^Sx^VC{f<PWDBU>R?zkG>CPZHfTNyk;giIf0hYQPkPrB(Q4>Z4PN;-&%5bhhE;5V
|J=6SC&lybb6&-cJ%f;aJ9xzY6TRa_QfWKRsmIIk+%>o~>h*6xykP0O)_r^r7Ae?4sDitq_$Uv6(rs+STb?_u@RguR$Y)LxHOE&4
ODgUkWr$H0m%=)}#imK}Wh(q%ev+0(V#-nQ`^*0L^nME7gcD7i5>V4F4T1{Azmjy>IY&prQ;W2_P{+DESYaC+-rsCaXO}3x|88Pk
LL3BF&ixMKp@U`7{|+$rQWnA!`_TUvCtdB|J|vuI<m{d5M`ilo+cHQ|9h~t>(n~+6YeU2std=;$D)X-giDR(8MglY9-coyC_0Q#f
?OFS^dl&kYs^MgYv}op%ZcXo3fW2gF5+u|wDe$^>v#}uNvtSjcI-?{z<uSB62ofpZO^v<OASNcF)@t<E;lH+s7psnmkW`9I0@5>r
*HQ)V_fMrZx@;yA-a*5Fz(h@16_gbkcf4?ZAi=QA_eN-4MwHPalcrAnnSZZX(yn0gK#F!K`1FcU{=(l$!o_fsPne-YNIPn@U)i&>
<*HVvNcq16QZtbvsr|ytCY#aLT?L(mmB?s#L}K4X`Jwhq_~dc`hKQ&pnaNQ68xV1(G6NF+^Nwdr-rq=HxPRQ2gnq%A&GO+yRe)0Z
!NS#Yg<#daR;FUssVquY2#~i{W=X#wB)#0-f8xNN;1V?uq9ocQ`zo4mv6G@;hSM5r?R}4#!t2*PgHSK48DHzB=>|ro<{?7GBpX#|
-OSJ*Zd{eRLvSz3Zs7WOu5EvW+&Us~;D<KnHe{6+_phbT2!XuzZBUaeoc&kk%+$d;qzu9QmGFN30UJGG?dU%8B^pL>Frhm_{Nscr
P|Pw<Hi``Aj@zaJwq~#>RKQD}%o88Tpkae@tVMBX5bS_DPlp4I{XI2XctgFlnidM;bVu481jz^K{5az8mpxAnCBzPF_O^+Ts*cDm
aK80<K`fM0d}y3|!1vE5KincVRNHe`Ogo|*Ql+Em_(hbq^yMgaWFU!hPC1~U3g?qCuxey=C|;|);mS?D;}#(yx)|Vqhm&OfQL;lJ
<8tTrmio(0p;4FpdpRe|Gn74L@;Jv4H#!Yg<^i-fXp;!A5gu-ny6t5}X%=N6CL7Vn_!IB#++dcR(qp2^VIiIm<QMdhtB(u4-N!?L
hpc^P=H)b@zu$aTr|XM2-=H4~69nvb|6^pT>`+NRP%eO-3%k{+jqKp_Xf=f;iEGzv!uo+a!;h@dn0mpvT?{4%No~w2Gi~C@-W4(F
HT?*4uBXJRI+!0$xt#94Jf`4k@Lnev2Zo@`_#OMvdm32n=5Sof5U_(C(VzaDQZW~o$0k8!Z8hi<%o?M2ffCoNK#{%mqDRRvY5L{I
Hokn!1BP5LiiBi6Beb+;F&2irs$p?7#tR|Vz_&^7O(Ib6fu3Rt+3hV|No)pcD9<&VE3d~nZXC?94nQ7u816gL{ej%YgCRd0Vt&ma
;QbC4Q4>b!S1Xk_$xGOE$cxp%;9DoO#FH>gux*8Z(ksYONNxH1Z5~{lQ6UEy`hAr`Ku7%v@fhUk6oP{EFsI*(BEV&F^NyM~5sCVI
pPqeWP1D#E6hcq1hQdLdK*#WTcmHB_h}h(%qOZnbhzxX%k!i2_c)GseK|1|GdBlVCrm%*3s+)3uM{R#acAfEq)aHz-z~1IHB9K(R
lTh{zS9RHQ2o28mRS&#fr3_1c@|0raAa3K#^OVsm@)%97kPhUbNv`&L?okA*Avx4i&SD04Odu-2cSsbcY9w}^+eX(<K~E$rkO$>8
MoSi$p;s34jS<QVcCo2eWY)Z!Q*e*i(oCqjc(_&d=wKY6R03R40_aaF)8j0LkOxJLS+s&1vI^WffW;YSyA&5!vE^$`r9nUBMjDK-
O&Dp`OFk)!n9+(0Y&$P6d{lsRImdXX(w1cI$UL9+%27`g;dA?^2{9bOrX3fl-iSmA6UlQ``k8;!IoD!gG7cgaKs*msu)gHBCh^j%
A=HH)h{rK}sQ&4C?X)X`f5+3rW~dGWN@LaEM1p=+%n4yz!tLGv?vX}d%6f#3@uNPuMnwX`wUCju>lw+!{T$}}wu(WUk&C<IU%G17
0WyQik?~ws-_zf(7y~`^u?XPfqV}VC<(u7jtcp8oAN@mrbbJ)sAi-P|fntdbj7)2?ucR*!aA6*YOlSPyRrCpwd^c1L#zKFJ0}qyd
66u8HK`t8K!i4)3WDq16MPio86+ndw&$g~KxUkx)eYDSN&X6>pkUyORYGouilIP~KWch;S&c=mEWT$<uTKU_B-GZn_Uqui5)kJvE
pL|kYnw@<^w=LowN|LRZ-ZRHT<ZjF0Qtm3aMS}_vlBq#?A|HH+T5CO^dz5Zta}DN-DXHjEojd0*g4>`BG13UQQw44mqj>xQv7znY
%ogrClWWXA%G-Sh)<YJO;%u1`LgB7hEIq9Qj#JYaH@ti}8r|f3<cb$K-`jD*g~gj3N?sx0czhF3lr)uaYYa@egi=P!jCiR+Yn&eX
P_eZYFMlyP=|&nNn3{g@c%I(~fH4;}iehi1nD1?P%npNxE_8T>j69teB#1;AdV7cr;KWx`2gia~j_6|rdU^=cIxr}akhH(0bY{j7
NJO({_H*Bxu%OL3ypCmZ_77Oj&R#Qu7%;XQ&$I(5CxSASJ#QmUJu<#9KTfITJGCAgRXuzqe`?5(6&>0VyWEl%i!9!wqAE*8&f0ew
Lp+JO3rm+LZbb2|H}3-feQY}XatP{pQ@8^@jA?ZjYEy$nrBmyNOUz{*HEMgJMIw{;Vr|Kk!ZAehUAK3vo{OBE6OaOq>Dx#mn@ZrJ
%8h)RCS>Vo$GYWq`AFnEMpoYimXOa9{UQ<d!s~~V|8-E*)Fb^R2>eE_Q#$w0Ex&ZPWWiz#;s$prX@_h}*#rI>*MEcqGbs<68*IIm
=$j6=-`G)3)lY^olhO=*6pDPh*#7Ysr{s{?^P;LqVD>1AAg`pno_N$9DV9k$dx)n`EQDy2-JWb-V*?vJI0T%JzDN<5MQ`iiGYq<3
S=_Vauz7E{9rJfcL9G*E4YUUd7l~bkZvS#`<Am9;V(-_9V=3&O?ei@8|A@nJ%Y0<1jm}sXSai67WbU5wT719OXOW*^4)rTJ(NBsT
fe`UTQ(ePm4Xe0luar00Gp+NjIV_fZns-M_Ie)kZQUJMZMgp2=rZ}Jp9)r<vei&<3cToT^bub|JRE2o!_OI2UN6Y0zQD7{Z@d%Yj
I&JWpHc3vpt#UM)2G17;ZwA!n-9BDV+8Ci)ni}A+&pzvT>GJ3lxL;pP*9@h7G|XGw3-n8>s>5^2<pXD4UPwzzre75;YgNyqFyq2F
xSb<9MA5m*AWUm-8^J6Y+maZ0g~jSY)=4l<s}_arJ!IMr>jX``*mF+f*v0OJroP9zHL}IrLIlO(QBuIn1VA{4nSsO9;sIlf^5Q;B
o^Kx93}_+@XDuPTRek7;!1%j&W}tpmiA~NA#?b_04+_m6yCpj=D-%r4h&6&41<;^gz<JEasw*Nd|K6u+S6%FCPnllE`VkR{J|?f5
q6)`azBO8HPAbxLT=utmigDux1K)U9Nd+ar4uCYz$Qy(6K~RtqaF8U2<!ziRWk6T4s*32X=W$Aick(Vj%b3hhyktFT?sgfVSPTP5
BHp?hc^5kIEEOE1jHDkAq>$Yp8kbrA7p7(KG6w9jNl~*-7=ebPSqf`v<+%Tha!2r%5&DIEG4z9fFEQ8P_7*AV@+~)Kr%*!HBsx%=
mN!-xTWqTal{Zws?Kap|=3p2u55PRE)%J!u7+5!&&67ilL5C*4&oO00kT7Jn!0W|krS554kiU+3OM6x}Z3jFFf$|iUDrP_M*|KRo
2QJ>zHy2xK0wF`9!6XM0sfM161CC9o$6%qHotEBTFHLkPDMXjuT&B&-G62ggz(zrWtD+)#19bMXhgJ^)tDVwgV11+#V1$Wl()w@#
jBhZmPZZmb7){NX2S66a=gVF*gJsq1&7)X}BXxmm*uQ2O4Mv9+q5Wm|ad7s7fDG8%J<GVC=ws>;9RV1#E3r<C%ZUI@OAg1*yALK=
30cNZ;0*@;8CU`33C>k;$w@46vh_u^=qN?jyb;n;KB*zE3tM^1nkOZ7U}<S26gZ!lh{Yx_5ZWyVehz)qBY63%vc3QWeRD`R$OSAK
eCQj+#Oi-j-Arq)m?;&%V0q208Saxk^5kF3dA_CNHkgQPZn7{|*oB2DQ+%KWshXaQk%T2P7Ukg!^8+bz+RBO2_=*@6yFM34d!r{i
T8kX)NNGAM`aU3rtee7Yvp?%2R{yLKZG1Eqans??UzRtF<B@s7(43}BDc8MR6#*dczA4h1&AA4rLG%m?27x&9`bBHg%iJ*o90StD
9;p$~3M^!E^IXX8A;OTTV{{X0R2?r-LSDcm^X(^@vMWTftKz;RzZR>-nEp}(Fe~0-3a<KIgIegvZK7$plUq@~+;NMRh0ei}-slL6
pRzG>jzqx(7_Q7XZj<k$K+r~V_$2VmaX1nK@4S;Z$%$@eje9}ecT^!5u(Em-TU*6xH8xZ<j)g(1SwJqqL=VwV*kq$Hq%ik~;Xg$i
4!(MCX0hyZv@4@f5UGn_W_uv2g&T*2F@mOi*f41+JjqKeaZH5)>=<v3AH<^dB}X$HtJJuZADR7Nrl7-&#79ojp7wUA{+CH12Mf?=
3Dz2>;VCuWNZjSq6_`7o7OP6nx5$=rDwUK0r<-!5?Cvhq0$jD%cMr7r3$Z2T+N1Ag;}HvSs%BI@-L-CKyqvb@3_1DOZ$DQ#S04}e
#GSlV)jfEUug*G3e3O-%MuRQ^BJ>bxH{srErVN`9dH9MBpK2B4QRd<t5kE_lexqsTnRq$(0WYsd)1&D}ln)k0Mxh%_8^Oz*fTIvU
w)J425Wmp}noy&%Q;YVyZTN8}c;vbK&KUft1tt(5SjM|}oy$^+tl**lexoqTisgq)Di&FQ(^z~y+XsK}4fIU7-HYNwlpcvF4<Pyx
I@-tK(hrBdmKPpL4|cHmA=>mVV9RC&FOy=D<hX?JY$uRs_K@TFFUUosLtp^eF9+r>7<5tv0lmmny5w0_`w3OXLMh(rqMnP&v^K&$
RD&FhSn_!1^CLduLnczW7053np<Fy(!C8{}5j9$#MN=nyDbi_eE1;G9|4zK!@2-f`PxrbZ%!qO}&aRWhei%4xb!(T{Te)1_%#GjK
N^nDWzklQ;%PzZxqJrIrVUibNiybO@ZfTT);?Qt<J!i2_ZlumYGIRy;=$A$s7(S8Cgl<AzHBWIb+l_R}tyzj-@>jfB(LX+o2M{Nz
TZvHwnPvJVtI%k3hMR3G`i2O&uuh6)YKuT4>kn!4R#3|*xUhx`J#xB{L{OcYlfRp@0pF#T+-XlYo4#8JjtA1^M(ZC15om-v;b(v<
xzCW6^hH4lI}+<S*!GIIV$8jlO9S@^?0e3OLKxX2EGCCeJWnae5`tYi5`iCECg2|E>gi>lBh*meD$39)JhBYp9pm#nItpYe6B-}#
UXnR8br`8`qrkh(GOW*=u0+D0z00Tl{q+H)Z<~1^Fg^2MnZODO4=Q&b{w0e^ov~r!vLZ@>*(mjPG!Yxrfb?QXy;@m><sriALu3A0
ih?%_ZyU-b&!f@c1Cc)*?-KgfIY7p~P|;vb^lk=mY2(_FOpu!w?m?X8raNF1O=h;40fJ15TLPOx-vAJsm6LY|!Uuc(V_;*fs>N8O
&c!6XXMC74B{j@dkTRzYUftd5u_MnYDjd~1Mh1jol2zH2nD+g1n<KvCKf=_&n!+WY_eVVE%K`X3BV4d-n5zRy@;!q+nVLNNZv?qZ
?ab*{GijL}d7T=eF7pLuE|FTn#FxyV!XN@=bBrs6OU8$Th_0B3big!-?GWGk2f?2>VkwsmRIHpn^o2bQHES0H`+Jm&t8`8>VER9c
HAzn9wNqJl%H#XNTCt%e8-V4$D$&uIZ`;mEp~~AFNN!mb${^9DOyrsoaBjnYu})T*GJQ_^7lmEOuTr3hpY_fk7%>hD&vsXNu@2@q
YXW?_xI^}8vHptY=gxUJW9DF+dk)#AN6WfezI?)EIFdIJdxE!FHa@4RsITndq7ootE~>Hu+&q!%x90F@S@B0z!vwKYZ}!_&skwQG
34hk%<@5$lJnxcuv0GRQ2-pC0wdCOa<7p_p15aT^fL_3M5QMAFt(F4(!@{3-m@y+!TP6tAu*Cb^qQrYc>mq;w7uxb}c5QekL3?sv
JRt1BAZ^>erL5Phw-*L3ilCUHm10{_sWB{#fV-;e4!NLi0yBp>a@YADW2rqK^b9DpCPjNqJqldYrkp9h3j+!jGA)QRM9Xa?wW5}C
^T+Fr2VOng*_Be0*T|9DY?Q*Bx_6tGz(h%K%v3kd#^y;N065CmlM(9f3WBIt6L6yIdmMTL3VzkOxIDfBPw;p}us%Nq7BxNMUW3Il
YNp!cuR;{<Da1ac#9qX+bb-y=6&@kjOa`;Jk@((9!rx=>N7ea?+4cLJ;xg@jS@v6O?)uj;!Ni%vV|oA8AO`}OMQ9qN0Pt*llPQw}
9jz9p%^Y&4R&NF)#-P%()tTD@6%`eYX*VGAMphxdFH20WHGD31@hoc^q4})Q?5@-<mW~^~j<;iQ*uG*<o3^0S$m%Erd22JxJq_Cf
F2W?7uuUQ>8h~bRGP>e|a`(iYmPm&`gOmLv*Y)z~GuocUQw*)1Q#$syUi-B0#K7(JLG8e_UZ}q4iy1?L0ef|X@mB0(*>i15!y7^b
0Oc{b7?hq;{$lQnBPOCdZL*p{dkF#-FcGohBM*C<yhH`rVP;v|EIJ@Pa+0cn+$BJVZFJ4|2Q){)ON2=-mo2dYjmNn7{Zn?dTYX?L
W_`U^5~$0nMqdu#Je6iveKJPk8wmB%3P|0^>^-Rsci-}gi))=*|7Ui21tgD85y?G1rH7A4*ng3HKyPwlB`xn{Mv17p6Yj(3&3F%j
>g;E==9)OSUHcODbE$x1%M@E(aWu)`uwOSKiS;TSxyqw6A&n#P76YJ}nu%NSl3A^ME?W<FE>*7v7`1~<wzex_`1(Zh;(*ok%kb&)
lvRTI#~%h!hrb}*E8{4bg6l!Hr*UIsPJyw=&imrD@!n_qns$|#<tLD|uaI(oDFodMW+t$)W&U{9e3rg_R30$FfpSZbaY<$D%-QxW
=M)vqlh%If!GP915Qqk)?m-Jwa495=xX-eS=r1dz3rJu(I;Y+P8ZhT+0oyx?{xSdq5gfl6leGu79XE#FI2sJVc8zGC3<ha&VMD#-
H}+Yv6I-n*jK^wjE-0>U#xfB{7ViPzd?Tvb?g(%_td#TyHsZv^P6`HpYt7fKv%B96bzT3d2Y`~M510ljNbYBCjGhl~ht|_VE8VW>
di9b!y#IKlVX!&*`8KEtyA!M}-i*S|C9AFPOdqkZtPzgzhX{mWvy%h``gcx8k|?umG$csU3g47njMx_O{viMa$=F|o#tm{!Zn;(A
%TjL(<ZruCa#9`uh7qVCUTr>o5Lu?30Im4HxUgZu&pSyw$3q>&l|Yi_&45H7fykRfYCi#p2j-DUQtfWZq;8MviqV10@IW3lSHn*Z
k|tIu{uC$1&bWsh;*<$^rwU-j6WL%_RUv#BYpTixvRBh>>>;jO?qTdJ2z_4Ih@vCWCF(mV-_&gcOS08JoIPw|WEuCmTc6qK@c`im
yqUuCd-24j0*G+qRFb%%k5cQK<dkJ{&f<S)ysMX(N-u1k>Wip|MfE{fw@iPjk>VSNb7g<}hm-%8jgHPtL>!LYj|Fq!4(mqB3-ER?
r|D$vIMKAHTQ`Wt13)}AM>-@xEu5;vVpjRwb7PQ3%PH?1h2*EfniU%j;MQ1!e5ti_=738yA4siJ6&q8I_cq)wizmEXx$)6J8)g89
i^s1SEy5<UdDTCJnzt!wFS-2$@hP^wmw6c4$4^1%>1zzSU{>%8zm@64u!<vgfjX}Avw&TyznJ&XM#tzM&Gjc@Uov4V3Xh*Ay%!57
6^8wMME|=-@k%02D&M4S=hWRoc~8X!3K&3-hvyR!`y>s<p0!y!khtrktvOCsM$y%l2(@RT9g|Z$%sE$k8xkb_QUcyOW(emI?I`dr
rr9k_X9b(S0uPmlp_m|vY21VN6DxccogF~DlHo#3qjd=eCmOsm$<9IE%z9LXZ^Fy5|8V4wNGc|WVjNgg@cz1pF&iEL@z<FiccL$_
a<86hSlZQ9S`Tw8;`d0wQzxLx?40WBBf`yhPhgifB{jxm)cQu??I*W_tSXw1QWqPw)2JPlDxp>05$?YPMr-K++Lc~Tk{uAVswUE*
pe<Edn=oUlhfmAUo4`Uwvdr&7Zg{zx2am`~KA-^IjIa}<QLw^(Ky6374+@Kk{HaZ?fZr#0N^`+8)mhKIt>M^Zv+g4Ab>hjxC_JVV
3QP|$$DXh%yblp-wM2<+L8IfSTQ4>~6^}uDgFqs=PqcT`UL#Uj6|3DWwNA)$=T!`X)i~1seXsfzX<qvSORoL^XUde*uZs&Nz?<bJ
%rcC~9vZd_2X|*aE8f(BX~`E<zP%)wC0BCu2owDS7`qDL(9-_K&zL(V`#b6h860S=u_Yw0T`glpB92#K<fAYFLX=1c`0;lknD5p#
#hJDEY`DIA6uhuC>6Ey~l&%?yL)#!wgllm%0^QZfMJ>hMT!r>%$wFsI)Fsup?h`39V}3du1+D|nKSVlCbe$X@?SRpEp-+s0Ihzl(
pUB6O$TM)RHQOx;e0LqspptCV^qA4Lv(541c#7#4Rph$Pn7u5Dn!e#19BBC%hrg19H3{oyC*`kTM#AZxpdy0zOr-z4>wc`Zwku66
q8p5eS**D!g?WNaiNI7_0SkOyo7^sb3|vihLeG8Hls0)Qz9x43%&7?`*t2{$mTWT=;YIWt-#gBToC-Sq%ji7WP_(kwepwDcWC}a8
fcSbS`RSIkDMX!NwAa1BTF}*x@cY>?T$(%hBea<!^1#BE3n>5>4Sfs*6<Z9d%12DP0etvXS%+TCOD?I<pY3KP9T09Btf*zqrMYnJ
(HUS)ReFeG85z!Ed@vH~)t)%$nElnBRanS$5HtbGmHR5Qy)RZA7q^atReLF6^-)-P7o1k+J0;3adPK1DPx53Q)soz1uqL6fA8<vD
xJjZ<+Qdr=q5>_`N5zrWE=LC67LaGLaHZ$a9y56lBnmqOeU!^pGDE&oOLVPQseVP@50PsD4L`R^V^yNlW$=uLYc!onNB3T4cHXbX
(f#M)^}UA6Kfi>zn00e!3*6~G-;KH>i6Q;$<fG#?^}J?V@UJ_x6<wm=Q3`8LgC@D>hnGjEvLYHIqbY<&#<nPh=xSr#NgD?y=RQua
Vm{(k#3SZH_`Ny}CvOy!Y23)kY9dbQf<-0wRiy6R9vP3aQUCncIt*a}_W3G+>(HV_w-5(~04QddM9v<*iH)<7q_^!c6AW~8+!pge
Orwh?;D)tp5jl=KRzLn`&zWr(-4&TK0KZ~L`1Xeg)9uQv&(6y!a9=Cj0TXRzKSu)~Nozx|XWe?-AKr@NkMtr8D@aez$M^!O?QDR3
2kPDqRpjtc!xT!^U|fY>dcgD}2DG6W*`KsqGXAwQ(P7p(t$pjOC9o`4lLBciv^8Xq;FXQ}AaB=FIv?NzzDCj<-vwaeReiU!<#>Ob
N)O+lZUR!764@nA#W?C8)25Iq1hLioV|BNYoK6K?rx9JDdO**J6UOfU>KqO?HSWjP2dW$V??f*bp4AxwZDv=Yo{J~^4+15P3niY4
>-0>wk;5SW1ov!Xo6%oGOAfKLp7%gf@7pX_4sCGLbwdYhs#Iu#;BF}4Y?kfN5jm+xuWIk;tDDc!-%o4@C}lb)wq%EUtDI{B!ezmR
0f*8;(Ukg+)GSq<<WS!QPhp+fNpw_1^mrom8#i%}X+iGTAvz(Sd1**Pm?9VL`e_3JcW`pm5FlV$mKL<12;M7KP<cHQb}>NFo3dm2
pQZ0`&(SKPkz>u+WELG7yyd^7q4O)%_0lQtmU0wji}x9hcz3uXsj?sq7ZcOg8Lw)uj98fu?W6L^p12=HsPXq*j@IC}dSbck=KOv(
*lhHmPQOD@q(tfPFdvT&gq%pyCzZc7qT4_+646(+&GSl|IB}rqKp60W$yIm`rr&f<SP^Xl0TE~I%!v6RaFrr^5@d9G@m8sQnQbrF
9EK{We`!LftAsMuQjjz@Ogu0kUKZuz$=n+M{k+?#$9+a+yi>}}2f}J1`by|dml(dM4S_oBEca{y5pPovARIOtk1IrpptgK1l&dT)
Gp1C;4%Ph-EC3%JAT@&y|CIB~1ojB+S&gD`tiP<jOu8t|RTQHk)8nu;h3<Js+>;&F%yVy}7|<rn@<@_@?K+Px23{^ucb5hM88=);
p-e`;-tPL}VGcjfZ))~^?>VAUmJo#LC+J&0u7G9Aph=Q4$x>7VB&s(6u#j{ez*@Ml++IBt|9R=R=d%BqexAu=dSQ^kfC3=al@0js
a!x39nQadAKV*^;4|7HlWf_id@fg7OHnd}O9vhR&e9QP6FYMj%i!oHhl#%^cO~O*m*bezjPktjJmvoTr*$q?9C`#!;plR9}=TKi%
^n?cf$)j%ku;3GKeU!9+Cp_DN2KQ$oN3DY8Zle_NEp_Y-^?(L7tRvN#vfgW>(D<70jWuC`Nu;Kt5}Dc?A{#=q-<f~<H7#rbL2o|R
q=u|hReO#1uQFBQ8{_4RFk7Yb@@$UnJuver`XJ<h`^hAy*QGi3$*W8k5Z;d{N)YEmi%}L@{7;)asi`=!M)n1s8Nf&Qm||K(Ixuyn
?3|lC1Z1XaKRynFIFZr|(j}^lJfeQ@*dp_Mkt3L?cTF>7P1xsG{N*_Jr~A6he%94*cx>?LIHqk=i|Li9L*|j~We~1sfRL)pCi^-G
0J=b%biTyqD&i&(nP*+*gwxf+hxTQ#pdTxcaWR9XH7T^V<~A);KFh2+9%d}T^$XSoOTN|H;q+kU1-#WOAS?EpOoc}QM6~hRS2Hhh
V1Yr%`gmh+F>-aZLaB{1<xXw?2xm|EQ)o;Vz`eqHqtv~XFQ>q=boAR3J`mA7V|)_fy}W2lN&4f*yu_F<Fw+}@R7mh<#7;`G@_ov+
1@3G!yZlf7N6@MKIS@WOulEnU$9))7zVm^n`c&D)#ylu8x5F!>oeejUU);VJZ!>=xD+;K>DVT9H;yrC=0#gOfGbt*3Iup&RMqbDz
0hL7q^i&etmox|~!l^G?qHWH26S3AsbQzOmU`a-8oUd%zmqoLjbyQ4IourC3K76spND0Kqzw|8|4!Gg@yR2^)>{ezn0r5c-zln)M
xrSPqRb3OT2OscJu(o9gRZ~G#^*KJMEL)Mb12&l!uM)myX`9fZ>_)=psA=O3IIT-}j>w`i0uV&aV;UAlKa-LQuhrg2Kp;6fn4skq
#)^bsO<s^MzB`pfh8f~wF|cU-1v(akn$Tp)<AP%re~pPa*^cSLdFe}FnZc@^<%x>v<KS7A_lv|%iWK8;<rTW^gSS(oS$r7}rl}P!
@fUX&SiTpPtkgkj2k5uZ@LrReSvEK#FwesPadB0XvbM(XL&?M`HEuMfc8EFbvZyTmb7getHkzAr<n}zcm<H3*eC1b+Lv{IW{}NYq
`ZH>G6qPj-i&<dt_d#h*8J$fJ;D%8r2zj#S>fdw59H%nIQ+2rh{Ai?9Kdc2Ovq$rO;Dz$jYp9!j3`vPGDP9#`KkVBnzkEPiYda>d
whAy50K<$ga{!=9t2q?qW=S-i8(NFb7g|nsa#GrCEmY8mb_32~^xnb9yww~m%FwIhpr}eUxXp<F^O;6>jatyGPrUs64{1KMVZLmD
JBc}~9te}du*0tL6|~njf`gO{DC^onO+{#ABI#|B%-7q2nQufbmFP%LLqX3J?&v7IenBS9=>@X;xKYXWDhvw=2xGs;v)`J@slnP?
$|ml42Za7;Fl#+;@C7%u>%X`-@~_-w7LIbER7*!}Z@Mhd(nZmzpbYqbNVCM;%Y^ZCf-8S3)CE&)5bnTkgl+D?z)Q4ypub;4R~8%`
m=#U&%d|WuYg#6z*Ay~K2aDu)EN=rIlI6Ook*hc2sS4Gjg}3)u-E;|v^6jUJo6R0XKkp3s0TWKx_dmMRVRxKUy0K$d31t=9yy~?I
N092uQ2hT@=<*tf5NE6bYtB-<r*Po7SC<0``Aen1-#F(%l8Bc1P8R;9B`P%>m@Ba+QiE)|%!q}ED~GVcOGfw|nmND_?nv~)UCC=Z
DTJ!qFlflXE~QH>O0ku_IUM6;N-j?=iaYtapT3433~$K|k$eFLxGy|%y)boV7nMx*obz}f)byRqKlo|!Y`N;z65GmYp_44YHNH8P
u|8Ig+wsP1Ep353X{~=e4;xJ^GKI!nKRd5o^3(jud&81pv5C<((-qJ)suA&>Ka?|0?C!lI?Gi!1w2dW$%xg~lpt{}SyNX)#UD{jG
0SCwA&Aj1tE^+kvm&s#B_k~)ggBlOjS*^X4Sx^9MmH*4AAeg3>Q=8l?s`&Xu2zTCF#})v;?}^=e>cGN&Csc9~EL*z@B*IxpVm_xt
{24J`9H%RKDPZK={j`Gwu`x*DxaR1eg3Ol3CJ+~YVy=t*f9j-{&Uf;tCYNgPxEuwZJTU-c`I*X}YuOS8^Z!Dm{?HH4&lykd)mYDz
NUl3=0@6Y8>uk}F;ri+pW3@<An7vkQSGqR{O2iKsA`YNNNQuZVFBAySk=&C7pMtDJOqV>-5Zc>A)M7DqFe6kPRsb<(-doC-+?ENQ
H70Mdy+n}2^nT{LSP|x}o+K;mV2&0>*9Dqm`9HvYy$2lKV9|&2KBXsA-D0qwfR}_lgYZd`Y125pLJJ*wAbujxTNFF5M(3%krdKH^
6Cw5Y6vY0>)TJ8vJ^{~{$#r5hln6sI$C6A2W<O5B@GP3)KJU0Ra!)!4DkiUVkz!Y2|G3KYv4scTf(ZsPUBlA{`qNoJE}iE%I2(wQ
N^(EP$?{OS+woIwGUkgxKPPhVZ#`@@fhuY|<)EMP@;0;{2)M~GY6!BJNE5*$8>9a{;ulD3dFuDvB+`-ue+x}9BUf$K?CoCKMMHJU
Y^XR$+A|C&NKn=S$p0E>kN=ukSBy9s48O*QdiJ!-EfrldfV#=_sz;bG1GVhY(ofG<C_+V6CgagoGHaN~YhKbbO;r0a{-z4eF}27(
3D=Zqx(w4g2h5&IMHVMh)aHVe7O&h24nYeY;4iD`#7$(aT(2#iWtV%;2p6hVTc$Q$E-Lz(M?fQ{IyKNzfth^PqYu1>vHj%1?-1sh
k3IP!{xby#pV#2;A~*H*wK%csw)F_{-|BV7MvrL`yirO%1i8yLlpS}3-kosMcayYwpAN;Ety){Cyv)(qHX%){H<71N$nYG%lY<k+
b;&VDEZW$8BdU02gJkJAP51<wn;i-maTXaTn-nmJL*)|4q>QXim&T5%ik!5;equ(pwxrk$0&$3|wtqV^*BjX`Ghs_3bYB^n3K675
wjEb~vXO%k>BH~8P32CmJ9pAS+>#`RM!If-U0z%J>P=@>_GPR6pE3cW9Q(fHYtk|>V}0@5kR6SDhlV%WArlU*YhZ8L{t3KTQ0JLT
`WXyMn}paM&}sY^*;GdHAbdv&_G(&e_#+|*YbXBdE{d*6+t)3u``n8(|2Huud%IBw3BFa7JHx+34Io<vT=UD0Z)LVRB4Rag=rJ|t
%EL2QQBk~DL%5t1_a+)Pee<rw&iV>?d{29`oeFCdv}5f=LF~X}Z56jKF!EiH-~^-8f+)aC<7k)qim`}dzy*@MPoK|QwnsH}V!chV
JP@ewdlJSGd0u5Vcy0->L~e_ch8+lS!b+Jk=KdaAEz_JcIe_#ur9)6EkH0xf?&&Cy`aBxj2vZe8Ir8s~P#sn~m%}VZq;jB*y(SWF
odSm5Y%9Xht3S(cYsU*YUxVBuDJ!FbW|Q3Z)0YDVj~nr<y)`0Nhj*MP&pt-mD4^H4c1g$=uS)HzyuUr&QLWM)EnAmaKfdSBW}sY1
QjxS=ySeG&LubL%Zk9!OZr~{v`Hv0ZHz2O5n>u#i^TD2SacniZ;n`Cgr}METh)0ey6PyJ6H}{Rdq=UVmy#3iw*MI&7SxIj1br(7o
3~1aSmb;U|i{c#eQ+8m<a<vS({IfhkiB`^RjY!M7CN|ED;KaA*GKGXQ%k_udTrW%Thh6En^)v#=MCez5$%^by^3YLyu~lhadkjfS
o5-B;by<~HV8TISDFCNRRQ&_m;f2aMikX$P5+F082Pk22FHjEa3=e7~ICT=F`ylKR0d?l*vQJ73s-TRbMvIqowQP0%X0%HE!X=>|
FH{wa%MIKwiETuq@Ou*!d9oDgD_L)V2b|wTsIeS|mEStFBfnHfj?SP|SIEgtI6Lw4wjCFh>2ZFD5O3p$Nd%HYf0Fq^vWY^0^ckd|
mcit7QiFf|y!Tr2z1E=TzzQel2p{nHwy|X;R&P!YpGs6#pQmBo(Wf8!I}0DlEM3vb!2!e3VL;Xdk>Gah1zqMq;lj6hT%*5M-b&ym
4JFHU(FQqISgTa6NPC0ryerFrqXxJJu6l{H%}trUIq1VeeV0pn>joCE<?<Dqhq9l>Q@r8H;QuZYKh;{2*4I5-8Cn5|5=$M-q=lTt
mo9!hX{^0?+KB=HlE>zsKZRF71Fbpa0lA35-10DaxODLIjK**6hyv7f)yVi@9^}nzYi;yD0q3l+$*+IV%7jvqa{Ub!Gb(?wrn&Fx
JE`Npu#Tx-RI2@cK64(3(SAE0vFu;9o$NY6Q0rGp^22xE2y$qexEr1R)&3=*P~X}uu>fc7o_aI5g!nWOiYZ+hG*w;D^7D)BfI(_s
{Z(j4TtuVkR&w~WTIH`@TMjARK$s3X&&|$fiRi=#q={}5IBFizl{<dJAjGxRoN`TYgljZM$at5Qw}_Lx=dOXjLunZ+9H=<$3}=R?
sl4sy#mln$cHhG6Q(?<wQmJh6(%6!;m@~)fS1_zjGr?GJ7f-EFR!!-iuT^dX7;yXHy}}LpAkrf&iss>_e_5lf-M029Auc#N2G7o1
0Q&2SQZ5EN8`ybd=j_CzP=6Zd;=CfclBLV}daV(*m}Q)7RQ36%I}*j=Vnz_l57Z-4cczjU27<DUzRf)=%0ah~O!b?YusZv7EWwiP
nyAl}d9m?T^TlpC_eevj#F|kjf0GcDgH=L4$&F;mG8eIDKC|cMM~;yZC;F+7yO)3_T4E4BvIQdFuINElcV8=OU1jH%bXTvYv;TRn
e+d!z=w$lXKzvikPBPs{M1JLa!0E>~wGxx`{-)=AJj=9Bl%VwiY4_-t5Uqw)PndPg;2iir<Rp>AzB6A5{cH+oNW^$&+pl6hT{B3c
u1jfeYA05hOm@Ei?EQVVL~G_rqgZ*aD~s|M#4I;mobuhy+Uf#ltAS}}qP}(bol^3x+jzL^Eo1QuGNq_KtTq5BPO{qX#@8-<^~Xd#
25!7yc!m3*7^3T5QwvtYJW@I`&mI6l>1KCI(=K=1re$VX`0LOBhC4i}&)sQ0CKN<5F~(!4fWyisc)5S@3&Xt0-d$)t4})bHd(0W?
HQCVdB<Fz{_8=nY{$u~%Mta`hxO3e7%RgGjbCf92{UN?|l(RmGB9&mLnZbR*0KZFj(b71mcJo@uswJhuZi6SkF~J>YsiOoVQ#*_d
U07VnFVBV9XTK{<6KA=YH$MF?jj@6G+N5W55Phh0kS5xW?U<U4aG^V7YTBi<8jR1Oki551u&QE@(N2U%$#V-9>^w!ekqQvnEWJ}`
X>9^Hp#oJXA}LwNpbm4NMZ)B;<Hd}&b$3MhrzqkZQ$cx#u#rS9c#J$d<C5O1UfZ*myg;n~T_`S5-%J;;AxHH++gX-};A_r%?+h;7
5^8yZQ_`e<OtA^V@kh5s9lpswt6L)cW@DsDFTITIG+$ByPs8HQ@fcVnV-QcS=<ii9UV-MKhK#iU%+7_<;+(o9PfUR>4k?%(8^Jb3
B+R{!*RQ#o?9+aeuaF274rKDrUi<1x#&VkU1~am${tU{Yjnai?L7%OwzMG8_CksG82L%;%eXyz5392NxSwu?*f@PeU+m9rFZA9oQ
QeVVfs`Iw6f_rQUBEiru<M$`||7b=eI9JTuYfPJL-*&8>Q#|wBV7fDku#OeL8L_{Srq9Fu?`%Fa<M8eCrJ)iEbKtFHar8d8UNJ}_
vkd%Zjbg1Vp6YU!aB-k}lH(-sjK_F@0M7X4dW1ekGqjKZ%f*Np!*iNAqwruELPV$!uaeUV{zF)8G74*oBW1=4uA<KZbtXMg%6A#=
Zr!I`oiu&czrJvgj<Cfyc#JyZZ^d*8zD#Y1ur2o4CK3HY5=@4sKoZQytu2(nS*9iM21Z%Xs>q^7?2a9n_2R69wz?IfW+rfZSO%wv
@Z^P{e@B9#@L_em{InEJmIlw3!80(xfOyZ?Le-=|0CW^ZKTpl&xfV7ThJbpUjIsra97tGQ@Bf5c(`$>ZU*tbQinp43p>rvoBNqR4
l%kJN05}0zcLO#RJy7AQO<)v)V16^>M1XU%7&xt?QB2xV`4HomgPDX{YTlAjdfD4FS*yZ281|MG4aU%mH>mB0!UYk&HDsK<hVd~v
a!-guue>DS;|sB<9JP@}!dB|kZWP=bXzFUmRoQgqMMTQ6po^uzj320P@eSG(fXEcV^VP0n)A^BRFrtnGV&VV3Jv10Sj@kJx_X@t7
tAlupsO?GNOGr9?wrpdP=(LPgzwkEY5%)3h0$-66A(f`(lwvzt0?4XuFL%7Hu=+3VQ=P!|$nmM3YsxltqhK)e%dW~^ksHIdi+r*M
4_;jE`#ifszq;AWAxAb}gl+F8uV2y3#6ZW;T^bjPZx!&kzt4ZyC+wo!_PgXZiEZewc&L{MsZNcqUWZSCY~anp!tiX>Zh=wI?Q2Lh
4-`bC)5FJAe(bxw;_|`gEX+<bxt6E)8V6j`sYTU>(FCYtxR*or;{JDi2Q1y%FII{7Q2?idgj#_;3ayDQVZ7ot_iDkzCv<yX<i^yh
-po1(-?QD?bMCkg&WN|5trjITxi;uzRty$A%lfoEkwHaR4UMwBTl>TmCw&YtE(*(kSR|3atk|k_#+pY?iu#_?6$_H-KF+u*8I`<K
>9SGwd{OHO5e?D*jHNQN>^?^=ytRVIC+$mA5U(WSG$cdaM0y3D(Lop1Zln78v|0-gJ32NwLHx85C{8CsXkDD>gI-P|iHs6a$7$0$
5??|phfOJqiNEa!bGOMiT^@21{NaxwQs2yIKzz<+LIl-?tQm2PAi*5$J0XNm2J4Kn3zKpRXA!o1Mq(HTJly`knQvC+jcw?!rmDMH
^cLP5N8lqXtSsuNjS0NfSb`kD*UTGQ1%6O^9!oOspZEi*p2y?<qJw^|4eI3&dG<GMQR|~Qq%&mDu7i9Bi3yF9V_mx*8vnV4Uj3mK
*sY6?D;qg8!3#a@rP)CTKX{l&^Ff#;*O)%^C_k5JePf;`p2N}kef3++vV<qcZTalY)JIuZ4xb;GBY<G$w$;&T4QLzca)Pa5%+5v1
WzSxR`ev4qb&hM-!>;Qg=m2l)zSIA;Ez_zdMQqZ+;#trsR0ZK_Ku8@NhDj#-l8&V%&J7Uum<QpcV}&q9$0sUu+HxT=A547-=!xAo
){!B&g7^2l@Z7f{$S7qU)1kjU%_5#%Z8=GfX1St5dwdW}?P?5}7`^(%M7Y2>OWHR&SaeHphekpt)GNmnq4`O`t!@BC#ka*6Smg_*
KpVTRQl3e`Z;71gUMUY!CzlCSWkiCjB=%U%(ptd@yX^nSUSgLMDtQ0@%OBrChPqf;jA9-!J=HOE>YneAZDPAPAv_Ox0rK<n0oLT?
IEz4?+Q9YHox$b@=U-S$!7CNo`36*7)LGXB0=8i6HYJZ5&)@dNWvI08>mNsp=02(&_Zb24a511k)>H-#Ut0-vHFy{FRCy8e4+3nb
%^8><O)x~L>N9wsv+>$)MFd3^^<kPGW7)@J&Y(evcEozjYOqMs9@v)Dip+~w1}}}O2vn90rpFR^ne95mUszpP>NUu|l0n#+7#Zs;
E$`7C#(r2>f?v&Q%K(=BqOu4%dC%nNu;Gt%qBDx@4H=)uHNa~06qP7Tc_oWE_(Reu-7r#=y3{#FI_3yaF;ZxV+j&G?uW%XMC$M$8
ZnwlTeic@2NzZ>zvhbwTJqfiPn2ydCkM*w9;1=Pnma^+X4;jW)4Hl%k7mW3)G8RjM{@D8>7&jjcZNmN>Y)WYf2jgLucZ~$~K1oAa
n_j4AbR7New{Fi5qPvtT-b{LwD45qT+akCErZ<y$Iw~s5T`ki8gvnCNnk}JC1P713r34@>74)HzE!VlsHd=~p!qzD<+sTI&QO?5k
I9UdbH@C*)Z_MU_a;9yKT$q{R-A5uzQv=Or&gR0Hm0=f(9!gpe(Z>d#ie@p#=7wQRE*^-UD0d0+XsZtTqy128dB4YC*^wLV_yS7H
vejkH$sNY2uZkBivO?y((UlMg9(De;ogU0KU;5h+K__-mr(ZTm)YXh)ub28d>j<n)6+9>>*X6{w%Ay~Q1#Z!!>^^^OKa43f-j8t=
X8=@{Z$$(dE5`Th%Wtlc#}jMO*ho#*e@vRynyyR-I<toEUs^Z5sDKV;gKBfEuB9jtyIE6E0#^~a7r<N7iKWDCF*a&0k~79JcITW&
GMtvA7~ioF!Vpa;TpXX?US}@q^l;%(%FYJfE7q^xuJhskovK$VVw-xEHnt-SNKTJ$<^D~BC)jA6fhcMsDs)88x2|s-QDuTExskjp
WOijLKiP|pjelmz$XJa_W|EgosZ0wpL~w~7yUJEycR*31kvaL#MkS%<8u7I87OJt_8k?yXS$DIxKi9J=EqP{hxku|GYD#LfbFWv?
Z_vyXQOlkT=>};N|9nU7R#q}6F-(|MWj0E)Oxq~h&c$JJ+g=(1<^02#2ka&AdYUD+-SB)lL3{sQ4Y6Y^g)GVG6_JaIQYN-l;0c|e
HbFndsQ=3#)uCa>q^}Z}+r=Wye3SN0@t77VmM{kR8-`m1$H}@sYk3i&_Qi9cRP@h-eX2DFNA1;`0Ot$(GvoWsOHcXWH>RGdG<8VJ
pTd)&M;|tOl^)cEGS4u>AIamL8CACW9+@#N%h^dMOQ%h@eC+;R34oRbCjIgwY6X(<5`qiAR22y}FTH}pu_)~*Fhrj1*73=nb&5f}
%X(`S_rZ8fMg9v29N;r~07pY7!aR^G+;Lf@ZREUn`;2aZg%wSL-=4r$>u`Y6_-Dy`6Kai9oY=bo3u0!EOw!C@Ul|i#zVTu5$yy$s
XQ<C*%}Diisuv<+3Cf2KEyo%LSegGK&Nql=t9-3U={=6W+JMU9(&|%k0Zi<3PE#ZHET)H<Xw{8CfT&wV_aaXza1BfYz6=VBy{#XB
#%~e9GR$nepwnGtS8?~tu+J3z1V<eg<g*~t{pZn#$V7oXbP`HkzcW!jT1`XrHhL<*+TKi~)Q~_hzpY;T1rWObvEOXemjioN-kPu|
^*cR%hLWv<t$()hWkA6T-{dm=Lit$Q49<ltV>&!EbYL&O7D~;YTc}Joz0_~NlLuFyOk`y|Yp;^%ksjRN4y-EQ2Q1*nY7Me^T~oDj
B-_zSrghsy$5_$K3|NdE^_;v*R7-}{VJzF->)KmG`3T0ZKV^=j;dQm^m8$8r?`*S)WG7;LZxYgB;M_Wuwat`Xe-^#X|J3hrb8T@C
Kumr8jMR&qp|dcF6jIIm%|SVm_ei96`O;e6fe-hDB+%F882vprj>Rx>o|P(7NX2}LLZ??7H01a|8C`Iq$5^5$zl1hAKo}s(RGTmM
L5fH;XK|N=pA-@Wt`W6$?$ELHy9!OLOwlD$nX_%Apdn|<jvsdO13g%m<QfU(n*6G@_iBd@My{Ukkedg1*xItGM%G_2@HYGu9#Wf5
&xT1rmcBB}IU5R!!)_Y%w+~TVR%!nbTu!o(m+m4NmUsb`EU9U^upx6QB{ld>V<Biv;kTPlM+ra^sUIW|Mb`~BOK_=@>*P@1%Bo9I
<b&wdsZz)xC`S2EAxRl_5~s86>$=|o*vo)CDS`Gi3S%Am@k7{h9Rx{A{1=##A2-pa!VRvVb8TBfmK*~kxe$NB)Mu%I6)hm_dSo}m
Q0?apL*JJraV1f??9d@W2Hx)a6H`vbl3*@`YT{U)@I`Uuc@#9?H_^Q`E@bP8ra*+mHJ8oRc;;JkG4@&1$`jB<khlx;X#urawkdKh
&q3}`;+_Wla(4QTm^QHIP8i!tnUz{A5rmdh5em~V-1mG0uPNsIJW-KSMZeMZb4Y`qww+^47J%W#HaVQfD#5g}8S=(3g*UlvF&}T6
(AuBJ?$$Sm(S&_m<vQ0xby{A{WC=RVJt_Y(qYb2C94sK7cL-OHm1gR9rKl)Q)%PPqIhB+G5HJc!D3N0gAc8#_&Xq4GR>((Kmdk^O
6NybgE@V{QTWpc;aMW5zua~~ENGh2-5Z6VTSajtHZwSJ4>D`ufJ8$=)O`hhTgdOPn!WO-*N-F!NRneC_<R&bd0&$6#tx;W?@T?Gg
)|WH<Ve=%63u$Q8!)lh)=k|mF?VrUWwJbNr+)Y6L9=S0En$sIr|96Cn05)FsOr<}`T^NO6-7hS&l#516-qsZ+LZ&jYFs_mek`vKm
s-lURP5L4OB|0~vHLdGjQ$H4@6Fl%M4cL*%Dth8cxRHQ-(+;&UY>?Ed%4bD$`zv3NATow*P+j1R{)x(hwBW93o(ao<vnb)3Xt6ic
_5+Pg1x2r6{C*oug@7!Of!fGY!q+5b^mqjqT}Ka}24_UuZqOn7{oLF1R#lBTCon(`Lh(wf07sk?_9gbB-0+QIM?lWqCQ~dqx0DJg
U+g!2_|gxZ4&%nM4OZKBxc;%3CVV1A>#1~FX0s!aM7xg>jQ_j?>Es7dD~T_Pyq}3RBIqvhSwDZ8fy9NWU)LtM4al@9ce0AhXa-6S
II_C4yK|8ME<6q~wS)g`lH`qtI9W@Vn{h$eWwsW^Jf3wY?f^`5dNw2h)uH)%LN=}#0c^(t1F+@(eHGAXX0+r5*UOZET!a*M?PymM
g+2*fC13%++xggB&B5M1%a_PJS0S8&kVgrp@^-)GBsm>ybA!dUM}sejP;pMF+*Rx+B(d$Rk&{hLYkIKAP*F?x53TUFhK}(&tG}Aa
m&$jdZR*ZHbSjoiP)$uD0Nv#)gtw*=^8t<J3akr;y6VjHO=Vw<SEL-IKtHwrkC7ZT|FF9k*4UMb$xJdh)AT#iXMouCkYx_^m1F@F
+M|bGzBca1D`D@^&vmvLNl!H)V_*sI)HUm442)1uyy#v){+Mh^GP(i8olg~gMEK!SP!NtCKYiAl7!ujLUW1DYazN&2!#&Rt^DM;6
cxamAGCL$VDl2WV90>r!v9_7KP#WvLo1zJ^lz_?FPCFx%55>)_hHq(P?VO-biRt^C^{nNs2aE!HdZpXE(qOmk=5Owd4GMp;jgipQ
gAG{|?3}5To>Y)TfV5GHYPlKoWke{DskK~qvU^1;r$GBi>WIr7u0ob}GRd%|G=El{NPeclHyh>Sw3l2D&;JPZ+zjG7Rz^V}u84l&
_3#<S^G&<c%-$DYqKiC_PQ%G9g*EX@f!>`C-p(SE{AD#5ikNK^3Tc`MfL!V8#%wbXFw8(Cr>B0ede;8inJxz{JDn@aFNI-09-r_1
6|&?Hkw=mH`>NIDUr}PV;NJ8eLu=hLj;ildH`x&I59$81zJ8C0G<p^5Y*HrE^9x+S2M6gFvNXH$T8qPfE4=Ty)6@ZjVG4Wi61_!p
)*X+x?<yRr*kU4qj=*~WJ!<DNya$H{ir&8H|A<##W$9?Dk%MbBS*g}sQi!DQ<4pT@6wNbU2&=EXR3MjRqSw}aW&;243(a6r80@O?
4yyhw2FsGeVb@*(j%Xq3QdbCXC+i6AbRN-Xs~S<_fs1N2wl+baAJ5#Z^3vecChACnymodmT&iNIv}s#X@XX<2)~Q;lkE#|Vlsro!
dUrD$01urs0x>Td0oiR?Z<X&$A00NAny@-LX+`D5z{Rh53@?VxAD*U1$7d0)1TLR4bg0G&RJrB#b~^lF5Ub#}^jh^C=Uz2g)XO;6
2ot^W^^{_Pm#|d+FP-5sB+91XXg7UXo+Nwwxx1;zy(ou>PYrl*<6ck+Z>N9lx_an|wkO&@zD@2yQJ!`n>XD!`(u^aeWBgRhP2c}1
)F?0S*{Sr0O7n|!ey`Zjw@8r=U|SCljp6cHWBKume-8O**Vy7;k>LD)`*>_+4D7DK%1jHul$`uvpd(Wi=d!9cBUceeEYCFV^X0YP
vaAiBh!3U*S@Wjcw`iP}@n{#%0Rl8gR=UpxhC|*0kD__HnZ3Rl>$sO_qEW#+Ka%C}<~hZC^FS&}cN*@OI7;?pr7pZMIHZ9?TYbi6
%d?y`FsQN(oT`$KV`XTUTPslZz*kLLi=r&phyYcJj&W>;n2S++c3=Z+ikWwO;wG?MIb^Q^W!3R6go(m(aYvPlf5?!(%nTBBPY!Vf
RS+&JJW04$eeIYt7rTCKtUz1&zKNHD3Os-2KV8INKnb-dDJ6i8H4qfj!MEHGRv5(R;MjNjt2F(VAYdX+X$^9s?;B#N#l>|EHNK$O
H}M2&SJxs+(FpkJxy?@o7w-#<RQ!%Jbh4>MLYkJJXe9X^BGiS>f{4J2Yr?v933=zZ8`U9nyHyJYTb1w=BK37E!|>A6Uffp3cs&_l
Wq7%3H^p|qYhe9Q-StF<M*=MDX$M+D907@>8V3$sufnRud?;(E_L>X+qhxk5K!9y{W?#g|cUeM#Du#n#0>%DsE*0t6$b;wicY~$S
IOAy^#q2qT@CRbNl+rJ}1{>aIt(ng|o5U0scsOImV63@IewBvZx^KWB@XP2&{37c%5wE6}GGPviO!4277IUt_*WnG(*IuDTu0S1v
8t}?=gPb!ih5gD<G=286jLrej&3kd&c^XazGXvsf?ANm%4v}giFwa*yq6Q0+xWAhDwv}j+YGYHzMjglMD8O&tIEnHN<)jqoSF|g3
AW*;R&$_y!+rH+GZ#0**tTcaqo!0y=*!89*ug&K~5>B2W4)AkJ?0S=i2vL|ZWHHQu5FIz|-XAnzN%A98&$rB<6V?KA0Wm5EbsAjh
Sil5|`VU2|*MBH?)OV!`k0?5RAOTDvI`NY?-8y@WEo)LxCH@+<6PF(V000007ismV%Fp&Q00Ehf0krfRSwXaSvBYQl0ssI200dcD
''',trees_only=trees_only)
        need(len(killed)==(4 if trees_only else 51))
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
        import base64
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
            tape=bytes.fromhex(code)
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
            tape=bytes.fromhex(code)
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
                tape=bytes.fromhex(code)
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
        total+=extra0('''
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;JjZRGhF}(KSOjc_opFnQw5SIp0ZN~6@D{8M6!maY-lL5udbch-H$^3shYEUQ10ug-6pt6
Cd=Qn_EL5k3gV0@<TFqVmC*wm1Y@jD*lfVm96u+H*BaG3#8n=YhoDHAoWg`DUquyl44oE=9KBcjdLJ;)u0H$HbpN12unP~}ZGWX=
h3oKR3@asF7k18rpqVDD!ULr+q@w|-83QwE*le^^YVPyzs{N(vA5Ac(E21rvzkOkBF3bIX2}@o6&wH6z%fJmW8CV@_SMHIalgUMv
LQJ$Gdmt#S=}!8UdD^3fxQK@+eQC%q!Xk`S-Dx8?zsO7>^HW?;q@CoEb&<Q+&knE>W(d?}^!jG)C;okhku)Ar_YuUrcXOLs0>NiA
s<e~ob5}gCh<mg%xvI(c$_)Y#^x8jh%yv431m|or>)tgED{Prr?Dd=68I^3sX@3z;;eXAU)SzpSWy2m*8pyh=uw0P_ugqY{y-}b=
nO$gjzP97SO>2rvufiR|^#k~&VrLun$#+DQw1(euYw$njS;G|^+RGdT_veLjTD-DiQTk|aHRW;kH=f(NGcf7ElPe!`7`b)SO%!C|
8QXI-!ka>Z!<z&mwkz&qYiL?X^>+oFo~Yv})u(cZ9vj3N^NYKm;G}Av$W)^mw>X={=_KWIV`Y$3Ld1zM(hvT*?UlM{U(944Bvr2!
M&!YGihLg4toF5`)_pZy6k4K86IS{KujtpjyZbxJ&x?gsBW(>c%Wq4nC}5`@wJr$zx!sOP$}CG}<YTE_%t^s1WCE=SzVYdNvUT%O
Uap4Qm>z>*y_4^+l0cesWA<ZYY{h6LSTP+|CA_lH%j)Ue2RuJ$`M2h<<D;qr$=|}rc)G@7Uk+Je!>sDew=t**71C^)rV0m}h+7cY
R$hHjd_!@>MdQp%*RhYshn{^9Ta92V4B#%pyPJ=)lecZV@qqqtow)sp`TJ+I`q4>YpY4>Yx})M=)%)#ft2v!^I)XFk5GikT6%VQG
9$-R_!pGN0Gb1?C&93aDmekCYSdXc^WAXY!c0{8V2N;t#r%nZj=dr{NP9Rns+DpPM0@JwHMRYOGdx9-(kS?7Q#ya_pLyxB}y8N#E
e?7NJYujxo0tmf7PO>G=xOOj;6fZF{?(ZZ!qZ+f*8%*0jl`5t@-L?A0^$T3$*P^m>+hrPb)xF5`ZA4b=XvoG2o9O8_(ipJEN#1e7
Mjv!@@7AbR?VBn9$Pe6WQf0(VY7j}crHNFGSXf#%;ciSEFoH2!5VsFUg)j~;j!}z02g~Eiu7U;yMczKbD|3_ksCxs2vO-#|MbR2H
q|eUe&y?JN61OmI%Mlaj|H4bgk&1&hLGD>%r%2-e)^B!v-)vBh8wO#29Zpq0i9}s)N7U62lC>3yXlE^17s=}E&)VKNNiumyk4Nl)
BiLgNcRxTYaLtK9q#+CNtg`&jVB;CO*r8H{8us|=QzoFt%6`I0YihkVGs^u>^=-w+gZ}Din^v)^Wj*%`vP%$>qGdLAE1#b?A(zre
#@Kc4{l_cZrvo7u5r_XFLnxu*!*&8ahp6G-X9%S9z38)TK@JGlqKa>?y%>ELT$J5IP@*{4*UpVjP<7o<W_Z*?fT8)O6jTIK(9^wc
{7uZtS#{f*tYazdYR=w9l2txtWPTJQ4VvEC&N~K^8@S)f#NVqb9patgrCiCG`rmSZ^E4}|4rVef5xLUljE7@dW&n=|-eI90hR81T
@Cb-gh(YY;qSpP@3*+$G@S@7!4Lq3ia!7UXBw_H7uq<!jJ`#F0y~`@Hh2*!}u~_r}0}2&32;J0QUa`uDnlNsd9b)Cp(0uRzb95S4
h@qAkD<zMKm;PB+LUO*bpz;}{8`+~W?OSP+aU;kBKoo(@GPU?y^d{w)?*mZiAY_^08D^Ix*ey})yFZmTNI+IuA3xzjC#2ilXE?E0
`**=~fyM62qJ))nvq$|I^I|VMG+cw>6NFk;R&(k){{i(EPY4HnM-N6=%zVTi>%zKEPCGw<Qa^8XC&p0wV;pzrCHmkcWG{O;<5;kp
ZwRDx!g`S@YxqM4f)@K@{B_A*?}TSGF(+F4{9o>@?z1;rj2T{kR066Hioe9D*^cIdRRms0`S?!JWKk1zLf~bcFf9z#nYBy>hTkaZ
dlgn=R<s*QV+ZF|G53uO?0);%!0Vg}*dL!c*3t1GwBZhATrdkoiVV;Q2>NCa@?BJ{^+Fl93i$!=-5HBr+F0~7{3Xv(AMa9^h(FPf
HuzI>&qJw~|H&LOmtiRt$knJH=loQ+Vz;2<rskDLL&Ug4l4<)U?z2LzOsa{iPVav^o>UV_(s}S8JT5p}c!n&R+ku|S!VxsUOvjF9
N|@M?H7E09Z2{M6JAde_#BGs!^aXG|H7wUwGm-T(qv9_02S_vh^kL?6)JcG*FV%5+_R3<@6PzP}Eu5)b*}Wo8$ODO5<A)<RAZF9B
07ZB}>;8P{q_eMTj62Zr#IsK>KVe>7TZVuAUKiCcTm>KM;%z-)naMnk0b<dhVa1d2du+Isifl2L`|rJk-Fl$`^cGC3499?^v0em|
N#(Gp`dvuqA+OYaPSI<5>Tk#-sX4|vrH)d3sD|<3fG@oUxRO>0Uxh}e>8x#E><VU7E5=gtOOr<7kXYT2O<bH-Uxy#C4u7dygTmy>
;fZU#;KlE&><SRf#(mVVJv$*7`wuAzA-==4MwaI+`pn~~zcOnLpQMwKu!`1a05Pc0@`x@lp6TKM#*tJBJEqe$ob-7?_9Lag$e!XP
m}7L{z1tDK()3gStzFPFM7T1Vs_Jrh?Y}eFoV{Z!m{i)TQRCUO5yt^@F#OzZ@fd!tlX%Q@%Fh&ut4o{UhkQ%B@sXv$YOUEs$P0@e
Q)>z`vMz?_F?f`n5}Qd$;nnG1X;m+(=wn9Ias0GSXK;p{X1iHknot7uT-~d3(&a!{D<QcKrQU{#hwdRmW6kBt28t6*E-ERq`YS7o
E#|gNRN9d$#Mk&V^Uve}6d10M7g~nYLgsYB%VfE9$kM1kcB27nn35W)<b#3#_JKWmPKW!=-(F6T{g6*1E9>SQ1-Znn7&r9IS=!I@
JK1qX9kg@Tw?8iS|9ycUeusCk<2vJ0#4t*D+ng|1Tr+BZO*Up?6Ol()EJ7;UrOr0ZK#I~Plgwoq{ER|I>K{sBJ<FgHMo8@{Bvp5*
pv9cWf9+R54g4kdT2h8)8FTVzRJS&mN{h=9weL~)5~LwHFtR#7#8BARk^Tlacn0jb?Wj`-=Y|5zCwx2x|0YZ1md;_tzOz{!Px;w=
;?qcI#{a+!mWp^Vw#gn!gULJ$*Bc@MTra?&8ZfPF@Na3ebH{Q09D|=#JF<mMRn=Ba+v`@dVZX0M>w;E(xW}s;5_VAutF=xcln@z`
(EM9$r89Aswf!-=xVz!>I_JI;O$?S9AZb=|6~(czCGLPso!J?o;5}Y^$UMMQ#{}I&d;PL9oa*P5UIYP_PA&A6vlPps6QN&nruFCl
s7nZ)Ihm$;n4sC89?c>fkeNWg(<>XJ*$3?%Tzz6g(|`S!eK(P4>@vUrr8nXDIiz-!wJh`}`@jKLijEs~TTEpAHr{x**4yg-zWFq&
+mNzGm7B&S;4&|Udr@Q=J59fX0|q3Wm&Bel3ajEZFJ&qEx(yHRxt{P!^#Vw%X)p%n;8j)!3+Ni!mFoi^zxa4aDay@`Ps#fLmt(!H
W1&`io-5EkEr^{o!-Eh|_jP#G3RMdzMnL0Y-WSZ2C}&KJ5pWMlo@LXHCayWs4!k^3ucs8%PEM=ti)k0Nexdgru&B{r2?SkZi;Z!Z
rf->s3Pd4lFnTjJ?^AC+<%qc*@sO<cKxFetEbdm5<a-K<-Lo8R2|yWO^I&d8h_~-!t%JY9@sjoX3gWjCkTWLiy2MnaearZ`XW`o1
x=~raz1Hx0;f8RYs_Z_9*1trSLNMR_X-KAd5JtII=sZJWvh>%sfgy#J<1Y)q4iLEU3ohBqx053zf|XBR{5|te1qx0?-*(U`_c0Q>
o|C^d-GQVB;P-&v$;!KbwAI`MzSN#vt*jwRh`P)5)nn1mXos7Fjc*FUGMN<h7X!?``^pkQfZW2vtBw1ndG;L@dQY*oo>s1cfvh2u
cURc0b_59S^XhaH_^6Z{rZMAhH^&-jrMRlOVeU*)j=leY;xYVgDe1*=D8x9>k%`fR#z$AqhqDH>{VRSOe6_K*9-nsF6Jo6U3K8YF
@<;)WcO;w%Fch)W*bwbYsstIf(=_xM_L~LNs1$>UnxBEU((#=iw9@agq#Ko{i~1@*RJcf~G}SdkPD?v<IW4snvB}HU>bYBKuoF>8
_=3?<Kr}HA`%emxqXQmylx-Q_#<mS30O2}i7DP?he!-DQ=y;ys-9b-rvq*7sHg8*i^Id#>IA<vZ66#^qfd50ol46Sr$^&?}u#sot
-VwH3k+k&{sStjF4yT8JnpL6KWnUUE@}?pv;UfN@4@j?qzBQ9t-KFvxC57JF-`Z=${N3qS4N~4Iz-#=xW$vVAZ+oml{67OBk9jTg
qX&Ciip(-<vBX4v%_G0xog(qSLYa!g9mr%zs2o=mXld1BT2M;c2BkOiSPJukGdKc@8!vS!FZ#I@W`e%G7_J_gsx~%Z58#hYupx0M
OG{yij25$G2ePk8pJ&}-s>U8_nJX5XZ;p7zW<_+h+V<=tiq(Mxp=smrYc%QHM9{|{uQ;>P3y}m-;MA`~5w$0*a;jBbk+|-DAl0bN
;2%v5mEi^S8BL#ZYisTOmfOHrO61D>`>Eu1pu{Qa@y`NsKLX9Pu1+&@w)Yu9Z@7_!GNa63Z+=A%+K(Ac%-t>8ga1E>KnaHB$b-|J
s&{C*CXlola^39xUyv@jIJr^=JCv6_{ug5S2acSbM@C#VKGN>%zQ1KfIQNZX$h!EK)_BqqLz2`<DBsAja0!bno=T9b{w<f?EN5LP
BE1xL)7)I~o+pYulw*y?VJWQYVlb77>*whsbE0RNs6bt2^qH==H@=`6H?>>OwB!R-6!?+zL6>SF3IJMT)<|fo_Q^Fbk^M+6pq+%{
<?_kLJhCmDY+-d7kpSJ>Lm%`)U;TDGU{+HURjaqSP@>M4=XR=%T=(p1pQ|vA%El?I8CtwP_r*Ne{h!BY(PzAb*2MA`1*<0hpQ9ZA
^RNLkW$P=jARYXm*cd1y^pAU2Fa`2i06-vmJE$|VqhEVQZ{!c8Yk!3IL)hf*x6dmf2Cm}yCw{L|#G5Icv9T=3y>3qw%S&9;@}8&t
A(X>nn(LH{?+5FeFY>W|df9lTD6e(@yMX`fyxlgf^Jw}Yt|Km_0E%*8fL!OGKD<JWNl0Ez>X7BNx6f()p@k%QE$CT7@8I+I2r@uy
<d`<Gsy*UuRh4qxpQ+7@$p0bW5x(8}%(s*?SrM#p&P_G=9`7y+yWuR+1y~LAsR!ih@d}ebOamToudmB%wBzT&|4prx6?2M7PfJ)m
JvyF5uKhEp^Zmp?i-!HU$cMXRRJOgz-lQ2L#;9^HqJTxqz=Bsw5LRh@UFYiUp$ORybP$4h7f~RG{=RGV?hB1MJacY9h)3Zc`=rgm
kXGJbipCpz6F@Dgo^@tVPO$j!K<;YP^oZ|DI2;Oy^^DY;dq&SEyycoc)Gcc6xISG6rD3uL>`bJGkto3BJ&Qt)`n>O7)aXA2lZFY#
w4Q2!KkA<4>XPT5KGh@BigDD8?mbnr3FjLg15(cw>!_E;NUNJbN}XYM@2n$9@(n=1|7D;R5;j(-n&pYck`Kq&x*3_+bmWS(@0<>g
0_TUf=B!u0YB#eH{rhE=G%Q}nk1(Pnt>PiQ#LIgGvXEzIfr&m6={!i7eeIJ)X2oQR2&980VHdaO`HnVXpQR1ZZB^Lo?%asVtS;pZ
nj~Nux1s#Gi81XX^>&WE2{*>aZan#h1@~^1!6`(yjPTo;V@O|0dt37k5bSMLKi<|8)fNZ>oPrj88T1D?um0(K>}$*YKcqeiFp<bO
`Ra-2H~@g7jDK??Zqqx|tY%Xmh)BYJ2!`<v&!D>Ic`u)9Y)>X_6%XnzN8cUlx+>OeXe~~+=3yAMy|A}1=PgpNjb{aQg^g?Ap+y8K
{<zLuZi#!I53#JMaa>4WcPIfPVTH6#Za~k-KK5Bv!j22Ro}p}2uFISbwhQ0z6?8fLC`op+nv~VjFJ^Dg>VS;$k4>s?GUiq?r)E>0
Orl~}`#Xp<9&S3)(F$JX+ufYPkub`5(00m)-^!7(Kf4~!qKv^MuQOcG<yVHLT=-eU<mn1!Qnt@+HLEVV`Crr+$tRji^U)%jCFNPf
RNe`?82IZjv@L5HVo|p8j@2`M1RhIi&Q+(<fz_q&Z%-!WA@alowG6LkVtR;CTsDz8RAFE2{KVrSUSnV4>*?m_x2efm?Q0jpNkivn
)DhH?<o(f9K}d7;1Od4#wsb;<$3Q4RHtV9I?wOtv7vnq?4oZrfNhH@)h((C5OwUvSZ^T&LmAS>o#8bhVG7Ydim;$c}5s9N1CUvZ<
R{*kfKMPM97UFq<vh{|%XK7h<z>7;I##7?Mspe^OfPXBO`|U>*M=10q`y9A=U3sySmJhN#w&wf=xxT@26!Oz&WWQ`JalQMO^WN!t
ATidic}f8d5^A4c0$uCz(D}B?V-QWbBKMn=n(a#Z!}eB-`g4^~d6;M?Q8$xE*@o8|b1h1dvl?)8R4e0${Oyc>pS3Q1X~>pU@W$ne
O+Y8Jxqqk957&kP)nh6&AE6^pOgE(~J|JcTIJ;N^uk+r^rSB;b^hVSk2(9~Uz*p-#@KQ^KIi2f#!SBWpEmW9uS=~e!bW9LE&wB>F
sN59FwZ(Lt!{tF1$Tjd{9vN;ykwQ|3sF!@}1`9f@))AX;sY_4sq#OQ{g{fge783|<p}{oz!iY}XvGwh4yI%xNxCg&}<MByi@5jS8
Z;~A%lTlkfqlE|ga~<RZ6q?wpG=PPi`yod`LZ9$JOogWzKEnpSiNka`u9f5J&tpX#3rzr%SZyex=+4-vr>xTFAU3~)FAb5@uHJ3I
f6aTDAJ0m8{p2AuWZTAP$^P->+{gP0IG-k$aPTLYO|vHL-Pvw4<Rx(hm@HidThLrv2XYkvM7nZ1hG#vz*B=v_C#B|G&y1SGX?%Dq
jFbfTe^Y_NC$s{(E4w9uAbl=HoUJ1^c80r!^QkVsicAq`h6=8r4cF+DKtfjwzL2R*zn}CcGR7uQAykU)M<pizEUci^-cf}Tn%aAK
L21NvLxGPc@J2=BukF#5m)Ex;2+(8~&60$vcUuC8F==X2aF;7omOfTPhR-5LhG1R$<&U`odJTNzBli2gw7Hqm@ZwEz+V-ilS%f@W
3&49nO-zFPF3vDVi0%U))N`X*ZZj+1!8oeTC)JggUh?k}wq0yezUTV}Rm6ZO?P$JB@0U}83d$@Gb?Qxr<)$%E<)2H(;Z>a}10^Se
O?)aND?M?CD1J72q6gl2j`oF!o0A#ZJJ|$DuxRuyqdY^BYEX*c5zddbyq?_j(2VdGw(-*V&5SgXs~4zBp}ICluc7V_NOK15M2OB}
uPBS|hr=TZ1)1b)iq0jvnsqjXPIb?+u&u03eVq*K9ZTDXf$i%GguITBdzc$AyeRZM*`Nywe35mB%1bW!k%0g?r8KI)*~=yKI*<$h
Q#BtYb=1Ib9?6}%0}gk0vB6HYmZAa$1boclyWewMa49Jga$NSjhp(Q;&^G*in#Km%LV9?{C+kpDImCWZ4rYT#XfXStXPi>H-f<9?
y{Yi<Al57gT5OxnR(SLfYI#+@4ui}P7QRXHM!HTIy6)TeT|Eh&Ds~Gd$D#nZcE_jUG3kzP`h~QVlPGqZPqOatGEt1A&pYW;69j>|
wEv73E-<P+06Lo3xm6r*fw`Uh@<VSHK3h?DV%TtQL97@9cp<Cx5`OGsGL3cnfDoUG$Fay6bPr;yj4K(npW8$7@{RzD=_xB~vZLzc
R&iI3G)f6NDQ6g|w=jk$lgF&nblQ319oYJhb~0&G$kp@FYVXvnc>{iz-}X*um`6C9%~K<+LcEY{1KPWXs8NcRV)xE<Gtl6Xmp0<1
ytV?_;hoNiwt)T_lWBla!@`(iM4pfCI`*G36Sc!v{hf+n6v$&JytE>lDi8qdX=v*IGA1$K*bMPpN5e=w>YFU~!jmSSPvQ<u2Jo(%
`RP&&KH%+;eL>AqInVnMC)%nLe>YXjKsFE?m6xF%b<NBqkb&KZxDyJTZmsvOBBoy9+gx&}W!-s^1EAwT7o?Zyst*}RHLYr6AMmEG
x@je3<m=;JDKike(U5J@j*e+-7nN)ameXGOR(D=9OV&^%r5u?Ma$yk^DYlT}B}F?^5SEpJN}^Ck)2w=L!~?eBl}IeqC?_u~*3!k%
s4USL5V$F#%uqbuxDK+T<Wy240tWBDC>@^Ne{hYRm(M^xHOq!rQIX8Ih73*5SVe4dH$evX_On2a@6{I?9h-NLf8+hJDA^HMWbom1
mL~5qP}r`>JHJj}X5Qd<6M1u%w}HADqIm?8ynA1}vDq5lA@!;EwO=`xo}NmFs<I~1wdzs;Aw`6ZOY7iXU{W;EEY|v~e%5ymUlyR&
9D6bDHb?JkgWhMz-=9XkARM$m{HNAvZ0rlJ%7qUWw%5Ium`YMEwtd%<J&>a)m4bOXc;&1vJ3F_&zmVhtl7}hcE&g9n_o;ci)$LGz
1)-ES(ciZ0H`O?Vi3wj)l`3TSG&se@=vlL`vq@;|@lp|%Zb23PK2d0TDn+?rgGV&(eZWLzb(Mdv<!tUPACf?Oc;~sp3)N3&VA~yo
;RW3e3D-yUF*!e5njEf@4ro4@4yY6%6P?_t9;4^Sup8~6)%<}_%|331ZTxD>ymLeXj%b=t<AA22nNp$RzL|bqmKuF&onP5M(%G2i
D~pQxBKpC2-(7DeBR*}^Q&?QUO?bnW(Y?e1sim4>mlmd(ABCIDnyC^}Qv0%$<}j93lxj$W`h+XW#Jsg4&%iN)YCSnK0NgO@sjzTl
xFA}VZ%NISIel0J=4xOk2rElb&($w*#=a2x?(sLAy873F`iJ?U;S{ZpKih3o;$Yl~>c=#Kd*;S!V-B6c)H5~x^WEAf2_VjLf-*H)
z(*;~7x*wLg#8^(sa#z!S=s22b9cC+K2zNlB{3kA1PDSnYQVOgZj)5i3p7W98lHqReIJ5dMlWYj^tWYP?N8=uaU<cN4KhEnc<k~H
jvhforsIEE*)}>${@q3m-K^blUYqt~akYD5W<u@`dWYnnoN^?ggEe=}89s|Pp^qvm(LIM&$*&me{*y;xCH;*+<3@%V9w)E6?p`Gp
`&cRlr06ZH`8|}Nn9HtUX2kX=n0zC^?!juc9T)YJpvpR*o;IUSL&hL4u+sYVa!m4}vdI0mJ^+ATW8b{3J{qr2tsdRa$!iW*>(mj(
9qoi-(ER{^Lpkp_s2Xm){#=U^N4F=O32X38h}Jp=@+mUoKlcY_9PVK<&I}kaY9@Zp;)E=HaPLQ<vQ?(BubZYC+I@-m0xP*(yRzy4
sTp{Rm=xTo7>Pb%hG4Hp)W^iG`>zC@OEYEru9m0Wd8GNv`}y%c!${h(5hLHg^~Few9i51BM}|R7zsA2C_061wxi4{u<p9PE9Coj)
c?;F1X&uy%Mn17};Vv2t{-&Kz18;@jMjv>QLwpXe=Nw0uqamb=$vxGaI%ztb5y*B-F#Ch_22TJ_M6Vyn=C42UsH+hL*1{KO>jCyE
4fg4aXl(VPf|X1cp>3GP>m#7Ifdnn_fyVo<;NB5}CC|6{(EYX8mhXLY%UU`@i|A$v5qwE<$_{pvuiecIUv_Y%=OrrfM0(&n3~r{-
i9!EOY;kQnr38fNm)*?Q=a=vt)7Q_TZ1MT!qZIBGRe?NvC{b$UvpW@B3_fkktdjde{P^v&b|0~9xiv(Q@U{Q&Jj<U?5>2Fb_5lwG
fPiSMW7@qVoon}kmxfyZ2v};{%)SAO574f|8QiE>ouuh}P_L@2$kIqtMpMM^{~7@ZbdER%sPT`Ykw=K7N=Te)ZG$<bt?z&r^j356
1(E;&_`4JHE>Q8f00GZD;P?Un=`5revBYQl0ssI200dcD
''',more)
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

    data=json.loads(unpack18('''
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T<MB>lw_N}|h>C|}saU&ram;)7I9PTcX|>qO<@*_95G^tGuk@&g!rCZ`UNmrbPPh87v+Z`q
CMuhaHv`yR^mNoCEIJp!ts=^B5Ftzg4#p+`tZFSFsYEYJ(i6<aR&i=c21iljGCLqY25d2Jd+=*in5<&oq?r(T*SIi}vwY|Xn&T0^
M*Ms|V)d<PwmB*PBRHK*ua}KN$?6&iVkQ|g(3^K3E5DH?{{L9ehpz)LA4xkyGjMTq3M8+!2=uP`7CNQkIYNN<h8PE^V_ije3T%M}
8`#PiPo7K<LU2)TC3F6`b{zpKeh<>d;0}<#M%?L~LQi=&mm5q?1)MYJg?n#}L7yAE)>0zt51_${0#u(~X#8GRuxd?k;)6bor3Mny
S*}?%4d7t+LXPMt5zESm$D)>^+z_L+nr%FUy<B{TGj{KO$Tyl}Q9d8olW(fw=f>TxxDbUt5+Z9=dewfMLm7&*pVp>xvpVN&(k(ay
Vph$=^c>GX^BkU!zY+i7FQ)=Rz57*eHLg8?A#Js{V9mq%)uHa4z=$L&2o$Cvy~Xt#{q6-Sf2wbiOo&66%~B7{WOoTC*hP6oG%nYJ
Je8!ob<Y;i5Bzf&s4vFOZ^7rj$_q~=njHm@1b{utTFTEv0aBbOE+;2Py~zx?!pzKV{gy6e!qm>TM9MuemMKZsS9F{k;?36?B>ThP
;AJL}V&qaRp}8MXTlkO`<g16dn;!6)4u4TAo3eHh=NETZ4#gN|eM2Pg;a0@kxqB-cTG_o~yK0%J47cVhX(8S;JU~Q5bzYu^MS%P$
83U{02#!7^dY_;)EBk<0B+_S=R(*uY_@7y9hjjm>pq*1#J;^ct_CEmWGgys_ixvwf%Z4II1oYQv04lwNVs#!4QIAsC76OB`NF^{k
;<2W5KXog3qEC-wl)#T=IjUh>{rY(Mw=!aZ_g)S98_dFWv0z4dCf_n=c=2U++227Uq@hFRc{hc6oSAVb%*gF-4wYDx3tok)+;4Fe
1{{)5=3K)eJ|yuw=bYi@?=O$vGgJDl84=D2gjY<>_Y+8tKXTWJvJ?{a{gdZlT(0tK*dBOrbUX{MUZ_ioUjVjpcMV~*DsVyE6vv)}
gjDfaaxMv4!Q$yCPx1aH)9(!Y5$Lk){E1IZS*y64FANkMhLWM{O{q~{8BMq2L4C+C*=SXjOE~9#+IMWEMVmi5Q)@faMKnPZLP3>!
mGk^}ec|cb3$0^}aQ&7PusLb6)OtoOjyP9s+MTS*?eWJE{Qjv1sL-|zIyTQl2%-t$0rn~nH~=F+aRRkh%7rF8yw|3x-%5IcO8A;y
bpqqf2cp^9LpWT|eZ#-Yfwa5+b?qz6kKNf7h;nc-DJ9ol?pC0EOJw{PBc^lL`hJ)8W+_FUZ*VG9gQm`L7XTRV#^k!1E;ezLG&pz>
jT7^q^A?p#<kz`R9a)bb?kkSni&W|m7g+vwqY@h`8Sk^^27ET5b&J^+!5S!*R<Z<B=d0&wLF>pUP)2`@i|dlAWK~JJ2Mwru!k*x?
m3Z0D@Ng^BzbTm?J)@m{%x}PFYfM5mPOhoFrgY6Vt;$LSYX|*F2ZHzQocCX71Q47vP+B{4K~XU-CEF&Ro&=HxccT8A7R^D+ap`%k
$J0HZ%1&{(aUuI+c-@ak>7Bz_QQ0MAldMu8?VlS~GbOK&{#v0YjxJ@O`$j8Y$}ua=Zx>1%QGmP<(R&>gInO3-gA}d#pcD5zbGO8|
OC33z1Se66319AB;ZcJR|1lXUZCD*D5J-On@vQk*Jl<`15St2DqXK_9`4cT7onTSXUITl$mSnKot~<zcfj?}NG}Re8@J9ltt3tbh
At_t*aI~8&{&mDXz0uz)OCga#I?CQ7s1Z7?u`ZC55a*gCFFtLDTiQY9ubVH3LKrNcW;2Q}%OFVxiNt<^wpNwi<K#*`Tvg-|QBA9H
j?h*peo8BQu}A67|FUe(^xcWA_fmyWv3w0wo8K~wIH0Ij29k1E4dU<5b#mAU_p(bhWxDqt8ubhe)cWGwI9)~Ay;kihg&$s5WqbG=
<JGIYqvY*o1#j)TzBy<_+e4Ue6~%$!mRxZb4J_uA4|_N3`+bbDA<gtsA6kb*f`tCZmLl-7krn5FuDOdg>nx*GQla2rj2&WU8x2pX
#BF<}(-~Mib+k+Y<a74a*110)P3D5DM>ihP&yX!{pmnyLUGn_cbQo)HRM?lU>T5P6WvH!M%e<ToHxY`uzMi!+!u{S`F9yESHN<^L
g@^17w;<o?N}<Pn=;m6Hdvwfo%Zh!H8x_@%*+Xql;;zlp8-5auFckn>iNAdtmUJRg!u_5kMahPuTP?PSW*~N*x-wX}G|422<r_<}
#&80E<;dfCL*1AJ{Kx(DpiF=%5p5E#3x<u{Y0VO$Fe966=DxJ`K>-C><9=+Ri??r%Zvs%*>jN)C*A~zRot}J6{jE4LwG33x3ARSb
65zN`@rwW9_l|1<edhSH+9HpaCmIw<k5+aP<na}A630r*m?lCAf;JfLTHz7Ef1tF1<<M%%d`D2F=_2c^*pt|QlWWSk{q4TQjd9Kf
GeXrkiltmsc~u^2^54PQZ(joh>4VopvWZX7s7Ah_pJIEwhNiWrp3>Ft^ta0tz@lc=sP~%ci6=;E5#-OGoj~NieOtaSX-RAA-?MD1
o+{Q0Uf)0~dYvt@F;+N`6)=YO$dErlVQBSRoH5-lyvJ{l?o(-RR%aNryM3*g=y!u(nva3QG+A7TQ1b1h_CrZbSv8#p(T`$Ue|g&7
9NUjeu3<;~U))@YH2R|X<^fMV$ad!kv&ykT2s$T^N#8OieW=9z54(SuST9zgIS@2O2~0=!6@Tl9^pyL-VeXR{X3NR-s$7;<Ss+h5
tvmM&_6gTLIY)u|SBB;0Fq%Zi*68fn{G7VPN4tYBr&>WQ|9Dzgu{pO>r#xrfYXC-xOKH+F6PRHaa-m`9uW4UVKx06bPXO$Wth5^d
EZI<e6OKg_->(lkxLGRj`<&9yr$w7d7D)`yEJRddglBDS=0qVfqOTl&LopL<e;Cm#7D8nG=n<(4lYqd{XLPW8Od8n?OvKG5Oy8f$
B$GbRpwf%$$du2xbQHbEZ)d?9W#`Q4Q?7RN_dk=~n$md%QxYBDVmtvX5u#Ali~hHia>+JyI9@!>R=x}$gXs(^8&{0Somz)>nyuPD
NUoUbZ{P!HVJPDuqSa7Ri2b2IYTR3HT>0R=+9S{--S;d#jgv73u>l1~6afV&v_@*NLg{~h?uV{LQc}`)Uklj7R1>5;!wb4(t;#_9
#&5->A1nMsqRsNu_G2t&*ig~NJnS8hkO&jSnx6tpwT@8SZK&*zpx9pijo+%9jeXom)tyZ-RZIF7G<_#rM&hPTBj~B$$7qnQG(>fl
b=SDAa{G-}<PFlREp9zqPGmn4{u%rN@1(^CM*f?9dF+#ZnyF_7Ih(hzeyd}9iKB_F+$%hQK4`GjLC|to*Lc!^F@WK{^8X5zGfkbl
@CtAgMB(pqSrqLw={~-g7E?AE;zt;LifK;_XSG;yBw;)G<K31)jbfJVPj1S11L7ZJ$l1Y}0O7U{J4D3T0aO-^B>2wCqd-<bQa9*)
Voc36mQoqTM&0BffX%~9kNBKJwc{lKS$w{GcW3p4sWPsOS#yCVU9L*AY7+Vo>f^~DCnt5DAJC%ycL6RCj8(13V!X(Se%;(CAO1G_
TDbr{xS8J?a-F^!7JA0v736Lg`xNM8y-I@uWaoa$k9qC`w83;}k8iat&Fi6sYOX=D#^I3;k1kNgOJ0C4uvm&Pu?Sge3$)c|uJ-9`
v;WV^C`?adt;kr&<S!F&W@C0iaNLR=tUM2U0NSW!zf<2_cbSUx-Hu8sv`^(_Q&=<B6+t9Jvj|=&d=PHisEKln_BX34rz&O_JX;$T
ig-|_<ZSoBvp08!kSkC@q6-64Ss|6=p9Z>KAy?=0OH!YmJcyTYSa2;qeuj}2>}dEr3p7Y?o9M%JcrSxy;;ke(ahv_2kp~z_RkR4=
ZCndQ?p(|mHESYjqiH}V<X2&FxoC^PpSvf>lj9T89&((|)wpSYt)}cq4O`PI-9ZkUDhMl&Gx!u@E@N}WaThjc1-9dp-44I<W2^uo
ZiMErSd$jg0;S7pga4fMY&j>SnN$(**tz+-gX9u;&}~JsWlI(_MxqNF?g6ZAcNY--M)ueUa*?YH*#|>5TKI5c2sQa0FHe>%%=5u)
WFe9hkIv?Q$;YlDnij0wBzr5AG*<C@Ac@sg7R1H&UD-)wIiWX1vX2bs`OOv`EMRE(5bQl7kd=taKoxE6y(4I0mR{Lp$Tu(`0?TsK
CX+6Or~$zza*t|r8x7{x&>N|43{2&kGJ2PB^k%IMbt#g2IKNn$uEHe_#_n3{vrb-nfqWclTC?UX;~AMTO8Lana7k4kqicL-9VMF7
@*?L?&eTVEXjE+FQd(o#Y^89<NP3;2U!WGvCM(|PCmq+$<S57c2Bw!JSdCq3js7M?AO=}p|Ir?xqQB4PYuId?l%M5SoTSc{F|=br
+2#C=Lb+P+Defnr*io60yzgi+Isp%uX7kwUg-5%n7`_r|*&0UKSZxEobo-7Gn1Pw%Ew0YwAbVs>JZkAdwOap<3D?va#ik}w@08s5
7&($`TvqlA$+*Al-eW_GD8)Mn>C4?LqgMD%6~eFG&5`ASUr~?do|M4PgI^4!QWF8DwX{jxRJ|IVb%RHC2^9qZFT18P;B+w9nP*4C
X^1tav_iZKz5Djbd=Lpb_%J?ybgQ_=)Dee824ULXC3<hMCB26p_;Rp-IfF&Z$Gih!hW2%PIHHV)5Dv?nXgI|{Mlo-}Iypq=KO@f!
SziS*;!&;aS^Doc_#_cw!ohE<&n(-<-aq5gOb}}@U^bIT>SXGPDqsequPkv7(`0LP_tQJ%3+()FTzh|I2_8rL-B*-m_D+Ux9`99M
cm1&SakICeyQPtoN169=YY+&GU56lA8zB5UVSfjMu^R-zCzt&NU`+VaYnitS_zu>B4zz#@`D91SLIay5m(y7O|3OFkY(hsPq{sR&
E+7ZsP!%~xgEQ<wLJMj)K?Wla=uSzSQ`oo6eNB}HBn(!u|8=SNKlQ(PeXTAtn38x1U|Z-QqMxm(v|xVHWO`uu(sKb5E48)kikF;K
G|J}?UW-~EYzu;Be&fuv-0;npR+ypYFeBhXM6hSrfyAiQ+SxzslY}-L<z|w+TZOlx(>%wHjTPt1LA#CcO4|!Rn@aVJWJ@0;Uc2Lk
=@N*M?O*#QYt?7mnnzf0QoJs#Xz}cUm8FpiV`2*dJ4NvEL`y6O{XxjgAJldt7Enqr#3ZD&t#Vt(oDB=*o>qNX)H$GqpfQje#ZPZ2
Bzw0q3eYnm5lcu(+Y3NP7eW|_#SXf|dVDqDy|PqRFr#kyJ>Ws8+F%ljD7A0R5xOm06(H?n*#IW7<LtrJb6=5l^8ppEdMdA@H<Q1l
R|%AmiRkhlEduharr4e-rpm(FgX<RMnVuP2`@6#;n}Lj=RH2N@*BYwbn;2&M$BV)eqfJ(&PV00!b>v<F<8k&X5(}d9o3rI#4lIRm
e(Cl(8IiOE_x|_9p##!xzc@jClt1<h-ZitweLgMK;h}*mwzV(*)#u(9rsH*{$Hf(R5Ds~4@1_K7K{{-`ve*{(_k{;lzY)vNTqq8=
9llZw)HnWG(iEe;S{PPY2C4>B$oaGiPqFvqaRF)dwU?LVD><bBcJ`@}d^YP_Ps1%a5lInHdHx!ZzpDK-lrZ3OTE&&8>eJL@<P-s@
M-If{4jtpbdp)ZpvsrLVl3K%S51-7M)P^0B(=$qywf-mULsOEpJP0o=zx}rU?ZH#~bK9G(g+V$~I`E{a_5^j-AD%X49SgM5p)jpd
1*o8RjWYxMR_tOzatih1p(;iG@Nr5EHV@fM2Gdp{_P6P<p$fFiI)pq-pO-PxHR{wZ#RU-5JwZZ&thMMr&MIz1>G8<v&=~*hB1<p%
<H7P+ERY9Ox~m@)ikm=AP)C0!ysfB%n2R$<v@e=2!i;{hW!c_DXGV==$(0zTUZ<+}%kBe~!tAbRVtGy|D@(pWeA`$o*)esO9(*3n
!E5~B!75DEZ=_1ct;qBh;DA)Ht}kXvGJn#K3>7p428hq`)!fFZ@J!VL2SFXT`}<-9J{m6*hJHiuWV-t|va9CQA2`K+*(FlB*%GQ?
^P1dDE$Z8iY+r(iQ2ucmxh|dpkUaIgI2Var3}AXr3R6oPVw2=4lF>8_LJk)@@{c{1iXS}nHD3p1ow#|En#(|{?Wk8Y5a=TfG3EjK
xfw;OZ>!P(yQcOV>=-9NUO{DErVO$*8D8{?3%1<4@`pb%1nz=_=K^uC@nn)3Qo?}3KWv$%F&3O5p%o7&m6P4<Eb>GXd1drF?@Yem
_7Afp-weu8;o}9z@*W9=Y_<wn?<ms6unBz{a5)-UrQ^eyZLT5A^`>Tg`S|vcqk(bFImlb}EQx3Ww!&qw=gnlWnLxo*`d}ds5WVZc
y4|7S{NIs4DcI@`zay3wtIU2>cJyYI1V&J6&kt_<-d$M%2gn6>F_9N$n}124%g;Q!(1fioThBW=cu+oStila5f){G#i^SFFpSj~|
Z_>n8SLI^rV<VuYRn%w(yS0hTvYyoV>^<(1$5#CES4Xw4<nBE|yV^w@hrwG3z1O*AAXH5E_JP+To)OL7%y^(F=NIJAQ{CXaesOuN
&94Z!^2zSWd0lpUP81w@#fDnwLmL}9?=DU55{j0Q+dp2Zqq1!jCz&C+T(dd^tn9T^uihxeV5CbyxfG80FuL(G%66i@mF$}@etxvo
SAtEsy(i~Xg>}Jyp<Rj-5u*iksY0-~=(AU0qM(}y4V`!dp#Ho4hMM>~o7=Z5=2|l^D3!%mSyTf2V6=zD3q#geguBis(3Q*vC{fR~
9Ryx7^cD%Kolu1Uz1%f18Df^S>2yfEjr^dSE<TNPDMt9TCYwg5X%Lw&P|J9kS^X$e*-?^bRck(TrQ#3zk@TyKC%Teq9fR5d`=SxC
O(th&rNReDhzy*!%iYp#UxIR|h$2F6fuNj24V)Z7@~uozn&x62KHp(VvIprX=~yu!1q|~iaOahJj4CH4pP``~>H^4q5WHA*dT2FS
$5$e4%9Ym=!7!yqZvb|Neg+?>+#rftV9?{uP-T%Ft4LPrc@+iimog~ng`xF~x+U=zj63lA29nHGq1N+|zfSy-1K*NQdL7^<sMu$q
a&Z#S9<V$GyM^mb=dkp44_nuC9ufJj?e8?Z={CW~cR2c_b~?$xR3}Tk#Q)=%qoP%yYt6nexS}}aRd*+KpQ_(ogQ;6HXxozVw~O6S
>+7Z_@;#;B*_}q4+bO#UMC0&Dw}FnHLn_%N>m6Z%>-NBgED61Zt0jJbTr;N5^uD|(HNBWi<JI*r@zn&JSBcO1vX@l=cN8XBzO#?V
xkTfLE`O=zF4%KnL7#>2()H4x?x|^QXpMmMkLW$ba(bj-wi2W{daWNrBml9tJnNjbomWRwr<Z&LP3vL*1?j23vh9r*P5-9#--fIx
3f(dgK-B-3_G(^RJ19c@<1feeHMYLgRO|-$%C=a>$RwcLXBGDW`_F3jX{Lz|JuFBD!}~!saTA%R<ssrgVuO;RF;lG;2)C^gdvgW;
bO2A!V%%hR2Ao$RA!0#?ayV+F5mllKZ&*JCRPlbbmC3mJb))cT4ce-PXJBSHp4vhZB$VuKlCVUEyJ<XsfKC7x()yT$@uQ0l{M?zl
-I2gSAE=G*o|4&)d2EhH0k5i(keK&Gh5CIxc(ibFU(IMP5!%kg2)n+#R>L?$?_TptaIDoS(iZ9iO33N)k@&zDb{)-_W4H(uH-0FU
GYgp{?QGvU!k{We5ftE;_3TkCb-5DlSAM}3bM+0;+dPs=h}uS_)4XL9Cdqxjvw8=)p15L7$*D<<7l(wjK*fSJ3vf6z^rDo|u2f`U
6ZOTo2T-lAnRxrP*qhMf78$9I(2T4F-2Nn1f2^3FVQ`2WiPObi@{0wxJvKQ{mB=rF5)jnHcWT@8bq4J6Q!dNY;czV?*~Pemkz~rw
GAPsASjlJ;MChf$s-kEoy{o6|e6R9pUQV?HO2;2#aFNl1pOgdf>|WNV)aK!@g>LsvO}0G#Gsu|GJA7st?n(2(erSQ)_e}AcH%#~j
fi80bo+K8ESViP89-X^pMgZ1MR{hxZLvktrd!(c&moH!#^x*4<EI5itXqToR&Jfsk`Y|h%!)Z$1c{F0#HtxP^^$CGL$b>J7zGXox
LiHN%Z!Gi28}anh^(gLTF@i>YC;tS>Aqzfh28h$!houJ{5>l@+L;?bSd?KXeaU?^>Ga;hWyxYY4C-bUo3y}cOKF4LDBtJu?*wcIT
L*%1yi@gT-;8+Q`T5t{GaGt?rG|uH|{EYq_1v8qr2B7lwW<ahK$jzB9sz-|qE!Jv$D4Y$#UIqQ4CpQVdYVY~UwF>(BBs4e-@_u_Q
tsHCb!YNBkn+`Tmo>s3ze6^S^!f?UU>oD9D$u^5UY7mU0LzFUFb$SAbuNa%x)D|Re0@L4a(>e)v%jthFrU>?+T|`V-qZAx;%%26?
u*Mh*#Yk&;FNLU@Swkmdt$F820SK!MXeH$@rS78382Gn-G$+jbNsxI@1ZU%dIr;uC_)kl<<$p|^r2nN(s<j@Zink$YfKQppQ6sVc
U3_MkJ(LlC=dcg{r;JD+o9X&64gUJV=y5I^Zlx@1$jK>soU(wESlJOFZGsg)Z<f9E2qV~AUz_gt{GnG005=^bauDsmBjP3{BX53K
|Jsu4v<{5)Tjq7=Opb>f!$HbaZY<7TTyEo4a8(nzvy!$N-|jN2n;r|bDe$^%rATx}3*P`d-1O<`cTpsAIDpKru2g~v?Aq^i12DLM
2$<cfS_-tyz%h;w?>;UwNhVE$1V*1!n%Xr6ny4+HkU%b)?pbMOBEP+0b~Sl3aIiB4N3VYb!p*`Ko+T*b{K(vhpo1ckf*g%$@z%3H
UR2K>w=lN;=DAbCFOB!1`G1T;jP8=zA}my8E2n_JZ)u2pdkkdX%dih#_M-WxSI7u{e#w52h`rc$=D{GMGaxvDyCCZ3E$wLmXUNnb
+u<!-WC?vs|5hT@z|vy<gPv!TNXNPYgzKTf?fJL+R8?}E=l#&!|A=;X>CLri3Tg9*g1Ga7#HmoPXckHwv&$Y+3W_6G(#ljIn_!ES
x{e-D2?)6Qp`-?j%KW0%7vY}sZ+Dh}%f>zq#@`-$qNr;<f&W;p*<^_u?~Sq>GvKuYFDZx~6ADoHob?=>GT%&$n5DcR(ciduyAyIk
`kGefw$Sl*#F`pX+e2l+xH`w&3h@~v&}`@;t_6?YjDD42=O9$A<4&mfqt6h`%980MIfZevhG$n*fY4>@wzkCE7svnbdGU$eAG_nR
E#??QDFj;$t`<3{vfC4yHBt(u<3O#+@jZ18S;Ln4d9zomt)e_!+2QkR9f>0iIg5}ECA!Rw(ty}Ho-7t4H7xc8yqJy6NkP7SE%6h7
cy5J6N?z{%?xQY*{o|4<t)#j(`3K83-4u6WNZ>!qGBl4p_HPYYW9l~yzz(JE!HcKn>n^pR81SS?CS~#xAplrIL7&zD08e^SJ^A_0
^c4A>Xn*1$zi7J2*+cC+8efE`(Eq}2dV(Qa<As65TZhG{EKI)nUs;9|`fy{g5bb`|I{04u__o}|s>pUf4R!pzZ+f$c`*;VYg09YZ
=}fjpkhZ<SVbuD=6Hw+Y{@?2*eMww}u8MyDs5hrnn7buzmFzPQR1;fXfW-C@L~3Jc`ENqwme5)&u;@9agf!)j)S$)IcuzGj!&t>?
J{iU9$^4A?>a{9({^48Z*1hRO{T=zG`gV8IVx>R<_UsOMi)&od7k%i6jaW-UY?IqPVmYvN=!bI2odz%{*-8}cQ~G!inMujefwDX5
#-A?yPk0xqE8N8pacJGb6PE|QE$-o@c(|{L>T-BE8+vM0)2$BQ9nn+NagDcjaop!(6ak*WdyKy=mdVl$)ZF19CJ<3VZ$S*8k$${D
vIodJ$oDt^gb6uawakHsCmPodSszMdlDVXs*#qu0PmehXY4D%C?$7Rt+UMPYbfqrs<a_J3jt)}>3c1R_VwV$~@>Vftn4e_0LPMg$
iMD?o|EV-b-j9mYOGkqFpb2X+4muntT6|h>vYBUl&-lMY??v$mD>TnkS59kVD#FK8)K0Crk`rS-lWmBP71P~1juxh0&kWQuy!n@D
%OC>;ZIrTE<O0BTp=(gt4iR>3HTZ(dA!HD~c<y#NH-q;npFh-0R94bnBU<}5o07j#qq}-#XpJYM;xdA@-szTKJNdrmrNrlI#p2%$
(WEZ##!EvbPrw&-;yr3Gg3?#u$gd?8U$tDTAU71Y$-;@F4RSDZ>)>6>fklc{`Wq$6R*LeVqgSa2vrs}iHh@w50}{mb0qWf_9sTE}
qk>_v;WwC^kqGH)dlA<}X)(%5=n`(^Qb_!A{xKfRJiLSD^<b`g@GN?TPuWY|QeeSV?rjQZK)h=MdJI-ZEzh;1T)n!eimWFFwa^p1
3Oy&BjmO259a^CHks{tdzn_^l@b&mf7TXf&dABu)oK!`Ad0pBntIM!ze2IQoB;c!M|HhS)Sy{jLL7}Lpky*)NJkIk|&C-3u$CzfZ
2bDeb&=;5Fdbg(72&@-GkTnz!a;ZJvyVh2wenO-qP-C!h`fv`NmhFkd;xX^KdkK5P132=ATsn#M2q+_Kd38g)YNbI{lk8iZV-k+)
+`OE4jhJ2IdsPyOU5SbZZu0?)mT0Pg*wjsVz;F}jMH<?C^)em!!KYsDJ%5|$bB?8cj;A9|I8wu62ld(Nu<SvAkjC1jVmG4;{kNHd
_G!jb6KN3)!Qo7-$YH4}@Vpe*G2HAF+JP<F)#Gi{Ko(O(x5Z4^l^*qZToZ{loA5G&^`tsdHhW#4fL|%W$kvcsaZG44(nZ<X20z>q
%M-kGvguH952y20iJw1!c<Ymi-Y7v>Gt}4EDky$JkZobEOlS@mj}*UOJSr_nvtp-z1+MI4kGr)APrCq$jHQXZ&sE#dsZ*Ja=WNQ&
C1_`Xw*89YQ6t^g#x{oLd~SAu&!>2*;hZ@9V?81MRG#yDsYoRwT^C?y+akGS!<vQ!loWb6qd_+ib!&^`i5szJYcU_ceA!yctzvxi
YGa<KzNu+6{&zx71Nygy7#{8ha3R}H*Rb7kK*XAu8?%=yCO6Q8^-gt@KwT7d`SW{Q9GQG%TRQ<4U-&6~CAc40dy_t49kSU>Ynw^l
uCJKwL?ZlI8GU$T-9<Mp2#|shf1bK&J(1eNxeXFt!`UbhZ-nW>b^>TngRe8GO`=ISVxD)Zuq#1~j;vmROa!xXx^SdxCz<jiGkx#n
<@hGi1j4Nk!~z?u(3-F>5PD9e9bBIznm`%h{0f+A4psgySPSAaDHz{(H}owoZ$&D8v=!zoS$mo(IJxPGD2Q5{1fugss(@{==bjf-
z|=o98^`~Y-*oTK0#C2$=iXx+mkrq7DolN+)5goWmDly+$0rfr=Cb`ZGg1!>?oh{ODs)^l2h~2%;zgTMS(lD0iIr@kte<oj$g9?L
!XZ2D`&LUY3Bl&jecBgOZ#&$U&@uTV%(rq6Te)=yYPg662EQ2mBt3Hn1C5QPZstUnwB&DSB$r<I|BEQK1J<+()zfis6j+gi)cS_N
Wn2i0BjX3T!WlbLKUK{X*EJyungbEEB$l82$FAgtlO^LrtL-b_U;VM<3qH=K%K$C{3C@QDrJwFSZFNuP2qu8Bk;#(%APb63LZ@UU
mftE0F&MGjwf$oCFB+_^-z_ML<B!pL?0~<x0Ae%OVwg!LQqcR@3pRa7eX}2bB;AuZyOzD}!0%$m@`UoYu5?V&ip2hen(tY;_YG+=
K&DkGNU*9W?K==jPTX#|FOCS#yiz_7YBUpD1|s?dzl2PHG}@`(in4CX<H#jW`;uUc9da)<W2R-4fQ`(CKUAa>^6|fDTv@FH;}3vz
TSP{My`hS*M|AU-)o9;ZKf9z$380D9+k0`=)!xQb0v7H3=a63b+%rX~<()2UJDN{PS3!plti`!><H(M2pamIoo`ai$BF%;U$=}j*
2GS+z#k}B@)v6w0PB4`ibi)&rwUXm3Du{Y1asu?wg@2CD6^r#QJB?~h(xv^WfulF=wZcb}&|UsA;N;w~mZ^^?4^lF@hLSLgiy+fx
d^Xrvcw}d^0j9aBK~oZPc*S<QX)%Mw*F>EPXDQ2elvk_G^&R}IWJW-slDeddQpDJ~X6y`BLTf8|FSiTYHJH`)Z?t*{6DtqN|BS#x
BHmlGl9E0t;vyoULA6yWq^NtT9sE9e8<9)7^%{=W&1H*+>Fo<V=Nx4Krl>aPpntedIZ6Xi)>P>{TA7OR+RHcW<7;)?An~X~6%jLA
BQ4=oF%db5s{KT)*6z0a{~4Ch>+={c!Dq8G2q4Xvz>=QOkb-nWEvG0)1O?{enSS(w_*<5X$n;7?)$`Tojb{u5ppF*j0v3&St4i(t
L>q#gLGc!s<wF}v7j~)+Y|1DAosff|+s_pz4fcEd|A4#^7P=+5>m5_1lR7s3xOg6LVv%ymtBbMQQdpH-ojfnz$uXzFomYsrNLIi<
Sspz(X~Tgl(DwWueQTnWhrpkz&;8D`3ztO<5~Jp2t`VV6rXG@WX|}DBc^q)#0dWzWmW;Dulw`8&4KB+UHMZTzre;T_05yY{`0PS%
$Y2iZ1b*i7YHz7UEJ=NMPMok31sZU>4Mo3Ej4!)JT8-*F%-c)yhmWi^9)S$;EXhcM4jO%AI|96ZI1Y;Bz8KjF?7R$y#VFj`zo)qY
r@c~9`H)G?<VxrGmW|U~+zo8Tmx&wp@Q(NSW(EE($Dgw%8x(HPH!_Vo-r4R$j$%u^`Ayf*lp=l!-Z|d`Ar^PRg|)D1FP(i)o;<`L
b;yB!_f-xlcOMgD>OTR#hrPOYbU|A)2V!>NVJ`K^3W5weV3Q*Y?itLYiNROZ!9v?709r&N|Dru46=NJl#i=TKT@tT6s;nOOXwW#c
63;2Udiup?1Vh~gt)!ZSYq2r2K`FTBXb1a~#^wgKA}s^nPpa<<2JDpy;bYsRM5T;sosyLT%ZO@>cBGVWnO;@nb%&DtARh}v);{e^
(t6At_10N&p(6qwYah4B0Ipe%G$KFhOf#%Cj^djAUHBB>1l=z=kw7q2Hc$`hhn2Px*LfOGb|qH1ebtn-uYaYOezXz{y{vc$stcy%
`#S8xi@Nd(7;bO8rS)Ai!F5apz7Zxg6{9F`QpozT>}apiw<Sq_HPDPSa9R*A;4SA;(`nyVMTfoJai0Ge8Nd{;Kva<T8HqVHxyp6c
l~plkR#UD$ox9`_vLf)$5q!p9a&8`%4N4LNfm{bKFagkVjfO*DF!*8GBp{&LWsu^Qq@$cH#Bt-q$(voZyJ*c|4i`oKu0!DyKTxof
RX<h}W891NTCs-r$V3zSKsLMmPPtxslu~qISqBb+(=VLzmf{6K<#c^eWmA4zmfUZtUdN@^<=Z$X{;Go+ZQmftsKk}&F<z{`G6@QU
$fQD~5)|L0Ep)b=+S|kTw#j^Ki|2yQ#9kNyx<!|xyE%Y9xJNjqGnSKf=5F1gbna|$O=ca00h5KzHr={y@I_?O%HwBN+f0fA+9|Mw
bFUe$I@X*5y4jLt1>f7;If5mWoqlhp8x>-E7Bw8XHtXQYK>Vo_i!WGve^uObppeM-vcP~!MC(f-yRB|0i9e}0M#zC?dO`^36x}*r
!j7h%pc$`JnBDaB=HpQ3$5N9n`>l5RMn7xomBIJehq$Gw&xVgv4h^_lK7XP!j4mJ4709V$G1p)AhiCExk9X83CZQ>PD9lb^%a(;s
wA{+>_#G_g_3k-|9@Yi^LzkjXg9neUHMZV1;8LEzeExm&gFt|ksQN5!EL;;R{IDl-Ve}Ld{Lze5Xty_ZyXwgrX#lk)rGXmfM}D-D
@dmMpbb6hADvU{wt1v#DhN~FN2fmC`E)oYdFGCWg1%9Wvd2_u@6Ealf9$YeS+@x!J)DH%b&1bwjYo;i#6E~1IYG`w<u_{|`NTHo2
L1uJM0B#mH^~YOb@6IUkzx7~vyJ)N`E4JiOHGy*@>qJjli*-AJ+M9I<uEan)h*Iip{3U4)S*bJJ<A|){V9;uoRm8$$KsWt-ZbHRy
Bz7pu^H82|0gX?<&$rdX85HnS!58?wWs5EC%e*akVaTG@W7VTBJ}g0{=r=0sKR)n(qv~42PJ>{gHCwR*8KcO%nX}O;pjk~hC|^e^
-Z4y|7&JQkc>WK9G#y1^0Q*(zp<pmrSgL!U1+pQukb;T+t!3m{R=Hh_FIM2>)aAlTt~LSz%b#hs#H02;gVp-^SZpMi!KyENAc<0E
ncL-lcslR7(H+S`y-(RxU|&(m&XzY9l!&S;A5E3vcFK}St?MLpuAzptuD47DQt;Uh3PqB3;6A*vRFsm4g-KSGbKHcYay9&m_CJ07
kt5ng^jcm2a%m8R0Xl6UguW8-<Z=PTFp%qW-TbK9QZ<n9>k^NTTUr+4!dP&>dub^9FF6&qj@Bh2e37n<;apOlm%L6NgJIx^&+-=B
_~iI~LVpr$S87%UJI5pImepG<V`i|+C+a9l^icu}0i8J(TsjKD;%gCsf0vngIB02z2v>{)e~Q-yPq5)?P=b!=`)?F3d{rts;S~<f
taF+w={hpEsI9`|Q&rtp4yBD)0F5)9d6HK%dtMMPOaN#cwMZ!)F!8!!tYgy-PK9QG58y}@E#-?6I<oI{5(?tV4^Yz_>EGf+>rzio
-DJ;<>37CDCStyr9DXK67Jp~kYLB&%`abnuC#tHNo00CA6w0czLi+TDMfC_}9tvdxmbalv5xj<P4r((gOrXDBmVZFQuny<SkW0fN
W3KDBPYPKZ^fIn`We5|xCPh!cU(NRAfbW@VaDlW@T<*|DMG+9%NTr-A0~U8#@23H9X`&f9x}Vb}!Sr6x*R+#c7VsdYNA&auEUGor
x7>KYv$Y~E2Smlb?p&rDL`NVk#<F&fJ)}^jF!Tjv1Q}G_=u>m(Tg*?I`i7o6DcJEIvG@z5CQmKlH5{rydR`rg5eyHs`%mlEy>S4>
r!<7Uh98)=hHSpBvDwCE%&=0SqzU4cjo7f286HJ^hk2)iwl!&Z9=WRj+z*l%)tWp6w7~nrHj(x=!&H$15TRCVCoRjEbED1)y4^Fj
-Kwr$D)mFX-OidwUI!N+s)$mj#reqZceq$<g~W+}v~c8Krq;|CPm#pG5BC)x<w=uE_Q>&OJosjlds*uybz*_>4}<OFZuO)p055Bz
&_Efknsn?mGZM3EioG|O?cemiwP66QwoM5}^fT+atW6)e`@7WFDgsB<>s&m^<s#AQ>O$mR7C^{zaHw@xH>T%N_lUn5OoanEYlVPc
f+JiL6SThQ?V|ef?5bIogJ|;^ElkMB->Ok^iUN1p)$NUv4fI1<`$;PIAC!uz;nv)H8n&mlI-ou1$*bOPpDk?kj-~m^m6rV#!jE-F
>iI|+OYB)dSc94=4h2SR*b`tfse#L=@Mx~_CW4N>Es%K`0~;)LRZ7`}Duc*KN-)Y7dE4M(4v-M>82H!ZYI8)a;I5^sipWQoMY0U*
W?>TH93v|Yuhx{KB#&f(OhP&P@-#I>7*1%4hAekaLEsK(U(<y--Ba?kHrHo^Ti`$X!Zyur{^R2i5!x^`NwI#dK=y5^k&|p%I4N+^
`s(|id?A~lkXQxsrq4TU7pIn_!T$=wOloHrrpv9I?V#uv=IZrbE}2G^W;9iQ)zkn}^Sk~a?+uKWPXT%aO3v(xXlQ1m+=CQYmisTL
Bix@<w6m3;X7QWz{?F>zCy+#&=_A1MWM%<|%PrzD*=vrRsRC#W>I!m961A##u!MEG(OGG(k1YQ5@(r#s<xj9A6f8}B5*bM(VCm)W
EQpcss$5i*Q7mSuy_rj$o52FGi2xK7-*`L2yV$)pZ|lO-Hrj(7xX!bx_RwqbKeGLsv8(gS#KhDBXCrUx902zgEhXhZa`cBkqqk_q
ifsC)iSCgd<qRIPSp3NKZ8tVCI<PC89<oBn6T()D1w>l?O(N1nGEEgUso!P}l5zVh=P#a+@yddCdxlBAU+sxp%U?|+$No?M7se$q
sK_ovm~mGUV?q7j95*58oD)PF#lwL``m(nQ6jt8!E;cq?+X{f(NWu{^Impf22azqx`xF@1KIOv)nr##B4u?uO6Ai0b9GBO|rcapt
I7gvOTvns;YRn@3zOC;s1vy346?m&U*iZv4_j3!od_W0xJI;%;aQ%S|atAnO<$oWQgb&)0=!lCHNnF<0HxYw_RTZdK!&{Nl>UT%9
FT$ep_J~Zw)eCn7j|e;wfxLSDSrS=RZUT`37&v^yBNzzN%0v!$0&FC=rk##6nqcO+@pmSVzIV>41#K3MzA;qTRt?mP6At%GZn)|y
mpZj;1Ju{jr62*CQjcEdlx&yMpf;#y`D>UT;T9p{<%~SN1mJm3yXG)OL9bi<r4N0}-lmQ<q)#v)4a$I4zrSL@82IAYjf&_y>9Lrl
>&tQ{r{1Mcp1h^r9oUJIm@mo<<e~Lad;2~1V!M|OgmCe8-Wm!PEXU1-L5t#9FSN|jCv%k<N9dw~)=3nj&-~P3)YnS~6|(8RAc;V^
)3=wNb~59g2WUnGIDc*@_qDX}qY!0++_=RhB>b^3+}t=v>zH-{Z8Hm@%?<o84%u<BErc)+20<7qXophjU;FY8X%pSveT~2u3*>qg
N{}i@mARDxd*NKG&H@%*ymHS1(ai5%FJ*6`!7Z=>`DY#|^7T6*->Wj6S;hxllR#D7GGheS!GSP3c#jxeZI=ecXD5WDC<O#h{v4L~
7{IhlU5b(_+^Rh7dm3es>dc6^+7q5v>Gb!6c#m)!SUNWyU&Yevw*RC}R`t^qiX(&jgYclDqaSh^I-|sgO}zKY>)kyvL(LT-z!>#1
tWa);3dZm~1^j!Qs5)?V%g@RU>stPV<dWt98b6!6_fYT^Cl`c%QjJ0L{Vs17JFp^mEu3Ldh&ZzNpnf|zik^urRW-^+nlR9K22D&c
2ogyDp4UhkrG}sjCuS_y)!d3Z)I(-{+ciR>_Uy4u)#fWG-X53abj|~1C$M>LQpHkXW`mVsb`G+l{*640B`cJy;QE_2ao%HgAt*If
EtluEmn5`<+^x<B0&dn9J!q%8F;hve!zm|jo8`78lCwR)_#ej~xNUz8)7#c>%<O$7LA@ztF{@{35dnhEZ4&&HsYwf9+@5hP?@R(~
Jj6E!QggQKlZ%-W7$<&^3d{~FXEqQ#t$LC!jJ4mF#w6Z9hxf9=A|5q`@Yew183yrbW(8v9k{Ha5A<+nlR<+<KN<?g<6GPF<u#icW
lsVPlr$gS1`>VtcSuM)$brP|&os3sV{%hj%RRm9o5YBSIhIz(4dHJz!&&8A|gKfS5{`w{ps^sODZ4jBaFby}ir5i5TR#GkAn1UoO
ciKY~0hKl(er~2fCd36s%Ebti>gftO(lC+UZ)xthBIeBs>nx;IJbDDnz=Ym)VWmA@vm@6<QeK{x1N4<`#9B~dVpIadti=oG&<!(w
4j88g_mSW_gwiYChPF%!0P|LkdeH0>M>B5&M-%4B;(Ji(Gv7uXArCUcfcGzqAO;AQ1mhjKuG-hn6^PBxDU`M2s)%~rFRXcnX1iCi
`ojq25o-AGCzK4&0e#EJvYyw8oM{P(+r%h@^BMDdHG{u@6!%uhkdCNYYIR;Xo^&~LG_0X(ajBjq2yX%B4+25EkhX8hbzW7uF_@g%
q?y6}ugO;vp<$+S#nhO?RyIF-8L%r|Q)boO3iaefU68ULsmB&CYI36*VpfUC^`Sy(m%dHn<z%RI6aLJ5c`nMY99};gBy%i`XT{0)
_zPhg3iN#giS`S03<gCEr+YPCCBMXbcIz>$FMSgUp#GCrG=PqI!V9;NWkRaqDX7t{y>e6XI{P5YLJP1Wfo7j1twdZ*CI)SqA;&%o
*5nqTST!@Po#JWw|Fv}e`57GFP>I_1;C7Mt4v@w<ho0bvDtV8L5evr4t4zT6=%{<`5e%yI`s3n2VY(Wysbw&s@P*ElHBqpg#`g;m
&ohuwh2F2w$7XoO#k9(mN8It)a^BznZW>?Y@n~twpcafc&OKUkBl#JIXWPdCqoh2^c;T8>UML0+UlS-A3zo~xF|h$Ab48vh?UQ|&
^HN3zESVv5%1uW*=_!YO3?Cx1*6(ZXZ~7i#gHd2(nu_B>*Xn=3U8Ydmbb;^=XK`&b<sq;TZ6S)rL){^R>~vwl)~zm2i2vc>>BW27
ZJ?=W4P<VF_;B9nFOG!NLHSN7ydBprgQ`{R_z%Gbm^djiAjkA|$+=^Cp43$tbet99Y%I^Hd4{s)N)xO-q>%$bbyU`!IM}ww|2}|l
n(I&6b2HNmFhgB1`>)_9t1|$$4N+<gDmq<Cdn;%Ca;k|!JwRELQ}Xs7zfc~DD{FrC=`(ue?Gi;zt1O6xbtd)iOy|O~Oiw&`{&0K^
$G<j*QsvJQG+N|Ebfq>dZ<p>92<d0WgV7F=?+d_aBe6?=kb3v1W3WkbQ76U^k>QBi1(|vCkI?Kr?kA%?TYv}qmID85o5qmXr^OQ{
^7q81qt|uG-K7tco>^mAkN~nzPrl|ZgY~E#=qhYt0YJdC&NveZ=LJL>%5Z0iFd4ONgPjAci2GeKu|WC0j_Bp@UMf-WnfWl9Fk!m-
uVOzaiGXGZPaiYjI({kb4BJ_$m|MOyqo&mW4h_cW4Cfn;K~fnP<61Cp3;L;Ix1rSvH3}oy1V=9Bf(>-}3O^7NIcBgm7;@}*mAFuj
;=r=<zrKshGZC~WI0XRAz%}DOME9aA5z!9%2cY41%&%4MbUkh7!c_vBF>oN%QM?clg%J6;MG#vPHG3ehjsg;O0(_2XEH0qVk+LE)
)byMQq<WqMVY-Mg6J5r)sO-0kvtgVd70P&P|AiPDf@5=Cg95V3<tLqXGijMjQi=2P9M0-qU0&rinsWSv?`xo8U{MUr3zW~olXEnn
Aq_KaBqqjTZ2(SFRH$sDeWpnck+L0cQ(_0nUw{@_dPQcE#3^8^1vm&52N)fKNjLj$`vR#ShIqDIRN|R4P9JDM!boOY3$2?Ja5fc?
00SEFTLZ9TUa||nnZff^Wqp__oncYQbbFgb^-)3!g4lM<9e{ktk<Z1KiJ$b>n0pple)#OKBnCIGNMvSM0ou(72&z8GtPk8gkZaZm
Y=0?CKa=?{j;6b9=K@h+lx4%zb;<)oX7?oW?0)i$vLn%z-G@Za6Z_+l4Vb2t1Jo|SbF`Y_-)52@T(s^(N6+oS`_}1y{E}xL9ZI~0
Ms6unOk8lE*aeiLQX`wQ1&u<7#fwT>WtF=4w>q43wKN<{j*D835v|x$O;+q3IPZ^B#!R;`Y<oR4{hsI{?k>{l;V~7BxgD7T`n&$o
y!<4Iy@5d*n|ZaLisU#p0Jx-fv@Rwz5R$US+H3&_W<1s_1kDk2vbBp@gCSWSrFF}XCC91dT%7?lz;Bv<)%k6LJ!vZ?iWZg~&m?5n
qa>amlc~iS!}#)Mm~t`xBSt^iR5>hc+a8^-%klF3j3imKOXyJi-s|bJ=Xn}|81O_4nZ}O+oj5uzLd7}Q?}e9gr<|I5)y^}CQla7V
dF$#JFmo}ds+i%%fQX)58&VZS>?eULRs=n%<{?}_U;TZBw6<EQtP^DW9-EUFMZqu{pj@j$g2(P#g<Bfzxn){(M;ba!PV@tHNcq!R
0U&!;1vkOkw4(uM6xNDD;4$|UrMn+tXLG5|Uc2O$7_$9iCBD@Q8M<Sheaic&Mp+4;Z{8fnNvNvHafwM|@=F!}pO>0mYXr)KEKM6?
<Fv!#YBb95;{xFk?|%PxMqt`#*L0ATkaTNiKhoDldA3hH35131g8VvS6(tC{)HFX}-}=C97CY-7e_BM~_Y(3E<x-5tY~ej><JyT{
&gER-;QB)Jm}Att$d*54(b=JAKfgxTFM;{{pw>~oxL%be47(>Qy(R5_f9Z%^7iMwf3cn%HJ}1`{iF7CX!5xE}*tEsjnvdZ09zXKj
z|e=NH|`^VCb*-DRM&!h((B-w$Ylp8XgB)*<Pz`+84X*H=e06_xq9=AaZQgts;p%$qptwReXD39F&d^PNv6at#7=X;e?S_54wNk{
pR8vB$q14UL=jBhk&r=IsXh|QN}%;c=t3Sp1Qt756lL)Wc$5p<DCYiAn(Y1Dz7xrWKQ<9lxi}+fmZ5OPJ|Ph02w0NcmMn!#%`Yb$
KBa0&%3gA@_mz8%oz_#^UG7?ErhyaG7B9vxS<2rwi*E>oGJ%<He<`=d{_oaKlcIDyuCP8cI#Tv)J8n($BgHbh!o-96Q!t0#vLnDa
7F}E6=bK{wjP>96gF$^M3ahIJT!W-<-3obfgjvjX0iY{+&ijY^Boh53E@K&xEr9eha_ie0U-FEo+Mjfxcd1fq1EnV!!p@bCdYnk`
(^GuFjj@Of1A;ZDDm0GL*PF`IIt;_wdS{htFP|yS`NHSIxe0)E@0L`M31r&BX#sov`%|MM;wt9*ds~=0f|OJF8GHkMaqVrUHDBKB
;oX^OGkX^eSqA~oocG$Kx@8HO!H(O7qak1E3nb(htt!LKRwz-c!$plyn~e)_B44+}L(uc<DGMH?`8Qi$5HpkY;E(NrcfV=iP@&>a
luiwp=r>H?8M{u#V%yuP6(a3l&xEU}X*C#$XUxja;wdua!V8~MTA=X!Wkt8=boR=4l=sPQ0YbPugx^x?ikC@HW(xu8#;trgooJ;V
nBkL7!9qT_YM7MKRfn<}l|X3(KWIv{Nu_!`8k8rD!*UZl@5#I>`L>`QB<*rPHKVIA+ZD@phbK4q*i8qFJJt{3dn9wG237&lC!npD
qg8G@=?OU#N`Yqcow}y&UU04-U#!P0N4j^^?J!@Pq=g|QY`-d)tAkdtCq8pREbU}+BR`E-5%4ndp|l5clrRIJuvX@8*W+`+_kCFS
%%`L#q-xxoF=lhdwXq5ErYmz?$yM=#r@JZWOcO?*)9`G7!$KY7z5>LaTJEsUdprx35mw(xk!pkDsRTO;>H#t{RK3>%qA~F04-(En
7DjH^K;e5`_ZRY*xI%18o<muy*SFCcrXHRHu98b~>}*<94Yo|l8>9YzS~L(TQRHxRAT7KHEcv0TJd~47mKKK~%>RkOJd4jw;h#rM
)<N5;9{776X~%T6y3}6Z(V1`4L)DMopAR4~V9*KH#B9IokCdmQk*7oKauT3h&(Jsqm9O(05!~}$V<4SebYsSep>wB@7WeO+@pAS{
cC7x5hL=yB|9#F@+lzHo;Ds5KQ+Y74?4)f|8@U7S7EKTf7F5F_;gvB*(O4M)X<2Bk>@G-S1XE^yNcR(}D8Zd*<zV5Vpm>Dp(tW7e
%AtG-z(&$(vHCRZboj(xUW;l6`1lr-VFZtxlKLqa)7i8~?)mX~O$4$Ix#pxW<FyhCC!{WKZG|;^UquX|?}|c}hPE)<GJ%0#qAS>>
8?s`9g6@D4_ZgJm+zr{l`2PwBZ(w&e6jQG%UfCop2Q$kW_Sc!hV$PgbamNUoX}KrgaUyQ`18KcG_@^ASVCt~TT*RN5SH8AGGYAKr
(nA&+CVGJLnQuWG_s>;G`dkxTKO++~ihLrZ2KFWk!$@ARN-Tn_ObvgxQzpVm!-wZLKbd(S5)mK{@P7;o+MQc0<)S2J7~Tb420de(
42P|RyYHXBkyD&Wfrdnl?Lr+{I|>)-{H^DRR4Dto#1{rD6s@47DY`^Zd7_%Smcvq^a7Pdn$oLi)Aj3UBy2xH?yUSbcckXTn4Y@LA
1Nf?ocWuPRndPgJ9v!q8$wUFac=KSBI4}kZ+BvxDkd<XcI&Zixo!Onk`NVEXCYV$ZF%VJW-1V8Inf^bf2oQZ9e@zHjdS`0t4rRse
e08ph)$N*YE~;o8L&sY2GfM@0d6wkQ<^f{7BqtZ34N1re$v=#YF+Lp?sj@9<_BxrEJNUe6H*9T=u%FEnwwbf0IK>lT3UQF}(Mc}Q
{$4giq7}jJ>a@2KIDpu6qSf5PQMM^js@G*D*=19X(jX_Y!@G2Q^JmS!c7#)1!%*a!pAk3^y2i|Y=BQQ%kA?a>?c7}el2r<cO@**O
Vcc{~cu}NWc?#GIv_uqn>KY0R^LDGk{v6c+;jS*`x~6d8tTBrtn3fxf;nJj*m5~9jYHQZ_OV{+{{-s+Stw|y&wWJdTT{h@w6k9g6
b_a2_=mCM_qQrFCsaGGK7`AOizfcdYK8-=n0eHhw&=iz5k)~ni+wkrR(6f)oA?!jq8d`5Fu!3?ag?FGq8kLGe_$zjBv|@e{H>6n=
DX24<73n^$Ob{09`*iC>70^gNCL(lvzxAFk(9q3_Aw&|J&V(rs_7&`e%Jvi-{y(N`Onk*bJG3f9);qVEEOYB)H3CWSvVJG6CH+$H
xTZe<kb2yy7+6j~FFUc?D3G(LELPqqK1rh2@#bY*?ar(ctCl)f)HtXtaRSxX(bSH%a$2^;pY()nx|of3Z<KhZ&?iQ|ZR<ofNS#Ke
Z>)7Jkpa#1;t(ecQ)Qx4&^;(dKAZ`r1O;{v_`e(9*_!3{qa&>)_40}f53rB^sI5X>=VAxfh&+$QnLL38b(_%QgLRbBK@;eXaeQZn
A^=Cz#&v8z&kpAR3LS`-SKjaIR~&_Xf6HJtYWM8-S(g)c9`=T8oS%E)9Z7WXtGHus$4p#Z5WFxSK%(DP>+b3*-i%OdEqZPRTltFd
HQ@1Si^RXWuCusVW6aM-L#mJniz(>u&Ka{|lS;eUc>!o=m)o46^#Dv>gMEo=D^cb4lx*d!(!lU<P8~dS-`zriGSPD|ACUrx7EF^Y
u?q3j+S8S-C4*%zEjbF!;m$wGV=4|n^5+L^1X*N>w<x%ig<9-`ki-J1juuZ(Xo5Nlf<xaeISWZ|^}WM%@T=c<njkHUJ^cR=iGLF6
N5j_TdOhHrsE)^cxKP<agoCh|w`2}1<{J47I=BfgB(LTY-!bk-a*Sw+Nc%D~D7~akO9xn|J*K;&m!OryR0_(-3Cd+Bd0WK+B|QJW
>r;5mC6-zUIE@lbF$DN;hN5z_@CEhDJL77Kfa>3qB@Jw_^Tg`v!Y=_sNBRiNwKzAajG8n%Q(J6IKi%e=okw@lWO4S|?dqkt{32`P
<)-}G#f<XI8wKigIzn8S=Q=S?tAyK0g(+3kwr%*YF%)OvaYy12D|TB%YhPu-$eV^UpwVgJ&MlfC8UE$=)Ue9+XB!-bL<k$15c$yg
p}sHUul7Kp`-jQ5$B>mS@iKN90<h*5H7JQ*yo0+|mQdpVwg|V(NyxIciWB|*1Yv|GH88S{p$0Yv1FdL(Oc)@FbRtNFN}RaQ9zHMK
RAssWom@mK5fb}YXZMgP0R|>pLlI8Q*BV{x>$+VZKzD3#ns~_Nfy1}O9{TKsaDnTy8(W7K@OaCdhLHyJ<Et#nQV)mBc70UO4c@lh
r)GC_IKX13JqSMCr1jqA;!Q>Npe~I*lzoX@vpE6?T?hC2$2Fr6sAFDs0a~IdqVOBI-M=v%8vns+ZMRepueP*}$i<A?LoRaPTn3<M
J640MOJ#<v7xWO;UwPHXOZBKY7mj<PuO%gw&e&|Qb}=j$3to`^3{Vd})vp(05B)u8vqjp8mjE?H?H1wJ%G!6MKdzj7HrY}lV*EIL
plmTqz^BN+l=0(GkPx>&RFcGpH^u}*zenHybl{Iykuds?phj|^Hy4($W`B_f=K_dQxiF6uxpgMM^SuE5<wfsJ?xsfp)w{u4W(<A!
_u%#8rH(H>bAr(n?Qb|xYe;hcPm>4(c02U&x+*n8Gc@U29PSYF|G>Bs3SW&O!)c1+(UE)`C8`D&2dUt(_WTJ=2^+;Qu!d|924^W>
MDlQyRkSwIF8uwQi{p1cW(-+b-{&NVvYPk5)lF+f6Sfy`6Hd^*Qi%iPdbpGv0a|l2R`#Om#U{S@hz4Izm?y{!#|*hFG|M9QZN(5G
>^}ewScovx`gxRA$7U+iYf~>VEYsQQ?sG1XZ(Wh^_PD1^FP^}a0;`ku78k|Qc$h&0y0Hr+aJ$3{>$0UTu$r`EYEqr{)j7Lap{kdF
qPRb{sf$VT5@Vub&GKX=OW{lP`kG1$LJX@&^KV%|y$qyYeVRo8t?EI6nrNmAa)L2(b0<j>%^2RY?j0E}HJ^7l_=boj4^hRUnbiIP
bC%WHwNNOk{#~5>usgVeXe+H}bqa*c-w&0puijW!62<tIy1f-LrH}sBl0?7?krQcCrjf(Ar?cC2CA$IqC>_E5WRmU~JK&q}oZDgx
{)~S9oeLDBPO*t}x3<PF-{r9rSNk^QGG#J1Ya~Hs6;EMOovL_*0BWTg!928SzIgZ6js{C7q)V*oNBjBo){%a8lHFX9+mFtuNYu&S
g`#f~Q{l|$0W$cEO$YWEiX6J<#)qSZBSCKdXIo>1^Fe^k9A#FY&DD)FIOzG>-q^zshPAB`DY%g>x}6}?LeLgHq`#33lY~%lkE-hA
3m{mnADI9PF&K=D!6)<KCzKhpPB<TQR=vxf>ONN;JH)qG(=9D1NARMK7=WGx25M+`Wl9y^9e5Bqm=KCBgx~oE^^vcZ)bA=u{{pr5
9dnka@ucQWcZIE<=B|T&PSe7<bE+#4(P=snEVKgH%j*{8GUde@An`G?pj6&>$?qTE{`Jnh$JDatR6~aVRNHsWDgCG9FEM|EKTpX;
)8z<#Z@${TBJdlxa=bV&>bH|Q=aF(1Ai4{9-^*LROn_j)GVpg0zOyy_V*tmeW}My-yY%}_5OlS~G_2?4n&r%u`Oyr*fsCIVtr|>C
ERMG9yJh3aC&#N?5apSqLTsbiLgqLxaOfifwP@?ut_Dc~4op*LwbAI8v7v8V<ggbkwdz^i6N$^K>6+%bP}Mcaql5*RaB4c~E=Ht+
i$1>T2Asr0Cz@DkvKtzILO;)PB6Nj9ZEOM>lnCo-HLVJ5#RjhRr-D&Ik87$Iq7|5Q17tmTezcoI2BS_VdbjcSCRA5LBYdLu@L#$9
U`3QLjYrT#-BE63>U7u2IY1z}v}?sGj36;tmp#~lCz9c(&Wfqo^T1!rw279L3|?rHI$1MObT?yHQ8kG)$Z?>5;7~;=icUrd)#NT;
=<PxG_N^l3qL!UWLyX7bvTX{6>c7Gg(<H~bNqdV^l!>`DdQ^h=7qttD^~E{6y<V;4eS-q=x{MS*6S)L3el2LMz{C<dDDFT4b`>)`
L=0Yy8a3vhGeUh80f-7y>Vcm$xRTt|pTGP*$E}V`h!t()_Zhx27Hc!LiY>~5Gg+L|2n4@zucOjtss<zFYwL{}i8ocxI^$ut@yQdA
u-cCM-{j{zsBB9lZ8-=vm6EjK?|>Y%;VjNX;m1R)Lz*jtxqd<Oi%7+0_`EAZJ^b7=gd^!?qZwPS8NOscg*vGkU4*|-f539$P=4n&
6nQ10Z{1Np^ZHj7oxpR62IYW$Tk6A}Tq2O^WJBThvv5ghH-h&q72`zCtgXzl0GIC|rU(^PH$>~TK+k>+K;*Dk$Sq;lz_;tT_l!Rs
eirNnZnh1%qbk#jjWf+_Ru6#gi8{}Qku#aHM`KPAntI)WTC2^(6gg9m_0I${7Zvw+P^GkV;z*L)avhJ^S{U0XEy$;6N_C7+A#(}f
jgu3HV&~rT9!Zgrib*dwzPrOJt};wMe_#vUm4qkBiXG^4Qp<Sq^_?d+U+(e<)AGlYEhb=QIfrjx>HKoBz~_I0QKXt0x!1|OeE!!S
Y61J|Zk(G|fP}de7e)5_8@AR2PoExG-K8-C{VMO}26-9sE4`XPlqEK;0kjM~@1K^iEY0|cZ&CW%p;uQoDuw41>?w{a<8Q8XoumjO
iwpWg#1m&Z-JTA|K(0;5Rt1WoF!2GXJ~Hx`jGPtNk3}$N*)kiWITVwLU#s-&qY<1En#?Ahb8Lu<`I_IV8}^p%76LuS`&~V`e7Sk#
?znNOnZ+*Sl&dxE8#s+W)2M27HI7N@G>Fbs=|XJxzRs8?4fmtG3w{r=LRFbSbnOuc7H)+d#XWC2pIvp#6;d3fWtDfgG;X=&yD}V+
cYD4v>Td*=w3Z?$bK0!7MMcY(%*ybzqVbOVJcAX6IIo^j=*aK|xNXn8Y^gQqG7t|EX7=h2(OKBI9R>`4JnxLg@NLyE1gTCb7(x|h
v>sh$_wsWQg{9a(Q#guV`-n+hy(yns0Rx^R+~hX+FK2!t06T?QXsLxTpBPVFZEM+z&vG&RUB)@$oS4|MJ|3Op#frG#QGe|?qOPBn
HjJ;6$Touwh8Qo$l@gH2-T<7D(QS=nHL)_}e^HM~EJWM12R%2lwy#2h=bE2+{#VZ5e=myo)tMyXhWsqD>z*C^<(>Rl!$ZnoPy@7C
tpU-ZaPl3aFlL#v$NY>#)w$!pzp{IpT`#iUn!o=pg({rI4Xf#{tq$muSdnUVJmd%nADG;_bV?Y;M_h}#H%d!TPp9b=D8uvl8GU&x
SYA=Ok}<{ENq=4{l@Q7-00~3(9-cML9#;#g$x}K;4`^v}efDgJ7#Db^VNfo;0ik_f0Q>vY)9d^$&0xP8xsZI;8X<3x$hWK$HxVt;
ONCBY%`wgPBaP^QN@S(-!R9}ekLGQp6>Rir;1sM6wn0H?RX<*6XU;Zbjb;Tcl29~JTkwxQ-&|vzO7TtyMe{o!D2MAru$Cd^*SEWy
dY-l0{2|c(^5GiM@$0ma#k9U#dpo}Q?cc%Fr(besYW(Ebr*-Ef`yZJhB>sp3+HcIcMa(>RzJ~)Y{qJ&YYxAN=FW`M6?D;qh`brcI
&Aff|e)awNueSu5StYG-up!}3_rTEPQP!Bd=GF+j`nsP-lVEL1H@t?qVj$P?Ns_Mm$^+F@mt`ZU-EDzq&Dfp)+NW5VRKE9&T0-Fu
0wc~c2VSy`I@3%P`o_Fm#0ofNi%rsE!;5v2bYUF|#R;mLw{4lVis~&tX-GE?6PvV1VDOuKWzUL{%HiUeWx!Jtf3{d@K33yOr-CjO
NikexcfW+I)mv&TH0wc)sL`JDi&xAm-PmNLCVKhq5X2h&dy<Obtkqb>31sMb!TTTf=*`}_q?U+LOAB|PBg$f`!Gqpn;<K7!?Y@_i
afvFSRNX2tV$1Bid%uJ{|C+D-hzNGZz9%BYHGk%QVw!3rf`a;eiZ_aH=o^EUAjaX>E&1yqtU<s$M$oGRE#f3aAdhQwQg&{`;37HL
sU;NZI%J_Z?Nph+TJ|g*ECTIdHcl+RVVdkju(&x4BO=`?B>@GL{72M1ilaY&oGD4Kqnn+)NH~h;)z8sZA;U!i<xs72DKyms=?R-a
wEhjA5`V_d8do7J`XP|R8D3{G;{;6E^Xnj_U-g+;NI(=yfw#<nv53p8G}B*RYHv|(++Whi9il$O(8&160UB!25wvB7960OAiyMip
B`R}N(`!I5RflB91r5B@+KFae#2wPaYaN+?S`SibXrA$_U)d-s;ML3-&i23-$c&YYG5SnjZ{l>o2rF>2n$eCPOk$Dkg9G1T+wLQX
Xd^@6K5e7p1Zd%~n<Z4w&~WGqnZZ^|8S(*c8!{fc^(u6c%Xp7dDxJbjF>jbodsgYd`j^IN@6{ULDcY<{9<!YmA|sTFdy${D@S>^E
<qx1-VErHs)FodxlI<Vv52>I{SNMd*<1G*Wj2TH1zK#X#T*pNx7|RwR{A|NniTtb3?qByZ&+~HudTrol!-mu}8;aIyq4vDh<&#~p
*e5!0!93$hSA}(vwoRdD8aW|&nccQ1VSR~XDtPM(6D3|GXl6?^p%qey7}ye)($o`uBFJ`-&-oqG|7)HEoW>93GU_pC7jMR;?!s-)
{1)ktq(6iFq(CB!*_u0peXsBZ2m4g+ucIn6#c#Z>J9ci65*0q3S!t`-MRSF$2;lh)_!A2Ru`p@M@)4+UzYIZCN@1|QUBlP~Byp#u
;@Kb|La9&FDbHx8_SW1sJ8T7g@C;3qpeo?Plkgv^0*<tXJM(*`Yloe=<Ui7rl6NSJ7#Xp%lx3(jQ}wAV+4Wm+17A?)-V}sh?t`EL
gxntZ6JGXetD4<tb4}J1B|7oNQbYsW2nF+<s|t$XcC8eCrz7BTa{IafDSN7WJb&E;Te3?AvQK@VKKIad8+YU9Acs6TIY78I{&?&_
M=*;gO%G}FV8c>Ijv)C~Iwogb;e<b6#cVc~y1OVplN2Q%v9lE#Y3;R+E;$8xv&Gbe>wxArifJ@}Y5uh~B5pQQrvx*Ba&UIp#g%H2
fi^%<(*ZR68B)yco7zeirrxhEw)Cff37dC|I<7$%GX~dpAy$JUu84z&qSAQc2MLEnUC36*WZm@x*x#Bdg%c+dzT=0T-RO=UGnuR7
!1C1WlBg+f(OUYr3$_tg35#2f`I?0)3H#&q$VV$xB235|hN&Xp97#x?mi$Ca2jH#Jb0Na-9)EPr4E$44Fq4C5#P4L5D7a8U6$4d7
!Gt3P8$g`Ffl<<6=M}%<i^ErR=AuoN{CUNotP#MZ=@3(HQ`C&4B2TCUUzWG&9mlQI4>=>|xq)NycpZ-Yyky&s3|cS#R`FS_+FAJL
*zOLef`?CQYl9yF!>QQP8v+(>zF3V_xOpQ<fGRj(f2=pGSr51mh%XVZoO^z{E3%OYe@T9Pjh@j^)fOq$Yz1_OSGC;ZzJoi7#yx#w
wp-eldrNEg<V)t;N%u;paU~ALh<k_HGxYWnO}t!Il56<^P?MO`iGCHvQ?Un2cdjhq==;6UPTu&x!n~QVx~>g*nyWO;E?{ThYC4<T
T!K=<B9JLADF?(*&&?btWDB5HB>cmlXiFn;1Z=X`5~$F3ER&Yg*9unxES4WZZ*rONsjxgw$@xVz!YDfkyn#X^weTLZ2Q7P#eY9;~
SCKKnSwOzY&sz=kxZ4qpxLOvVon~r`V_ntMA__C_IqSJY2|B&|8O5*`*P@BU_!AlaWRccC)w#BDCUQ*Xr&eXJMJ$OSm#Z!Ui$FN9
lW$jy<?)J@ijrFe*+yDcJYDC>pBPTtltWdFJ?K`*d8k@STnLZ}tFvU-tlYcRa4`2U)J*`Q*#=)U>(F&mMe?i`3Y+_12@mRg6&=fF
=GZsdS^CBC(yAW+{CiNgtuTQfYqP?xk0AdpkwGBpm-&jWv?7<Z{X<e6#Npio>AJE;Y}D%w?U6}e@ZAbxs5~Q+e<&1ClLLcoVnI1Y
o3nntUM;Nl#@Xikg!2+Qe4Dgqlny9r<t=GIWp=Xok{+IqWO)##uu9iAVtioDSwGsF6M_Zk$u>w^z{rp$$`=tzbEXLKxsgr()l@`y
yZUONj{P(Tg^0?US`nXd&u`P#899W=qsSNTD~;LLdBw^AS28{isU4HrKLEOo82cVch%B{{ms1yliY@u0;`KdQegJHfkRCB0sMJ1d
{+DZ;UXRK#jwT-e4DvH*2pQ%;wyosn_gdZrTVh3ib@ak6Y6UUhkYqXA*)EBWThuM34&ht4$BEIy(E^xbP~%%3EvVM3NVosyOH!mb
L9_P`!+rK&&uXRnS2qPYD`T`S3`W+0!_A7}dgH=;MD08jW#iJtQy(p0KbZx1ZwJdMLVQ<~F9S;{X>PtS3l?nqCjs`&|MV%iY!tlQ
EJKJ6a2F3r&aat}#{?AaXleMItq1OhY!Jhm*%fbxaf>c&bhKny7ChKEK5LbuxBeMro})6$^v^(QySU-<CJ6V%&wDzRpcl3|lFyZV
ek%VIax$)7lA{SE?ewL<<xoLofS~{u*`c+dI*J#x`evejDzUS_<bvR~bfbuhst7E61yLA;NDp0z$pi-_xS39Gxeps4-^qiD&?Q-}
o*3aol%aT-hi)2&KxHiD1_`B4%}Cck{N!#e7?k!0%=ULhFyMj$p1j}1&j!L!{!He9;DseB+iGyGCwi(R{ak=g>}o5}jJC!9gm7WE
=zKN5Bsy6y$kXEwAJQHsUlei~YlO7vn^i#;kZNogN;!>$^cH{vvq?q;N`$CuHSRk=^$i?yhcl)b^TNgxiT6(JCs2|}bBB^~_ZC$g
rO;aVG4%q=haA_l=r4#c#-pAx+`|9iKLG#CuFE<cl-puoX~L;~%fE0CSxV5QDz7;P$xczZk6$Mn^jv?tFkMzC_fhR%JRTXjw1Bu)
(Z-L3(jf*^rLiDH3YPLlIxojflf8pm3vCUlwT8?U6X;o;C+!|g#_mw#J&9|oxUxm$cQaaO`B91Zp03o^5P3d*L+>6a5fukvJ_bOL
P3@#FixX@+^d$g*DkqzZpB|2m>Uq$JeiqxZ*^cS2m)tp){2#%2E2kqzqC}v3!g&kW_cp4w@ZLIZl*TneE%tsS2L%{`ZOj)tvyoj|
Bng7?gG+9iH?^_CTBjumnpvJ}=U>?#sVKO@qr}@*oPD}Fvt<*JGbxGq2&t5KdU`tH4-iR#IY<XGCs9JR-2~xT+?8hdiMb}0s9@>-
k;32c52HgBFbmreyQ+B{?-dg5@)Qvj#3{m3iN5fn{U?aF+6Hli@Raflf4Iq2Fjd_PsCDv{ziUH0#v4Vu+u;@efvP^|8TIgpW%bS-
r@$>A4T;LenNU~vajLhvRer1mPRgh@3hBjo%+ANtjQb`-ZhnnAWs9dJXYUW`*mu^w;+q5-&UPDPBqw!TOq=c9Tr%8IlI4F5YJZ~#
+;l{G(V&?iHEm1Exy_wQA6ZH~sSc-Eb>xlQ^KR*$$>A;6^}0xCq&|Z$M<9DZe=CCe_e6}ai+QQe`UYCxZkXq4^H2b$q|?{gkuo1J
hHiRLF2bm<mRH<zRgKGqnP82~7I#2A{3GIqvVjfln&dGuk&Al28ZXKBQR9V%<DE(nqt<p<jj0Z;3s#C1>MIYf*!>z^6OWKgv$Gd2
;TN_EQam6gLJPr9B!)g~!k(OgbTBNCz#|B9BaZReN0jQs!M{o#T>C<Ua(y@1zhzVUHwhX1aL$-#<Xb~ij!%LnZv$Ep+V1bmgF9P1
rpLe4^z<1SmvJf$hMnZFLKe*{d8|JkQV%wU?Qi3c&XiDYZ$eL2`mBu@-+5Z#6-aIM=S4JrLsf`62oi1SGmC%Nx?Os^u}bEOd-*O`
D%|s%f60QGAo2C`5Q0HLXrlBOnfB>Ovx?uka$;+<!z60<h{fl~aL`?sxwoN*3bl68Nrz@0i-uZ@D8>box;x(RZOY=nQyuYdBL&QJ
3?LPbHV+w`N+q<L+jX|R+wvJ)(}`SW{3fl8+%sts2sc(#?YA{B$XN~lt@yvuV``UXbAW<J4KS!<A|yF*5-R;FN1v1YJx_L%mJlS7
w@YW6ZvL>g6un0joq5oh*1MhC_FOOr)t?d{8Al}1re4H$mjNu7x5fB%O&;R<OO0hz$2clT!M2`Y0e9)-@&~Pkm}U6qCam3|qb115
E79~vRt^i-aO>?V%=qPwt&}OpFoK@zuMT_MHuCS&%Y%_ZIK?LA@nqo=1nD=D5`z=L7_!UN_loNO$)Nh|o;>rNkj22ZML1V2Y5FKV
nHeOLIUY&XwsuRK$z&-}MX$I=M|O}JXuJ;tf>!Ke&NB8Lx+XZB>7J?ccB9>=_mM^<8|%f~rsh!)t8?h`eA^S%1#kGaX?eCIeEjjP
8(p(5fxPr%8y-6QwlQMn5u>%93Xd)u{q+SmXlOb*<U6+$31oYMIskp5iS`i@%s@#m60p<)meH4m_r82?1kX`{=Z4ZvHACW`0)V=R
z@zU5dmm7xi_~7`cP)`N=qT|VkFu7T-G1|%e9J7y)95I3nG*ymu<iTL&O?+;jAt>Sz}l@5B#e)48|JY9*{o|W#%!Fx1GhOs_uivA
!?C!smTi%V%iYbC8!qNXS;R^fT?;#DF*Oy?N6}-4b7j@CuR`Pdg+$;;Q&ntyO$;kn!FG}T8T(_+Ln|m^J9tlx4wbuUVubIzq-yKM
DsIjVcci)69P*DSNGfnw`6*_|Ys7@YoJ`9)p`Y7t(fh%*29e(xpf<nEkuy2HMk04Va^}fs0`FJDuOAO}k-USStL@u>Mwc_0SXL)b
W|w2N-6+{yMs@eyC9_sAfM%?s!>A*<JRpxaorrdjslKvFAnHP!V$&t&`Q6%e<yzxBIfKz=i4qW=Pa{PmUei;5!Xy9yZ}~g2^C@fA
00Gm%0ng$O&_Oa?vBYQl0ssI200dcD
'''))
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




# Additional thirteen-face tests. All numerical hints are verified below.
import math
from itertools import combinations

def terminal_chain():
    from fractions import Fraction as F
    def check(b):
        if not b:raise ArithmeticError('failed assertion')
    def ceil(q,d):
        return F(-((-q.numerator*d)//q.denominator),d)
    def direction(t):
        return 2*t/(1+t*t),(1-t*t)/(1+t*t)
    @lru_cache(None)
    def power(j,c):
        # The angle never wraps before the comparison, checked by second-kind Chebyshev signs.
        check(-1<=c<=1 and j>0)
        if j==1:return max(0,c)
        if c==1:return F(1)
        if j==2:return (1+c)/2
        D=10**11
        x=1+int(D*math.cos(math.acos(float(c))/j))
        if x>=D:return F(1)
        check(x>0)
        prev,cur=1,x
        s0,s1=0,1
        for _ in range(2,j+1):
            prev,cur=cur,2*x*cur-D*D*prev
            s0,s1=s1,2*x*s1-D*D*s0
            check(s1>=0)
        check(cur*c.denominator>=c.numerator*D**j)
        return F(-((-x**j)//D**(j-1)),D)
    def ff(x):return x**3*(3*x-4)
    def cut(k):
        lo=10**8;hi=4*lo//3
        while lo+1<hi:
            x=(lo+hi)//2
            if ff(F(x,10**8))>=-k:hi=x
            else:lo=x
        x=F(hi,10**8)
        check(1<=x<F(4,3) and ff(x)>=-k)
        return x
    def primitive(a,b,z): # z is abscissa
        t=1/(a+b*z)
        return (t*t-4*t)/(2*b*b),(2-t)*t*t/b
    def piece(a,b,w,x,p):
        q=(1/w-a)/b
        t=x if min(p,q)<=x<=max(p,q) else q
        v,g=primitive(a,b,t);v0,g0=primitive(a,b,p)
        return v-v0-(t-p)*g0+(x-t)*(g-g0)+ff(w)*(x-t)**2/2,g-g0+(x-t)*ff(w)
    def tilt(m,u,v,l,h,j,r,w0,w1,intercept,extra=(F(0),F(0))):
        # r is number of steps from the crossing, including the final projection.
        w,z=direction(w0);t=w1
        def end(x,y,isleft):
            if y<=t*x:return None
            before=0 if j==1 else max(0,u*abs(x)-v*y)
            if isleft and j>1:before=min(before,power(j-1,-v))
            H=max(extra[int(not isleft)],before,h*power(r,u*x-v*y),5*m*(y-t*x)/4)
            g=m*(y-t*x)/H
            if not 0<g<1:return None
            return x/(H*(1-g)),1-g*g
        S=end(-u,v,True);T=end(w,z,False)
        if not S or not T:return None
        L,U=S;R,V=T
        a=1/(1+m);b=-t*m*a;c=l*v/(m+l*v);d=l*m*(u-t*v)/(m+l*v)
        if not b<0<d:return None
        p=(a-c)/(d-b);y0=F(3,4)
        left=(y0-a)/b;right=(y0-c)/d
        if not(L<left<0<p<right<R and 0<a+b*p<y0):return None
        wl=cut(U);wr=cut(V)
        def G(x):return piece(a,b,wl,x,p)if x<=p else piece(c,d,wr,x,p)
        gL,sL=G(L);gR,sR=G(R)
        v1=(R-L)*sR+gL-gR+U*(R-L)**2/2
        v2=-(R-L)*sL+gR-gL+V*(R-L)**2/2
        if min(v1,v2)<0:return None
        l0=left;r0=right
        for it in range(48):
            z=(l0+r0)/2;gz,sz=G(z)
            fee=min(gz+sz*(L-z)-gL,gz+sz*(R-z)-gR)
            if fee>intercept:return min(v1,v2,fee),z
            if sz*(R-L)<gR-gL:l0=z
            else:r0=z
        return None
    def cover_record(m,u,v,depth,p,H,seed,goal=F(1,10**8),prior=F(1,3)):
        lower=prior/power(p-depth+2,-v)
        upper=power(depth,v)
        if lower>upper:return dict(depth=depth,empty=True,cells=0,margin=None)
        groups=sorted((cell,t,g)for j,cell,t,g in seed if j==depth)
        spans=[];valid=[];unresolved=[]
        for cell,t,g in groups:
            d=1<<(cell.bit_length()-1)
            L=lower+(upper-lower)*F(cell-d,d);R=L+(upper-lower)/d
            spans.append((L,R))
            q=tilt(m,u,v,L,R,depth,H-depth+2,F(t,1000),F(g,1000),goal)
            if q:valid.append(q[0])
            else:unresolved.append([cell,t,g])
        spans.sort()
        check(len(spans)and spans[0][0]==lower and spans[-1][1]==upper and all(a[1]==b[0]for a,b in zip(spans,spans[1:])))
        return dict(depth=depth,cells=len(groups),margin=round(float(min(valid)),10)if valid else None,open=unresolved)
    def positive(rows,coef):
        # All products are doubled to avoid fractions. The inputs have a common scale.
        check(len(rows)==len(coef) and coef[0]>0 and all(type(z)is int and z>=0 for z in coef))
        Q=[[0]*13 for _ in range(13)]
        for (a,b),c in zip(rows,coef):
            for i,u in a.items():
                for j,v in b.items():
                    z=u*v*c;Q[i][j]+=z;Q[j][i]+=z
        # Symmetric fraction-free elimination, with divisibility checked.
        prev=1
        for p in range(13):
            v=Q[p][p];check(v>0)
            for i in range(p+1,13):
                row=Q[i];a=row[p]
                for j in range(p+1,i+1):
                    z,w=divmod(row[j]*v-a*Q[j][p],prev)
                    if w:raise ArithmeticError('nonintegral minor')
                    row[j]=z
            prev=v
    def tests(direction,k):
        check(0<=k<13 and len(direction)==13 and all(type(i)is int for i in direction))
        w={j:z for j,z in enumerate(direction) if z}
        for size in range(4):
            for J in combinations([i for i in range(13)if i!=k],size):
                yield w,{i:1 for i in (k,*J)}
    def replay(A,V):
        check(A['scale']==10**6 and A['box']==[390000,0,65000]and A['end']==12)
        S=10**6
        edges=[({i:S,i-1:-S},{i:1}) for i in range(1,13)]
        base=edges+[({12:S,0:390000},{0:1})]+[({12:S,i:-S},{0:1})for i in range(4,12)]
        branches={4:[({5:S},{0:1})],5:[({5:-S},{0:1}),({6:S,0:-65000},{0:1})],6:[({6:-S,0:65000},{0:1})]}
        check(sorted(k for k,_ in A['first'])==[4,5,6])
        sec={(k,j):(kk,u)for k,j,kk,u in A['follow']};jobs=[];hits=0
        for k,w in A['first']:
            extra=base+branches[k];direct=[]
            for j,first in enumerate(tests(w,k)):
                if (k,j) in sec:
                    kk,u=sec.pop((k,j));jobs.append((extra+[first],list(tests(u,kk))))
                else:direct.append(first)
                hits+=1
            jobs.append((extra,direct))
        check(not sec and hits==3*299 and len(jobs)==len(V)==41)
        count=bank=0
        for (B,fs),(weights,ids)in zip(sorted(jobs,key=lambda h:len(h[0])),V):
            check(len(fs)==len(ids))
            for f,j in zip(fs,ids):
                check(type(j)is int and 0<=j<len(weights))
                positive([f]+B,weights[j]);count+=1
            bank+=len(weights)
        check(count==12221)
        return count,bank
    # Data header, then 41 blocks. Column-major unsigned base-128
    # multipliers are followed by a one-byte row index per tested form.
    header,body=unpack18('''
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;N#?rdR+iLh=`{ntCaO^*u4ZTp+z}W+|H~nvlXUZ1I4@SkeVWVPHkvPp)J~$<lT+mn!_2B
oDsRXr5Gy#s4(kN-$VhL^jLA(cOx0%pb~a`+~!FoI#nyh_^GO)=Jf+b$)2P=w_3$OV}n@3D;gCp5<4j3$j_CS+R^n3Q1~tLUxymn
(FFOOfruxb45AWHr=K8X;9yC;gW{{IX`oO|sTZ+StM<zVAW_7lMIgg$c%)6nMBgm}@}^tYNfv1DOR}^(A&2Xpfe<Nni1DaM$&-Nz
=Y{i)h_c4&N$5R>(E~Vgd{Ob*ir?K=(Nrw&-~U+)IRxnfx+Fhaeun^D#%+BWjpPXwlg|*$a$fm|;4*1)jN}tQPb`NHyb2FVK=&S5
brt5z#ii9awSIksg>!8~7Wf_=NYZX3nQ*fzOw3DPnv|U5IITGO)byANg!NkS$$=ngsbI*y;aX*+HCoE~^)TVR*on}o@g(FK3jz!;
@zNc}z$VvbHQOICP`tFzh3B#gYfDLKV_8p0n?l5x{s%V+b-TCeCn>pdsW<8s!wtcuZsbY|Kj773W=!|c3`M->XGWvrI^x|ut|Ifv
+;sf5`y?i89~uXWHB(rls;7m;h)rwY27}OR^Bc+)+d(7Z;Q3pbLRP_`NY4-M!A+mElwqmNx0U@@iwAsg(XE|ov|7gTDYit7g%1o>
J~wp`vXE_6Jjr*ABZaWBmhpW<@rlOGtmD~W{>d)iZbsp|Q{+nD;{@lbi0K+s$N5?Ek>j(R&TssXXH~LassM*v7<l#^a>W=41v=%9
Q&<$i9u0q?c9}gmjvZqC39ysykYWLOp_1auU5hd1P!G)qf_(<_!C|6ZCpe_=)|N4O7_U)-LhIidv+m7y^jv^2OX?A%rRrMz+`=pR
$h?SAEFNkF4QYm6n(r5al8&!;seD>WV_V!|?kl34{tU=4W-XbqS!RJvtGJ~%&jgy)3K^)^&NcT=qMJi<l6&(j$F>k$7vNK;1kn@R
MReG!W9<Q%vb+^WOGQC5m(VRy)8kUU6WebJ!x}m!d&?rP7UTs2OPf<=o^7+mx8o}MY-lpGa|RbD2V+9QZZ_N@k+~VIrabCuBg|9=
>~~F-#KNW)FFYC&Ly_WA5uiMcI_F%$!vy1NK)(ZS?!O6Vn9U|7_`1F0VFdCQYDl<8f=Gu&NnAqKtq{NTUoe!VFdJ<;_h}pQf*JNu
p}?9btso*i*2!M(fn|}bp9x3}L#<p|a;M{F?qJ(a`4kuY0$^4@tJwcUR|y*?pwEhx!P)(RHjg_#cjU9yfP`;nhaqB3v1znz@iXc{
kZm2TV+N1D1Nq10ylEn!9ZeWFpSa-&aleo;+U{oRzc#wL!|wUDhh+b4{<LJ*1@13)t6rNLW9&EPfudl_3|g~g&C%SAb8w!im60RU
GVwdwac(je+-I~d{*kAB>ZT}5*awA&OJ?63df%P6#*vm$5}PQ?5^<k;@4yJcb?}>KzEq8H0`9){hIKL@o#b@IdC7XNQgB=Ojzfm$
)^Ei=yaF{aV5EM96SBIlfN|3VLg9Zf&dhOzx{(9kF^?im_3=sASB{|9n{zU=3TKS+PK5J<Ky*JRba~s<CK^=`d(;|)3;4tz?=L}|
*^^cE?e8nlE(=}F#{&UhlH>jhRP9b4#-|^-dp(Yp98Zy50fasHrig;brbrPEF+5bpnXa05rrW7pdz5!eylwlqm-k3$L}7`<LMeRO
>9}P7*DM^){`{e$0yb7(t120sb3<)0On^n+|B_4}H$Xv9z8gdnmyJ;pGWJZp#M0bSXipCL@q`}3MS$9<NAuFq^FTcPC%q=?Y!XM&
VmNKY`dC5oBXZ8AG+iA_w7iI8k;7woTet2OPFdjxo6C?v{t|=DGl)`27UdoM_t3+L`n;({yB}q`I`kb0^~=peaOKOXH?HqlrSK^y
TqtxiThU+4$ZLM?^y|>zfo!cT<2Ze)3b00MaF(UF9)SBH0z)u_TrKhEQ_<!DY8w9m{!?h-a_=3G=GV`7G7G!j3HrX7SgDwV#m4z=
_E0Ob5*Z~BNF1ZG3cI0;?V(;Xz8?s4Zg3a_K1zN&JAuVIXN(YHHyKo2-8isY*RRum%N2<Z5F&*fc|D(^!--~ebvwS>H*rd;9}v;$
q;G3FOR<HW_m#q?sLq(TDi~QFji!C8d=6sT)2k=_Z~(kVv%)xq*egyt_L;9eSjI6Nso!QmH3UT@rMykgsM~60SuuHwyXvKF#&OW$
U_#*5)h^gk?&}B@M;e@qcjMK0v_@*vNrXMoTW)X9xzw$3ioX&C=>>dO|1@cx)xG&OUInO`a^SgpBnElm0n{Z7PbVV_Byo%kC3O9K
S2ccUf*puEY1A6j%;69-w0uHk!1Nj08uo=6dg{6#)rc`n+uRai;dT1H&~A$zO382RiA)ZI<h?BS*)frWNc?;_Bs)tdT9<@6E3Q{v
F^dL`c|FD-HB_d;%G!2(HJ~IF)d>di<n0-`^U}PmmKb?XKN155wpSQ%S+;ddI;i)q^jDOqrjAo25ss~`n*J125V!g3*YJl>)%jv!
e@eJ|SU)1BE(i%*2u4b+CW|^-wb|#E6o?)tF0MDiH(_v>lkoC!L(d~fv~1P?OWks>b0V8}uJIp%;t}zCGqsvM?mx_sOYAb7dLUS&
w*_v^<dd^2qA2%?_kN65tif@`8Qq?p7&Zpe$W(H4!n+Z-t{@s<<F)=B4NpDYlNzPlZyVPW`(>pTYkH$Jana4r=zk!1tGb~9=$UeO
=|_;@m(`K}D!Bk0H8xC#E*WP#Ap6^`G^pM3vzHK62d$ZWZ9`LMcu>aU7Q6?C^d-l25?YB9ybn?rkx-2Bo?5acAqMbfi9xEQlsNBh
AMafd@S9%qUgI~1Ys$7wi);8>IfYoTC2W}wsAIz>zti5Y2R#SSte5i);YkkZry5c_UdEmkIg0qP5{7MZ+3Ps|^R*FO2|5&$*EbtZ
2=UqEMJ?a2or|OsCU#l_&FxB$E&X*Pqf6i+v&t3tMuDU5Dp{^kTED=~(3UR{Jf)sMVODf?bV-fN<RRz(1b=Z3IIE%V)K4jb>nJYq
sVzArh5s-Vhp^MAM##aYr-CP_T3$AUez|dXg-Lm$ZyLtdNSpP;K;Nxl`3QTANc~OvkkGNv3y}|Cm-)FQ#EIE5@qEc?c9}j*c}_9e
^Xm53xP=!P$RxomRh8j~3El6}M3+wd!*PRbqsUOZU}c{d!j`Z-Ja6Dhn*?N^DbrQqj3<z``{dRztxQ!B=+}pp5pJp9GJQWHi3NtR
xO+*G-U6|B*1!e3V-=5HU_|j*=hl`A1<m(nK=f9i=>_+fW&M7L@b6m*ZFwti6Q{8BVQ)eIn{0{KPIVU6H46<4_G#}e{!hIrC0Chl
Wp#4yJRGkbc<7bllK`#FKD2Q@w7`W6B^ZCth^gAmjn$j3v5mr}N*~2jChTH87MOYC?ARNJfElxOw6ptdBBKwQb*9U7o;(WFE{GfK
%;y+Zz@s<-D!VfYE-FKlHGrZBdj#0y6hUyK$2djzFc(i%6zB?@M+?4I?_^A=%BozM!h}^*)8d)(gJv`j2;LW~S<-?X>mB<cav;@t
^n2&MHzgjR+Q*T9z*h_E=k0~K=zhJ>YKdyhmK@Ml-;UH|+{8<v<O~$SI?c&BMm_2P38)em6Y>34KbjVDbzV>hXCTmAz9ZQAG{%(k
3}E_YiWC_vxiguePsd~=KKl>o_u$9vut#c01Ysxd3bBA?NSg(b(g)KdoYX<;$fy}CJknP<$%z=3`?}9>3xY{<!zZm__HBl8BP`r&
*qi$cImE>PaVhfcei>)v(g~jJ?u@0#?WQE?U1LnxYsJ(n?i9x^8dT*WfmZn?;*+0S8d08g?ry=O3p8Eh9%;Oso%(;w%AnWez9Fe~
Xo_$G(khfi*UEyN1pe_iAU-+s%p0O2qr7g#rRyRLt{S}7J*zJNhAJWR_vJbE>5n8WCY74!MHjo)g3H`v6p8O8i>Uht<Go3QT908S
W*bu&k#wOr!_eyFKkwcF=#~`OD1MdP)i*}czX_K9ppcGyKAX1lAo(8V>w2^4c#$yQZ6&QYM3sFw4dz~t|A)sUkrkOa2dtg`nsL{_
%Ih+wBv?r~T61<!`md*1)aV3ylv7k?%XcMSti`aov7`jctK*L%u`l^Gc8y9#znxdqJ(l__Q6@on+K4`#qL2pD;_8{8X&CmK(>Cy*
mB%JXU<M=@LZU}wk&4q-e<LdiczUkh2nzQ!wA_z_VT<JeTU_h_oY<mS=6h#SDj|EixXdEAS3m{bqjo5E!>4Ggs=yFjX{RC|@q&-V
%se5n?~Gp~gN`ozH~VNX_!Y3%w>=OXI7k)sRU_>DDx!|^%XUbLbp-a7LzJ27XZv%y%3pdj@!()7OZ`~l02ez_90i<a+$HiQ_8@&z
krA@vUv<#G_qTTuE>33DMsTAUoG#Ziqli?IaBN!}Xi?Rhfzp{4qlES81FgK6OJ7Qr)y>OMdm;*~1<-HFcmb;}&2tA{{=j%|ri5^n
$&{(DLelxzOyw3d5g~6AN29-ij?B+Z_I+4cPLoTZJ2fx}l8)5tdw_K0RA)VDTM9z1RrKL3z07R0{*q)3%-8UiJfPV)xkIRti`<M>
;WFoD#+h6uD2Fc3OSY9pfi;*U`Y=*5Wx4*ES@zs_i~vD+G;(`M7t!$QSMjQ5OpuXmxN=?}wU4z24M2Sv5`M=%)`s>gEdMiXiUg>(
tq=(3d6~N`hNd|j#2AyDpT0naJRW-xjTAoDNPBN?`QmJ_5sSMMJ;BSA&a&ipL60A|;i*{W!gN0q-3P8-zO4W3EHly5Xq}s~Wf>4f
iCS#`*)*q67_$1z`W(7iuREM#Hqdd9#|=%&ozK*ZaDr(W%^NHr5wX=)iIF1XFZ0XYqUBsHz!o_%uQB!5>n`5|SXgMu$=8%oOzNYd
z7dK|0GCEBw;H5J9(uGz>N^91{f`9VpsE~mogoy3rJnIoV}z)yZ=l=_J=yPM6PV_LY=^%?JWq>k3svlu!PtAVJe|1t@vf3J_7gP!
_*)N|P7#nS8Y9iy18CDd1{<8#e=QlPoN$k<#u6i~+m(|!4@l3Tt)_T!s>51g_-SiSEGkS`iC?Pt#M?=2nr|pev7vkxz?}|q{ef4t
?f`SH_lr9-E$4-9V->ru6L}WF!=s&uhhCfVXZeUD*uthmqmxRBIKk!_YV*1ZWQAHG$LN!JLvx&izW!HN$AlP)0ZW8cu>}Y23<Yb0
`FzFLmvQyH2TD_zI<<NGge_y%l;+Xg8HhQ6f)ZuZqHatE-3+)bZE792{H!A_8nXWe2gPTYg#g$kc#R%5UZimpfF!IhUgSCZezlaP
1@;rXGjyXO;-~~-6}1_T?7xvJyNRhMhYc&sxEqSi0OVG1va+^rOl%)(s*pM$Y}xE@l<xM2&W8c>F9uMQx2)}^tZKRLl365LpcMWL
c<CkK)yj3IYhh0SWm{%22YiOwI>V|GB%f#qI6!T>{J4mgITcIOq>qI72r8LL3!LTND4>Y$cBQqa##C!&dO93So39K7EoH7BXZNB>
)L%+!{mj1B_h);B!ajpipu6T1iFVs6MmI5{8?cOwj)SFgF#vg^Jkzw_td9goI3Z1SVMPu)nO2t*hYxfR8RY;~O*(6a@_r}YM(#A9
aKZ3rg=6HEhL){(k>p-)5lUtL@rUu+u6GSso>T6if&0=(UUKX(G*Pc8X$6wz)miL&OVmXs;r;!yc`<x`YX)^KxK1gvS~9qVK^I4m
)l9?m_YER@U9WmC=@|dm>iX;w@<gb<O?)jP40Ii8Zel2|D}@G>k28A1Azuyvxa*Iib#Mr7(AmvvcLkbjBj;u$)%oFIZ8ta^n61(&
-&P-#bIg2)Z$1}<kh6r8-0?tsV91u^Y++Rqlqg}W8+?L|0a`sWZ+y}mPG{lVE*5XY`zi|5439fzv*b&9lA65@-Z>Hg?%XklSWjH`
0h_A3vW5XKc(RIL+brF@vODwrUU7zTh((|fD_EAW1+FR`sJq%wrLAca3loYYP`9_>g~J=P#Z;v0ojW1x+OHw6r~>bkCjWMPjx#Jn
%3LaGdn7hKJfD>y>{sX_S5(tCqS1x*^6}B<5sto7Y|$Z$z2ErRR8)_;4H7`*KJ%>Y!S?_iud`rLSjD?A&{XYLcc@hQ`@MG`kB&&K
rC<LYneKYRwHf(9R`x;G2s|9Xiri&{V~xt6Y~ZKjDE2kIDoGW76$0&bz!<a>TgG+id7(?Bi_QkGg0Ch~{$V6gfx)q*yQ~fPFUx0=
w!}-`s+YhY!rIbpe!%sxxH8R73_<As%zf@nICoNu?SSmq;8PE(o#uY1+^!ixj@gV?phwQ8RM4~k*j)f4@**afKT|cCA;R{OP%nPa
-FIw`9)z)>T*?-f=9$t7XkNrD>nHaHz&#22Oe^6?#k>@)*<&+napqE|yswaGe5RL!3`Y7#b9|(u+ku-h%xcwVAEXthvr=f{ggo>@
&QPq&VnG3&NB+yxU075+_-j4VCWn1D&<>z<R6K2I!gNoo6dh|-zP9PO1`;X<0W0f9`cT;N`v%9!%Pm4umJ*Ikis5+p`7D=Lt**D3
sn75PmV(HXphXNt9h^Xczsq;$m`cRb{V}U%m|+g<pH}Z3c#G(fV9jkOs59_CUpM~c6!(^BSx(*#$*KaB+{uJsG!swK#dUCr+Z|9b
@=m%8mWmH`gEmj2p(rzam$1V2uV&Y;cpHFz!MQV7euc$`Ff8ukh-pW*Z)3T>$qZ7}*p3Kfj0fX4<_Cx7<s%eb_|GH%7hTUV#=?OC
9O=w82kzJ}Sd@Qa(C@;}ojpuKQTPJ?_?_|G(Ohv;5@l>V=)qi2we&5xlX70uke1OQ@hAmyn+}p^8~7l~4|=w-F|C{7G`7tNE1AG{
{!>qsLRqVRaN;zeK38B&z2~vJfLAa+>bMn7o~B|S8Yym=v&XV+#Wgyz#7F#IK>xpIHG{?W^dZJpP_y5&Q+cRK6+R7Ye*NLC-Ob7R
`Ru{z<pMi*gf-yjj#YLF-$fJ6W=75ZS35o98-YX45CxO5l(YVUffbZ85vLjrPV1T(7a$xbT<V3{!-<iE>=5~)R3Y)l2Z-J6A*qXE
K(w9ZP!n^6wG&OO!l{H2VQ2u*;yl$;+cy`|W_x}>vz)@q{f>r*vX7)w>!#pQqodiLe{F*!yPU8n)*!6YzizV~xaKvy6C~ylum8O8
NWCIu2#TWDP`P;eODqARM?!7MAfJtqOUAJ}`9i+()s2`D7_OM2KSK4>LHbOKm1f+o5=52u;HAt*W*o}Vf27w%2=p&DlpSa&1g0~l
_D=>_B#3)S=H#u{H2XhwTWn2+>QGsGM3J)$-D3gv)+j&uDHXiY)m&Le0$5E9)7(^2>Nh*1iBRIG^YtRIxggEoDeMudjdoPk>o^W2
fJLD~qXca5H0QikF$+3PN$H>2JSEMKyfRzH6qrJJA`S%6?6Gc&)G-LdpUGM@Gi8RxCKv1HNI0IO4RULRR32VqC8IYwEw6AhI5oGz
6xO4_U(U9+V*qod8x{D-Eb`rjJ}Nh$uL8v_qOT`#WZ00ZsMCst5)4F9`bg>h+a@U3xdK2xxYEw@&S_9NcH~`q_Hmb$yNe$yp^%y%
s;wp`Gn96#xpPaPxAx=M_Ik45J0OSfT>LuOCVBFUvX0a`RSzNlphagIzfr#b6|ommpKHo6xR&<4PP{ZFHBLVid3a+KIDuAY;1W<F
W7eY2q!WY>k|am}_^jnWx3n@3OLS7m>ueZ%-Ui<`o$9UfZHauT@U<R{ZekB{24q8AfBRO<`d>chYY_mM)u2&Ej|>VALMacc?Wl1a
0^6!~c5Gn7eg*si4a!838dE7ewd*>-V4>ghqs0~4hWBf{MBc}z<;+8yWlw($Y*f5wqGz@kmyGlg0;L|G(5ozUH9e5m_fe$dH0rAY
*T#NY!v0o;aiT)#oJmx7)i7nud~3<eEJvU(mCH}Bl+n5fwLMEjA!(Us+;G|1_F^{*x<%`ZoH<9x@sm&iz=*T2X_}mO*vOtb4NAl}
lLF`=#EjNmq~{DoU&(~8zjy1u+#Qp`qkpAUd>8mXMxaT8k^wD2g%Dc=>&7&U4f_+nF+K$>N=Ic}T3*C>1%sypvSN+0&^1%A6DOF;
L#jLp>;|(Nh!-n{fH*OaOF@F6O3N2XT{oM-h0ki2)6wTNt0@Xfw3fG%1&2`uV}+7+;XDOp_yCy?Tzn`c9F!(brrC$((<hf@5v-vi
#Jm)wP{v7DIo>AJ<Co}(=JsdHd^mBgG#uJ$pm!p(#iZl1G$uE65sSP)Q6>k8!JDh?1@W*%uB{0hj-}iT*+&>E$eqE9^TXELmrpqE
1G0rpa7hR%Ne7Z7XQhJ$0><P%a^yi?AOQ1^MnDO_&~`EJaO&rvd$Pu2tkgG<>B`Qk$o;QMtR6xDKewP3ie_I&B+Ank+r>1-7peoI
QH)~W0HfC5P;bX|@E>6chR5z^+)1MCv)(VtG4ZF4`D{BqU&+ra@edmTTu2W}SY@VHsXeFGcM5iUKH?{rG~O3<R?FlZqcz2`P1~Y9
a>Z6=iihLQECPsY+|(L6!*>Q2%u(x4b$#2^h!2IgQ_bG0_`t{yzjHAmtt<G{GGPmgryIR|EvZo;F1(VRQ8?lPb}Nl-6ztQs2ln{R
ggA_n@3G#VUBQYST>A1FdN&wJ-0Q$3f3<~5w^M2Vw6uC>T&@%jfq;{CbGZM1EF#W??uy_jkNY(8JRLuOdMDGVOuC8B+Hf=lrZ4DP
3z|>KSV$0Q&BnZ`jUnuW;I{3#azdR5Yi(`*iG$tyUD#L`G#01c>YGN_!wSHfnz|@0pD_#Bp9n7NtNHrQiN{TJu3^*yPFgCNXZQ$b
wJin!%S1~?&;;~upS2sXCR#7uih~VOR1I_ieJ=twcmV0$d{`@&!A~K0byI=3*-7C^gk8WxSu>t$y{|l$2SB`kxg1zpw8goP430K?
J9V8ug@t*MSF27rpxBgYs&xAI9lES30HE`y#M_>TKVOg4q5<#-ta=ha^EJ-9&+T-U@~Jm4&3mbzUX~9-ugshjfAHMjXOv=euceTd
DFfwJ)*fhaXbMB|<mP$V@u_C!U7iThU%qGL4A+aW|B6<+-!x0Y;-UpNVFq+)^tE90@Zbn5XPrrPrda^%*c67-ywf>q+OXq|XN4G=
Yf2tfj$jDy1hhxH0|hq7_p<z6E_e)J-VZ&MrccHyNqEHg4BpC+kD}~Px1IO|8OA*c1gf9t26*OEopA4o)uuxhoM6Fh)(+8h(oFxn
=~`z7QYyv^nJn8g?~VMjF{=^Zsfb?Q%}2-MCLN|>2fr}I)R7{83*>biX*%T@@tMU8;v&_3RgDb4YClEjpssqyE}8rt6CBM=SFz$H
hx<uw{vm_fqP4PtSjXNbeo-+fwLxuVs-7@^Yiz3wG9b8a*ke}H$M*}5s&~DehNYy2STY*;6moQ0R4k3}q(lek&G8ZcS?ENY25z@k
rf!Pa=s&B{DdV|RexW~{<Q~|p6->nvy7dp;G(J_fM$fmA8}P-yKdA|ltYdQcSPgkT0pvyK_aYY(c$l71I4-?t>MC9qIRE4e&5l&d
a$p-4-BEBkD3KA3cAeAWABVeoFZ*@-I`q-jDY*PEm=G=WCeyvTA_P;pR`6w;Ptrj(3uuZ#_HV|b<a^QVss6)?lwhi|EIs4rwEO+|
59*BaBlpCZ;z?}5clz6zqj;7W0P4lce02)~f26?GNB1RBww5vVfHn6}-2O!Nr^y5EK5FSLa$mieZnUD5cudqocNwvZ)K%I2#BN=g
?x6LKLS?+Svd*TGouxK=mC0qYIQH{c%HhD9i;S!=hyJ-lv}c3>nl!AK3wjr61^YRP&pIO|3L4sfVs4R8#l#3#x6RFp%!3^g#?_T(
40FHU+^AB02iSZ3k)zVZWxxzHD_Kt%2G)sho%?FTDd5-9hqinIK3$VD&)iPRce~;n&R(XmBQW<TE6--fB>dQ5$)Vz@6PMb?tUz3W
q9m^0x!$9G8wAQ0^d%=$2x9D<k-QUjt|^_`HbdUx57zSI+RD|FSLPFMM<b}I5NQ8vL?^rGn~n{N&^ts!yKE3HuxT31lJZaLqJaH@
X`lePzGOrR#`aIr`)%nT#x>7zxLR6g8xRI>7JUJX0ydpKW=##gpFU9>1w%isY4H?Sm^wq2<Z^#J*IGhrH(@BX1YPgX&Ffs;fw9<>
NX1t2Amz==jgz@~z2SH?tyvI|nEpORft{sZB+s9xdEBm5|5->kzVL^YxE55(6XRfte}3fF>Z4nHu1c){hgEoOd!k7k=v2h+AYIO*
42ol!xcIN%P=|uVMTA7iexDB32d$G|#FcNGOW~NkiH6nSFXp7}0#x>n!Ikf{y%idXB7><-yr(8}0UlRzaeW=6>&q#K!cXhCqw8}N
>5QbI&A>$GKc0+9#dl4{21+5ZBeN!&t^0mg7m&*S#ur0ZYD*g%%CehK!$TB{Uk&;BxM=V@zWf4MY?orSJv%}lsLX`&xkTO6itoIs
BbvzQX09fc)0jmjxA~hi#m{`h5z-xAT5&g@jp`8n!G2p>fIW2(zWR6P-L~f_micHd=iAkkWKGBalfz=)>veK4*H?ZB<UAsG&hs7b
O2WmF^`lUYA^G(>b(RFql5-_q%F1Ki^uZD>^m)uiaBkM=XJkXtC};9Qjyy|nQ37k%az2d{-ZcT`M?Qjt`2Cmi{j|KxQxk>uk^`A#
GnE)m`aGq@`L?vZd8NJO1|vvI!L`Jihs8RV>Yul4V9B!DzH<CbI=fs8J+1)6^M^WIUE120{|{muGy4exl6Z))AOObOz6mivLKfN}
8OBE}hA&avb$VZrg4#E^XVxvqifRn)mot#o4q@x3*#v~2m<*(a*r$#JP<RUwHhIs=CnR^tH#F)*$F+tVS^|hbzrNZ`cO$QP&iqHw
qSNP2o{|2L%qmt5+Wp3es+`g`c<ZyDChEN`kbt8w>Ma8Q7eaT`T>)qCuMMx+sjYEH{HzKg-b}y{C8sa8?r5%eNuwlBYiL*w0&JyS
gDdsHg>iBRtN1G?xE!}D(JA~d;SLGAW7?0ySz^!{B}BkC(TuLe@ZP!Cytpo{$v$Q36A>#G!iBS1y-E%tXc=5<pA|dJ^``n{7f_QR
7bgQmoFcx5hUdlFO!=$C9+8Z>WeoS^*Ckil=lop6v2$j3M~9<((0_4N;d1<t^T)0bb7xlO1CZrulYB+-YmBvN3V`FHO$b~XP&~el
MeN7N^}Z%*S&aen3eykig`3*!*vKD@T}Lrmy$sfxy^#34_AhCiPabbm*k|H}=~Pkpc3q*-=kwJ&#>pkux7lx!nYh0)m*W9h=wt<8
2;KHY4pMPL9)O7%*Qj$!#hN|Qu~-D-r$joqXX@2vr51=@D4peP4;vlFk!(<!0O?-92d<bHnIZtJV~p&v^HfQO=P|C3QI177BO{ZP
Yfy_vrfqY-?+U}(t3`$E-TElwrHR9lp}Oxqo2b$RSXs?*+L5mT<vVM2{1vYgl#|s#<aEHTdzRs5FPTh+=R-iWf^pW;;t!+QXbNle
j&pbpP5O+~7A39LBMxJ2?H@wzL{GC~bW)cpxeX1oRg5gL9<qzqD&@JCK{-HjLK_HzO6I?0tv3zZLoowx(;~{u`fC(#=CK}xNJ>PF
HTg#eJh9ebDz*h_sEru#WzGWHE4AJrS^(q0^T6axNK@i@qDeBE{wy(9g=qvt)tu`~uOl`Vd}^&T?SYY88u|@k8})>JPYYPapT|q#
E<HnPXH?&W0MIhpUqcn*mB*R}WF8;3mjN_VAbN2+DY&{z2DhqzZkyCrI?-QJ*Hbi3fR-YLmcyULKFtJs7nGK9H8VzHPYRq*3KC}o
!l39fwUrcukB-aZZaxXnPwd-Qnm3z<gZqmNs~iJbEM*iBs07Pp9lw~L*t}?wwPKBnV*gtvbdELFF)6R}Cu+BT*<~rb8-SJ_w$mKa
FBN$iC4WqpH2dj8iAJen$*BHUr1DHXQRY*bQ;hRALK;3=3qo0Z;X7JPMPNd$=lm`zsd=m_y;4|Pl``^@UQ&9Su(pSXk6)Em(89lk
LF8`%EJ19PSQbG|gjGcfdiN#UTF|LCKMDcgjG$G*W`HnX*$=yoZpgPqCELDvZk@*mOndDLo`Z+|niYmltodh^gLE!h*)9Y=RQCk4
kupfkhhQ(6TkeHTo4}Qv(en2Ns+YTe_*rg=@IB9g+2X0_C-7-nvgLAZoRDJMFaP{Kcvn{92~^7;=5x{pBK03<UU$f`H7p0T<ETKn
39Sm=Y*7#co^Pk%aYwSHBefBCEdCF?;`v&aZp}Dq*pN?z-+0vp>>3SRZ55n5Y*WuAV<m~LWX);&2~nD;6)nF+@?`;;wSuWx?RNz`
qz-V|q?bUxb6D|eZ8?eq059-~Je(JEY*~Nl%eO-fZF4H5G+A?6z{+k|a@ypcb1EZ8b_eTV6E(^YQWJ~SufO0KU@}_4E=I(*&VA9r
a3h6}$Mta;{z&cnCs0Q{mV{4nr#jkp*H<=1OV=YzP#__i3o1QN0|)6P?jMusXYTTl3*8;N**Gi*2K^uH29>!2_TpcNBsIz^e0zDr
_pw*)T5fPKg%2}mRE^XBsz8Mw)U7apYbRmq5!UeOxo`RaV5y;ueGeMjjiSb*zxcK?RHmN3GWL1RN>oPcr<5TiDoHEyUz786=jfVz
Sx|oWDw%NGHeLSZ<PdR1w~E>@e{VQnZV}!%6-CX%p>lmi-Cs)Ks}&`Q8XGt5Px!qbT@aCDW-im-AELaC59&RDD5WF;gH4Kx+d|no
Bd2fkxK{>GBvrZnU_r0}r{@3$k_DQazDI6Mhxwb82qqhG?_GgP%2yO8Za?&POg6{-93)qjoA)fdd*JoEamK|}*@cOG_26h0N-{gk
yZi(te?8ZtIqSwNzKVw0ljwDH+E@pmE9D3Q3B1JXUKo%G&u{p9O~C8{wKqH$+`{(bPH>PiA_KiSY7fbx>&%BTdL@>=J1K=!3=laA
<~QYI%gdE27XB$%s~-wnyh`G`8LIcAVea58lIpfYO3Ox0YO~ZQQUaVq7FacZ#8e8S|3kkADE(m{Pz~I*Jhw7kLXC*MZlr(>LG@Hm
<FCikP{LS0nhEN<LoR<<G43yrBp3k+wH~I0SCAnvLb!B@rpzUTp<rmfMLwfq*7+cC0Pmge(X*ZK4!r}b#$f5i{c4r9Z4$+aj>22p
t;1RpnpYZu$7csXCT@Y{s`Ilx)1Ca;gd|~Lso^&@o0Dd~(M29>pW&+a(&D2S>?N8JJ`R-ly;R!weci)2eQ6UdNNbHiuQFl$mrIs#
kxx69l%ou8hUm|(Kh-cN73EIZqv#>v?;mTqI)M%;$G?Xi`=l0m{X4GHu}zxo&D51{%|hg=6Ij6(=VAI$y51G$qiUMe(9A3}M6N|m
lXk0fN*RfEETFMfZyyt85!141V_~eapJO}{({P*JC|ue@gQM#G8L9bCRiWJ?qP9%etp7D+(^$&Q$F&I&!GS61;$DE8rg3Sc>A>{$
W0m_4<YfA*rDpqe%?)(69t;KX1%$Hhtyf5h*kFU(F@cd9xxML5WeWSGK^vOLf-gLV1U*7zF!C&8>snd9XSkBZTyj0<ImJOS)WE#M
ms~mJiFC`MG*^-3MO^1vXB1A3q~7@$vkF_|?9Cf}>Zfb58|P2hgTy}I<7p*WnnNi4znDL2VR`4Ud?uV?Ray95X>9cDhf8}KZr1e=
&uToeu5;`itC?v2NbwRgV?xpA#BFrK@VZ@UnwOS3V5M~dnXw~4ZM(2l3Y3jBNv5w6kzpnIO%^s_V@*tX8q8uIWy?zD(In>u+ZG}G
KlH<K?OQ{u7o~jmL2xfVqs({)OeQh(rS?!*)!#gY)Fgn#!Ld2Z`cMEI0G2n003H|<+kM2OvYj3-H|`-L*f(^S4U88($Z19Daebtz
U;owZ*q)V1D|~WzF=k)OfX;ANthos4t4UVK^T~j`JV;#WdL2MdWQfVBYbKrg)ARy^ZfexL(3p5mhR(;J?U6B=P!u-g?hoOXHI9PG
?n4Etn}h9>z)<b!8MC8Ea}MaAsP9%uBkHa?n=@K{Qa#EWGiF~fc7b5q;+xkL-*F6mNmu-EVd2UC6s@mDV}Q?${^dl%V(=&yh*(eC
UDhtXgutr*I=9OsMdGGTC1vc?zIBzBZ$n9#^s9)SJA$H!qLt?)V64$By_AW-TL}pI_DDy(WKLn<$Yc&+1N&^?^&cQgmt0sdO@eMv
vb3{A97s5mWaboH?BS>G$hcKXcmw6EYn$N)ktF8@FvC@O`h38YR6>Lqp#71pJwCos5;%x%(-nXsrTcrO)fMw`xRNDxv6EhNAE0DY
IV*tWxC(*$;iQzal0{z5KzQ>{2V9N9;K^yGakHCE;}*{D$T>uRS2etLeuHeeuWF~<Jy%+2UU?h*B7purr)EQMl&a*7uNyR|s)9Ey
QGtIP9{Z%~toSb<^&R_Q%;tw)d0b$l`ZTJZza|By@ukmBX<>nb_G_w{4G=nVMhoeRBE5?3SDUadR(AW*%}MoJiT%mDmJ=NtK5S8-
o@s*XDcTafnDYzH7VyglT~iZZJ@1K+9=RG;M4lHWg*0#vp?w|IKyakM`n!Oyeq(@jZul$;GbeQlntAoJGFYgCW#P^l0ZNu_b+ITR
b*3XI<8w6JEX}{_zh)h>WBc%OEQ=My{li%ZOrblA6MKP=)*tK>+KwcfG33@~eOx>{yi=96UmI!KDn#DhdBo`)sP-q^u`KlQkutBS
UW=Oauan9W(oC2P0i4<&#7G{0X9ag+tu+kr=O^?OGCmty4K%8L6_l2%uV%gr%RS(e;%G0d#x`7(HLy`stOl`G8Wm+oE;3vRp2L}J
UVvESgNBIlJSByV`no*;8dIntGVsl-91at;e1}4oJ6tGgzeFe13I?W{Ei0N@9*%6CTP98Z+}H?dGAy6zc>yy@WnCB*c>PG%EfVuG
(gsoAtFiI6Eh;RGBC5&1kh3Nayx|eyQPse#u4PC*QR1fHF!|ZZoHl_C`5~VxJPiwbTpCnR)2_nEFHWu`K|AjmacBlVMkK{6db<8;
c=3B0c4zsG?SFC&Mb8N^l9YU_9!Le9ph;X`WymE^hOF4@(XkCIA;D>HMd%4H2a^oxOMrF(-F+`KW5g#bg^3Zm^*4NjR%;%7<ESM9
>F`LNRB&@$FIdT42Xfv;jx`fds=ZB}RYxTj2=Wtx8z{&B)PKX@K{D(GmYEWR_{L$~rc66_T&Z@Qyh<=yE$p#mtKrFxYw)Vvi69&u
BTd8Ts{D15SIJ|*LYbaAmP;oRFCIUj;2CY74bq>((TBSF6^Ajy$`oc%EDTy2y@s$P`3;z6rVLA2>+|Jl0;Zlas>qhii%_em8Po@s
n-w8c8>}FxNmBw5sleL70R~n9;l<yJaf*O^Cy=9Hb}Ka4&|C)(#NR{M>pXjmJDc5!m^eVPMnDn_Nw->-6|$Oe5ASX3lPfZ}B?2Rv
5L&tH7#$BT<dHSW%pt`F6+xaI(4gRtp|uhFT<EH5aG<H5kV~}aa>ukJrg4R)3;6aNc1>dx=}?MfB`ibhJh#?8Oaa9h_U5@b3y=j_
|00<18aNF+&#^rbW?QbpXIhiZ&CT@V`5uDgsZQ5Sr)N+f&f$V-h36D#N-j}Vd|>=NI*;NY(r)$8RBdl-E}Cwal4JE=23AD7(<W$(
($Z)TLJf|3L+<SN09-2d0|OXzuo$Ww6XCWFpsZ;W?t&=Fxrybpik&@Y^qZyjY&$z=GFz+3kndA<j&;<*vLgzr$m@YVz+3}sW`|nL
<B3V}qN_2_9d()^q4!<^-ZPRGfcbyh3wNLoVN+)j1R8YBAW&3NiR8%FE@{D*KLq0OXLA~`2}kn4_Xfnxev#qqM5`z6%V~_5_C?H&
W6newnC>-+aUE_TBv!T1Q9hN38JxYr7Cce15sb8(5q!70zL{A#6))^JE&i8nw(n*oMF9iset>j<?1bV@!EJAj@uG<m)BV3B|KaGZ
BRQjADMh~`A6^rbA(kmOFKJuC>ssZ+II%U@gbn$bLY_h}zfe4pWweG(#lxel-XQ?;FxGt$2N<RitSxo@*>__9rG3I<ycH(nb<{5U
@V<`K+_|9$MxT4aP>n6w<%Xj%_^CrS$CjW(bKC!ZgiVFL=Y{GmHycdj7Y-<l(bNb~WaH8+KE~X(L<q^K_askkmX{|v^3V9=fimYX
?;9#{&lDc34#`0O!0YghPTn$+LgNdNPtKla--B2?8QSTFh<oHZT#5rAgLR}#5|}tVs>g6_=6Mr%f(TiHGwlBJ1w+l7I>m5m(Mr02
tKIxF`=l|qfQ$R+$TB2sh@~r6;W1oB>7BtjzS7mU+7EPvyS}}JG;1GLi$#sVx!M}3`S`x<*6LBpGSnsU41q`vCb@cvG-<=prG8%B
fYoR+32i={gXudCACL%zG!WT_RL@1JU+LHLQaW~vqoCntffv5Y!etyCmEHsUz~2Uf6b+P5>yQ5u;^@7M3WODk<kc-ja!cnLrd=Vu
xllYSkyN(MVjx0RbHuL;gM+pgwRsLlYQqJ8L1jN!{XID?6+cGCb8UowmwzeGRKV$g7DegnS*N1C4{q$(u__o!Ts=+)XKi4!kgNT)
ng#n>VkJRLcK*z<5yz>x&<~<Kut{%%w8PbKll1`cf=AXa2CGtOl;rAL<pD+8i_{Jovqs@CMYnW6){*`7@;D~_K?oQ@GCeMyyN40#
Ic-fy*5OP<G-Y!PVCv5{yEI+Q$x{TFEc!HduK^sb-#D9XQeHdP-)JSD48zx2>3EY&6N&P+{=y_-1@U5%S4$mZuj>sv#zI(iCXPk?
*6ADs=b0r+nU7R7(MPRDfnNTPO%zmRYCt6L)sCalU0+)R>XsRWZw;YFn$hq5)Vu8DLND3MSPfO)2o`j}zlQFu`4Zgdd~mQ>FK-5q
Tc|RAwOfe+aPjE#@?Qx5BC9{@`M~tx2u}bUWDv3}+XgDj+qfa~&H24rWy{58W{d+eMG&|DrbO9>6=lb{(I>{g!oCwW=QU9mcXU|d
_kno|&a|N&cl$7m@6x3+TA3-F1=Q(0v}hl1H(W18GlyOiT4Oz&DIdfFUIXv1o>|$9fSiy^9?-t<?o%5lGI96qR(gIO-nSm(O+j34
IzI+K&GTM}YlRlrC!?lxS$wCmcn6WEkkB~ziRC_rXpP*}e7e?iRHPLZ6l7BSBf+Q&`vHOTJ^j7E2?fin&ir>yTmr(Vj;=z{1xrp3
tgs}gDYUD3g}732>Rl{>O;8HOzPe)EUi|TARNbZ9k_6t$m5ob82F$uJ@|T*KTkN&3wY=&)Qz6H@$1lk+-cEQGI(O9zNV)O2<P8A6
!4TK)a$0-V)?v7t#`f3Q%M{=S*b1ms@Andolu+7f5-sm9zk9QMPAFN09l;*Cy4ez5L9WOxIFdEm!GV{C$@JH?4SIri5=b?eB%uMJ
!LI_`w^ukPSrOJ9wsgXc@{ZO>3Z}7UV^o_ixQ0XVRd|w?HpK|`?z@Mm5YV%U6F`N#cIx7ZZO|hwKz`SmjpDOurJ0iL%MfU9^^6R4
Z>OO91bIRC1Ml_Hlln$Ft>~*eoc|<8l7&p81fU$=sdVg&M-{F^Fz2IObI)G)Cqo_J=n)Pl7~}9BbIr{CrZy}vJclTeNeOo;2Bijc
Fs11Prat?CM27>h{mAsr_Ht;SM9w_vF~3+ss83dI6NcHk4xx`Dadfd;TFJaYhz|t+x`52p5f2N%WeLi&(c3JkQC)R=)4z2C(~r=6
Ykes57(4y?g+I8iZqR-q%$MyZYc<VNxv)ZgvN$pI1jx*sd0kuCQUQP&Kv`IJgJD-Aub*VYURupuhB<9<Ha+`DCZE-3xB>6DGZnKt
`s_y=yhCXm@PQ!%)f%8IV1TRhd_V$OG{%Ys)fw0f2lS=#7!8Dfa)WtlU|RAUPuC?9vUS88c}#xDt-N1m?~A0whY~##nBV9``nC4m
xRlEu#Q9+!0j()y?tT2cL{jRDix5wz-_do6%XHJ}9>PJ@ZxPYPFno~4E-drw*l8?hjkAAKgRWQ_oM;8S2FVNJn#f8-)N3WlTRvw)
xMEO2(wmgcyG}7-+$st^#<qa4KszV^o)rJ0^aS&$_Y2f9TLma8q^*PFY!Anh319rJ!@192h4K=??~~8t6y05oK5-$Kg~Je*%IB0O
eu!8t{V56U>E&MYd(6-w1`)24A=q~#1-h24lrH2P1><XIvU)d~%6`-6i7)`|%e9pRWY5}+wVpyx)%dIYB<omyjsI<9;r(wEt(Nim
BovpvVC{;2C_N4^x#~Q~#@C08KsYnojKh&zlrmU%IB{|dUw3_RWe=+krur>WLw$~}0~?Kao1U@y1mj$KOV~=IDp*(kNbva#g(C+C
DL@8YFu`Yat@rpGyLZukN%|sk9n3C^zqAkD<u&+jTfhdooClHqt`9r^b+f?Bgh@ya&sYI8p&g!8(=J*Y2t|6pA{NwI!y5tX8=$W@
0L}4LW<|@XBN%IT>XP4|-qaB%2#zr*2lPB@)pJk`2Wce?jl?zqq4Naqt2+Upoj5XurtMVn^Ha#r%wjve8jsnY9E}!Q2@1`8>E&hL
UEPkjiG1EpUs|;vIY`Z-ok~8GFHAN83>I<vC$9AwKpgdin6@0`I*uF+q9{)kz(FR5?s7y2Pz;nfp&3P2$@V`j{-qU=%fmygPkSNJ
vuav2>(z7zSG#%^jdXaj&t_K9@fF?0<^xF4vP0C5c!^lVGnmWYavV$avxyqYV9W-;@il^&=nZfGHZ%#7O00oZxtVo-1zZXA6WpT&
qKg6DLn8*0f6vAeSXpIOuS#6=po=?HwG@`Xxy$_yUiRi8u+)Qubs8U<&)V37YH9UuS#_EbvaKOjO*)Bd$=sz-3cMjQo@-R`^uF-t
fx&(C5<xwNErrDL(a(v&?O%_r6et}}m1KzFso?G`UZdr-cC-y9gTONRtQAi-s1$$cn`<WKJR>*m@ok(VL{f}o$s3%}NH$ty_2(qD
O6&+wIWjSGXzC+ytqoDI>Q0)**F5syd>p%>uQwiRA;%4F86>zFt5h|#yN993j)=n*aNE}LWS%d0lyS#Pmp>J2w*oDi%SG}({6dVN
a%dQwI}eEkZT*`IBo859S>~Zj_@>A=t12?dlCL6@HogU>!qu-|T$}F_d}o+@*6zjP7+ffmLRjeMu0P69b3If7pnfUhhDw4j77P7^
3uh{M9bt@r8ff1#y}O>$lKS?_53<fl8qw@UaQso-!f4u=s_5gNh8WW3*Dy}W*1<JN4;@GIPodff2vk~Q{x9=nzd<|{n$}+Kf#w4-
qj$&Ud^S(XWvIDZ?ibABov8iy##QoRMh8Q74=^CmAk9#bt)_JFn@qR=FW^)5Pnf>gMYRbhA?_o==vRtwE?;^LHrRL3oBY+iHjV>!
LTXtXk0*DASzkp0!>@Sh`_%f&;-5HF{K@IRg+4lJJ{rvtJB}hND8DaEdzca0;wWEj0M}MT-X2ZQf$h1)_9{WV=V)PMN<q+@#DjCj
!)`xRpTpzQIS?9;|E^s^+I)1wW_tB<Se@gJ8dG<Of}f-1beD@ZKv_LN3|`L>a&&;H_TRF_+n2)ZyC^&`=)s$dVz6&f{367&kp6ru
4MxT6)QNyjVpiI`fa`aKToTAtN7!gSdJ~ilytQHX|MCu;F!UVje)|q_(D6q_YRQHHm5uOJhi}W|WD8z^6_nP7pk`WC2K<ucicJ}F
%uJ@oDq{<O?ILv4Am}O(uuKPPUm|NsS?nCq30ZhIKjbrxrTLLyXwtM!=NC9RmH9Az+tSmX-lyJQwBML3Kk13px}H|Tr_$r5lotUh
9GnVJM*t5&3C}GOHM8N%XMFw(%`}tf{%@I+eOkNYd0c$h8T^Q5+@Ow|cvQPAh@skflav8+h5kY^VdzQu?>H0$y&|%*P>Lpr;x!=+
P{mjW!>w^JLT&u7TVGITl=yhiCu69@Pza4!dy_fv?12nA^C*im<4sKP>(ZEux|@E;r(~;bTY9q9Z)I<RGy(bJCM3#0m)nGIeV#24
kWXsic!KN2czt}(G5>~>C-94K(~`iTo)|%8rKIlrQS+zV**{I~S!26p(k>1^1TNP&L}@hYsY_HUAC4bJ4SPy%UCB2u9lXPNygzlB
K=QXCoBZ@oQ#;7ku}8yfU)e#uduBga@n}#y$nmWtNTsgWq%s>AMDk7NV?pWLwyDi1@mPZ&rT2%SYo8UdQe}^SG(eKk|4cW03rQ8)
V=dep-kq*&`Vo025@9?Xu{jSDIBmJwbW<`(GS&=<7}pL+)~I|UnZWnv@%8p!=#Na<`)9FKyS__04jgKV`-kcoNoDl9O-=r_TjZIc
P)|cC%SVG}j&l!0O5a8FuSQHEKPltI>fxuWMI`d<J)PU3=x48ok0snUkiPbdpJmGP99#C^WELTMb)SIx!s*X)ebz<1^*t*10ellC
NG6|<DfBTc&hh&jd*$~BL%Y3ZsB8uxErwy7_RFj~F7jt;Srj+TmeX(xtlW3%*8WRHiE>%TkzWVVLPMgdNo%r!**VlIC-gK=e0XV1
H<w@zW7pXRNLu|=9zAs%<uV3gKfEU1_YefRMup7U4WcVRVy^j^CnW46#DCR}-%=s2u4TVk%kedGwt)`TZ@qSKzVGoz82h;4{jr;C
tr;A8YzDyQT-Rz9KbSHdF+#*kBa4!q5;B+v1uXW_hk)VfUw#*dQC=lL%zCMM_-b~!-559ZeYDE<KV@9x^O87Q!4Gs^L+dkyi#qt(
%vS?(!{$sy9s_zNYT)YL0fc+zKnH;4{<S6cWEL;7A^Xu5<3dzT!~Mgb#46;KEpCz^<seXB{7LXPP(cz+`3)@l_qXfNJSe$TFYY)t
ZsLDLczbYJdt~5ykV7oV%MZ`N>6;ri;oKAoq9MdJ-%Zut%oX4<>bqz9|17>URJH$hJnBa1(BGHkR$MMtU4ebQ$PI?=Ir<*8>N9zX
?!Kwg?^z5hFja=dnzFw;b5Sk%x5Bt0+KFTL07O*!aG#d;FrYbB=~3FL9k3f%?FW(08B7LiEQF^g$wNpx5mZM4TsZla`*YEhIW#^Q
_#{uK#&>rD`bFD2|A<nLt{7w$cMK{CV7X4xZ)(}c3WQaBxQ|#_g!}pbPXH7sKd;v_(a<f0rjD=VN$A<~3&Mq<LP9u%aAg^NG;xoJ
4IV^@9X6~3JpH6`%eS9FR_JC^v6zu61rG}C94jzwuAL6SLl{+z`J{GE2pguVuS;MyC0T+Th1vwS^}F#*T=M8GrkBjR>ZfjH!*uX8
UE8)f>ybfnqYZ^ZG4*sB*Ez>Rs4KJY_d-lub<JJL!ZmaRM3X>+IPUwOUq!Ku6Z9hRX~u65Z$t=};8@k4C~m*Ktp*%7sHKxhLr%8X
qvE*xrK21+S|4`h{b@I;$>I2Le(2=qyKF;^P7C+EPd;RD#qC{k%Ki^IpZ8?yVO>(LE=cAVXI;Hu=~)MB_%~Gm5@W->|F*D^7*~%l
(QeB$1$@%s!Exqk!BsEhP{kdUI3?$hlj@L9h%WlJ2brB7&!<TaSLZ~(dumXix&|zrYWkWHIZQaiK{?vL0lp8iK1gT(*4m>JJa#^m
u0*K+ObEVC9<^)VeJ)(C@k+l~#UEV0wiTwIo!wL(v?}uPFlt{<1bSGKNIQ?LfW==c?#mDa>9uY4*n5P3r=zM}<^rNM)_-Zh%h+^O
vA}#7vq=D2lzhrS;plxrFayjzXL_$+LvwmAUi0R=Dulg&^I_SEzikWftcA=MX?TFht=k;f|7>bdq|$#Sh#qG;cEb%E<BL<iC?|SO
*daaDt(vr>H}*mepkY5(D!Ax6NQ-;9c{6Ye=j`L4@3bf`(%PxhF@egW+{?KM4^HtEIuJ~4xk4Zg(PBi`T(3mj3!F?f)6A{HujG=I
wb2?`{{!jC+$L<YyoqVQJ(G+bK!Zp8qSEEkP)EE?a-VcZxIQ(O2jy@qT-3@dnI0-ZsOJ)1<lbFzYcKWcPb}pS5jY7m<k970z4~T_
pD;jz(tUs))^phzKPlDdbfmvB*AxoB@s@Xu+SQ{%w6P`9eikXl`Sx!$o~=pSgiUhhjg~!t*ZM;{{C;?zVu#-2T@A7J5|~z|Q!QCg
qx#)S7hBwYx2Y|R(O#T@2JoqL&u=BW6*`1vM)oef7wU5HJ{YU6|KyRVmu@>JwEo?knbt>Yndi8n^Y_)7Ti#G$m}Cp1pk)-D?er`R
KlCzxY|f-chU;if0~hA9Wn6QBfnw#0>)4LVA^YEnUAbW@R4QKBF<$qjkM_J-x(fS5QUTcT=Wlwzv!>sSpr8BJ1?}7Ql8a|zd)t&G
;*=gRnZz)@u|CHnKtjgHyT8A=@<~*1Pi77e5V9fSs^VPXnP)?qj@Xlr+;Q+Ud?yc^|GLj0Z_~pfT7OmpMQHedi2I=FF}ZHvYy&G;
sU6PsBg6$bk$KD7?2|UQl|9tvO!ig(49p*G9Xl596A?O&xw`e=V?}LnhAHdjyiAZKJQxFh;~+eoGqk?xk)2+83isn|5yb=#xxTTb
ukXQnz_H>#{NaIP_?q8z_6m3{`uGLX2eTt87ni&fJ)_DQ@_@k-Vf%I2B~tcEXxwkZF-gsjB%a7he$Oju@&%OA!Kl9PL(oI*P(Xkb
U8Xb-ECbC&ucrE@#pEG7zw~v&nFo6nq2w-3DDFsxR1bpJ0wT%SC<hmpl9KSK<F=3)0bzSnB7q)p*>u_RAayTTcnvipLQ3y}+m!ks
>+`CdY}FyGUja=SKU9BjKfB?OU%|r!+_n&i5~P!Yh1A9&+*fdX=FquIyJ5i0tNs2acS=S|V7JIGe&?OL3H!910cX@(Sc84VL>s*%
BF#sAGzYO4J{murrvt+fXnu}6_=$amv*-NMt5tX_>^FC#{KQd|qEUne@j&hH>pc$j!}%9lFmJPlu6iFau%|Txn*{U^MgzVV`)ds#
yu`@b!2qY?*}v<1^NF&_`n}hBXm(WX0u|0^t!!k$XJm|#^^2ikI!7Y49!(^;?68e~(;Lx#pY)6a7U;8uIgBjjqOT25aCuXxbC!r*
EW#4=-rK5|?kS2@PrX1H8L<;iiY4bR&2s;_Yn7*82tS?|gZn#4Z%%~KtO$CC{wVqKU!X|Gt-WvR<dmXhZJ}yvk-Z2IxCKQZNS`KX
F{P0_wNRLNzI}|Ds$A!nMe5YAU*+Gc4tCJ!e>tGm^lbL1`X%SzW`Uh@zhtTz#=GMo9*q9PdrEcs4>8pw4;u~{!K<9&;k19cmJV??
=_W6&Kv&x_ueV*LNlDOt`wxUS`_I}uU-(39+f?GXhJdE_sm*v*sFD)F>-*WYc2b!k;Jy-4DK6TkTb`dX@5HtvbFR0y9KO!br*zl%
tgE43l8L~EYl4muPDLry@p4@ix*w_iT{}fHwJXv(_4}CT1T^_I$lhO+3~5w&*wcfuyf~kS%@aM*bI@O>*Jn+xRUs-G6pKe;dOoVM
LwtUyYh?tTk8_jXjU62K@!v3*%wW8O)T8M3VI&_s#yJ&|S@=^l)*ZRDvn4p`e)AJgau=+qST;7s&tE6%qpNv!P??T9!ihEw`O3U#
dMK;9v7MX$fWKjwbovq<>JL$uA7|R-S>;XSxKa=IHNeHvgFY$%`sn2Mi4WnLl{&=a#qS~J_Ex`qo1cfBeUV$3&SSAlJ!>Ku=-yYW
V`Ei(=Zp+!xexyXXtMdgG89|KE#W4_i=8m=R-OTd)+t%Phr9%iAM35KQ_m0yG1mv17=pT(lNqQfOe19+pNRBT`Qz4gCnX-0Hw759
kvNfXx$F-aV?@nKMZZ{bjOkE_kyL8HzdjqJ;J>+l0!L3?#H5ZKma7)RQW6t^aPDe#lg5njIUe@9=x{_@m*?8o$7iziqUJL1&VRq7
VR>nv!8y;C&K-KjXJqc&)2u7#YAHUdf@gG-GU3+u8VKa>ZZ!ba&9^;!x+#X%Prar}K$=5ySik|d%UurRu1)3@xlOn%x0l#V>Z$u1
x1Yv%u!FPCRlQ8kj@i#`hz|iao=SG`=S9*jDlZbxAnV7cjC^reG=^W5A-Dex&}BuWV(>k<>@b}d4hWD&=zZD!a`59gU1c`M*kh>V
70Uw3_}{sks=+7C$&a<eiBD}`yK(piiFp5XFtuKC?hy_z22|@DO|AAJ(JNE;tp0%(f;Lpnf$%&^ZlAICdU+|6o8}UB4`0$BG+QId
-xsuMu(e0gN8$#0eO7#j3wRxI7C7*!7IZo!t<cyWL4xhUeU?lZB9#~2gYY<utV*+!077N<&T>T(jWzIt7=(XCC2;32ujy~d1-@!j
Iv2y?al22_gvq!YW1I(E;3E?g*b3`Bf(4vRG^VW|y0=RHeOfL0A$-oo5x>In!57Y*DS@dnK>k?qTm`(@IWFi3pdRnyJk97Z)gMKW
C0ZB3*OjdBzE(ZFgE2EB`s&7U$hDK@!?;!9`$Ljz8{i^O)1v|=KtKe#WLwX98Pr_-suUghN-b+kOUxCf^iG)e7ZjhVnxcsdZr1aw
wR2m+J?kocT?QEaWl~MKIh`ry=A%7jI(j>GKdxjo5|llXfvhVKmFcw#6TW^RP0@o-!Hj_XbPwHV3XMUzqT<{F`ozj&#y{eN1GZbw
JA|Qcj1!N1=0hH<*ZaN#`F7nFvtv6PE{+;oUgq1&6wgse<!2=ux0;U|eWSBvn@1L)6%)qLh5w@2&MD=L@u%wmLBYRbaSP)StQ{#N
Umj3t&DPFFqa-#)Ot0Ru+usc~O-L;1>N)BhL4LA7@<Dt%#LP=ASnNofPwXe)l8{pVVV~5{7*TG@2)?QxhImmb+ifP2Vk#1$3l4=q
5z#YIpOZ`t3NeNV%rD~YBI~S|%gSEPwE>L#Wjrmy5{z(<Ln}<OX~>XrPYNOj@U=IB&1<d<vhKeHo9eDr;r)Q@QZdqdCyPG~17$mc
cJ4LE0}?3q!$>qcOy-OTR^A4LK!zv*hl&V*mkw#~5&ZP>G?IdIm-d+<NV)e>8R)mPjL*)oiP^AP{k6E8FJl$Zwb<W>dHl9jpKM4_
Dk8Q0a^s^h6pH^lHaEeZlPX7zWUR1eUam}q+>5uU^xHgQ5c{NEjI}0M_Ddj$85oG|q9LxwTfAmYHomPoG%{{5_Onz_>13n5BC;?+
9>jfJq*)Z-Qy8W|sQNDp-H>ur(;A!1VzleMD%*q=#O0n8JMUIM1vTj&j!W!RaPGF@v1qH}aG4vFWqoym8pLk$jXEQT2E%!3rfQv*
=k<|sZme>pWOs&Nt=L4PRv|meGf6R`BqMEm62@`C9zC&PKMCFyy`a-}PmRHZq6*^u4#T2&=50Dx#?GjbD9|YO!~oS*Mb}(w2lZTR
yLrH=q%)l)Hilq{TW96W!0R!?mO5tMQn-(46Gsv%3~P&~y|oXx2S&#=R^yzsKnIgQBTr_!mG44)y@7s;b~p8h<HW#AVxoRnYbp0+
>7#@m5w9N9D^5wy>#}{dw){`9{^C6i8;$J+A2#bPcI))oPS!+jfR5BSh+Yr?m1$ZY&*k*ig9Z8HSA{r|%Nvxk=|f2=g}2eFWlk<|
y^DTP2-(~8<Mg9<<C&s9vAB|%Jo&jy7uiHb6?z%15%ksbc;8cLbmLiv+=rx}+s4VnfRj=BVqPW)UUcvR<fxe7@8~SP)m{!Ih3ZjJ
_JrA?SdD2NFOYdz+p6BNwAVN+Q*RaaD_((C!V>$*IibgXzz+-njkKeJ%%Dm6$!BC=CHoq3VL=l#lT8{3(#^vdoFng5-Z{&mhDTNL
B<A$MxN3gsm~YOY#H~UwNmbqk{T?oWrb>L1{Z$7k&<=T%NT?^439)pW?TT{sS*pLzTlop1B7%LaF$T?bXf;1k23R?COQ02R)Zv`|
Xk$I*1w2uE9v#DxG7}p4lGtYwYkPr(&^!v%#LY3(EBa@ypqlg4$;y``Ml(VIfVbR9#T9#v04;dPb38p^(*ZK$>Djwlpg_&cwW90U
3#u6wUPg9jy|7MlS|zlmYm-PxjPTSlo)|+4?^$@0^7blw+i+Ww-^s4`=6Uw*+iD&zIx;H9fXu6NhCWh@@;;p0h8-uxAK2Nbb!HGw
IY}<Cr@${^&vsF3BaaQn<7Sh-7Rjn5p!A92%(HlnW~MN&*<ymNTs4d`%+kj&#ex<BoyW|`wK>XSJS;uEYt@zFAZAs=Erym6JJn-*
OM|()<Ez=Cq0r(Z>Y#u@t(%g=T&ZawvVk6CqkefQy^Ye(F`B)nv~L(|U4=Ougk5R+n}xS|WKv!kEuO?~Y4Po$%MMWmS6&nwdAXsk
IldK15Y=)pd{Ki?!+I2VS#0EgqCYaYV$$}*SFZP5u|j+~&qC6u<^y=`9n?^gm=2~wxWGQ9II@-8W~})OQqKzM2HPRg62csisS}!p
wk+0Cvg<!GaKb)ZT%OQHXRf$4C|58s24XMI4+~Z|x=8e=`RyEp(xnT8qnJR39gwHkNDk7H#(-Wa!y22L@f<!-pwedF|7xS6&Pn2#
dF)ZTKHw}h#l}n1?57qt#!CZ9r}|_POtRzcjN?rWzV*}V)L$T02!Gatg+CHR4^R&a5q@?Es_x+pq9sOaou@}@YKIEJV=}>ynf?6X
V23n)6C(-gy^nIDhqsDP?sm%6nLMv8uQhYQ^_o?EXH<QiBkWn$Fcx^p6PWtE&7?8D>pe{hp}gG<MqdLyn(6-hBGEyrKW#!OT-H>)
l~4xP3x#GP=dlO9O;i0Dl<wF7mtlm>)rfi49vA94M7EsW6ly+Q6<;-M==V9<W%d!rtxQRlkw+RomSK7J7jg(q>}|!APNAlH^G3c2
)&pxzM=yhov_Eqvv})>3bHQUSnf(nFbyKVjIyH>0N%O<udh!=F6!BXSS1)X^05k2vPkMY!-tGS4Sz)3w65{-(HI~>FyDQLm!F1|T
XKPac0`C6`dFuUsY0j!H`KHL#6L_XM^jm&KC9p`baL6-Z*C&F0lHzc+dh#<wjF`26kAPiiePj?EZc(OmJ2~{lI!4K8toF+N%$^)#
wYMgs^b<lUH2)egSF1<jyzn&TSxQAAD?Mz#AKL&OP+{Ls4}_0fFzx0la})|Qfyxq9qV5$2p<iXL)ZUDbufO3~OqM`ZlvaqDF*(J{
K4MUhk|JfEB_qTRjyTa`5j|6;00{neY}@l+y=48_X|Wx7)*LWW)rc6ljS~hydhDFNxo_lNXDgro_V=pv&Bv&RhCvo=V%$xDr{;vr
V(SHcm+f_k=o^8T8itL-N!H3JA(?0{8!K~%<=+Bw9u-c%DEX&D7sbYq4L#oORdmMeX)IPY3aXzjS>RP|+uU<_HH9-B)@g~FQ@8qR
5A6r6A3dx|Iw1vX6HD_ixhsevd9XWux#(5e#n#-4%Pdkc_mX;lc!v-l7bNzc#H>rgqe!aIV8>M-#>K_#oE3xp0kzfU`b`_Vfev#O
`-FV&QY*~m2Er2cS~ky*WKQW*!I)9{EH*j5{z>|*YZ|->9Ms5%#1Y&<yd>*2wnQr0K3-MI0L1@{MXlf8F7U#_Uo;Wkh0T-IfH29F
fv=`pu-h~rf(L(OKOp5BPZZ$(hs^sQs<35mj)nhGbdLkmbK4!3N|a!#x9*gsP)y4>2pLEN@f{HpnVJSj9V47*297xnPf61lJ>T%D
vg$;9x#}vYCvkzCZya%a|FK)}VJG&|CRA#9mGv3t-*QaP{Jjs<$*_yRG=I(0iXp&+G`08k&%uR?)yEWERI(H_&vWg!l)XQE89ol*
hka#KE4`!lte@pis}t<HlNW8XiaPGc!ykt!!0%;ohAKz06Q>#x62%~U*TopO<BnhuL@gOSgF{#N$?6}$Vea?i@ue^Is+cJ)4}PT8
+9`qM>_BlN@IK*7IIu*VN@)aHMW{tl=+wv<>~VlFO)EcvVG0&Pa>4k5$b1~{@RXP~>B+4Z4?Ouj)m%)0%nV^VdZY|(sx)4S3RqB|
m%=43=b(7-8AZq;)>B@Erq);Ld~gKbF?ckefL;x?3sJ^9+!!RX$K|i>`zvoP!ttj^z55UGy419am&t|Ssd3{Vo2RfVR+7Xh=Ch=D
$7QlH=tg$sc>j3VH{wkYVP7WC>EyO7_&(7HtAlvLuQr%*i19)$0^NJy@&<<WX8jW@!M97_K#qtP20cY7V@6QY%g*n36s60e*L7(z
xiDFFRdaX-tsDSa%uD>BL|V(nL}OWWK(=Hyc2b6OHkjZ)O#!qj;?ob21!oBbcQUp|F1I)ljHsNmNbb7ji1n$XT|IC$ypfjNK5qzu
hsu2gC@$9zlYyNN`Rq?Jz%*b{{?(sgi^5FBvhvQj=v~Clx!YMTn)tTg(Yle1O2I9}Gc$!pXR{RnzZAE+fw$j3`d7qk@(yEJtq5lo
$wdKY6~P3-=ydC4j1`=dqC&(>jpb>0lYXBvJ57R;$02maf3lFB5>B}LSID3tE<_WSsHP^RCvJ-W0RI#$Qh5K=IXKypX=lzD$$K(V
UvrWqU9RxBpo#)0{g>mkZq;*0%h8-JDAhG;puGmgFj7`NK6bZ`f@aa!F~UQlXmhLN1u?b(Ea=kr(reJmLa-En&Z9b=DB{iVf%VvK
Map}$vl^*^Dvjmd*3e9(p+ls(x}x_H)i2wNsKW~~%`U2X%Z~6o^v!-%zM1f4VwFB#a0s@qZd?j}nlz3(;QC~FGNe04>^`5}E*4{G
gS8>93*O%2G@DqS%VG?1PKaNt7-AjsYfb>vdG%UNr_~Z8Aj4R-Z=SMlt_i3zK<RH=e#C5^8}09w987v)m#l_9bVX||_}<0#x#UD$
8d;JQZI<2t@rp__a+-9#7_*8%8y~j!CE&_)PqMpFDnbgd=8pgkO@PboW@G1xcENx`k~zgHH=;QCdk0PeaySoo(?U$yK3|4lyB=cy
Fjd25?ZXiPgF|4$OviLr_uQSAAhWK~i~*}pS>1RouKDT^HhG=}G|NzS$KJ=t)O}wU0%ggCqoMaQQWQ`T)g8^iT8Os7_u(X#{Z&x*
I}7ZrCVBKYa^*B$5S*VuXeiVMmtLxdvwEcM;`^7A-2C9JxEJ6#cm5NkW>>m^`gPCJj_gRZ%RXP=dG}yS4T}{5qzjpb{V=<LY&l#U
DZ!NM*WJHU`&;i9bVJJ~xTG@+pn>U~oO(aq$SKnzu+ExO8e4~#G8One1e;^0H;ilLYupNqM04zYv6!>cEc(iYc<CK)gSO<L!_vqd
Mr}n2eIk!q2onb0(Nv$-%{NH_T1oZKfR`6s_?V(&Cs+uzci%x+g`(pVXFCz&maewd$T@BqB1$P4QgICdVqjg9IYnyOz-0@3)yao|
{?OcC7?(~FutuZrZ<Z^sn*v#!cpZ|VVkIttDjr!)%a(x(oLJh6NXudq1<lS<HhKl0Q(U&eZtWt|1E{0n&kgSC5wX<^nwrSBDB`AC
3!M4K5dHF*q-tN5K7B?7ZdRKTI?)i={MhmMV3=Er2xSyc>bg%4o?o^xUs$|?dKqR51W>`UbfGtMJ1K`z&i@g@l2h0R9%BFl+lG`X
R#f9`0oUQEGOlsB=#Eh>Ms>7pFP$AWO;&=6uX(^1XrX=|;f}jjHZC3|+TxZlE}jH<Nb#9wK%|*bE2ft<Ic6t5>wrjb4)289-yppC
f$HTkMyPuP1JSxmpbEA__Jqz0q*qi0ar0b%PRFeFCqop==$X=IUuz3=luAv9cFQo=yb$v61uxLej>x8qqQ^U43b}2Yq7SJ%@4q$H
`4b_bmH2zImh5`0xe!ir#xrrGS86V~4M#_vdcjF0oe~Ovi6C!T3M)2u7<I{E4y@&5Ihm$c(C|I1=Nf_2W@_fcheo8E;V(Avg{vBH
1PyiNa^Y+rBCRMGyqM4f+o3F!H<6KZt#}R`LH02J0Nd4GB2xSuwg)^XM7EN^T>epz2UiQwfZ0reKv@EelkCloEid5r2QIu4@XLRJ
OUr)hFGZlvgMqO^a=3D*^-{Uh&udRE)S7fBAGDn;Q39~OKj+<JF$?EY1c^B8b+$Ww_vq!*hX8B3&KU!|eg|>RM*cR}vhaF$17g)^
vcx~wh5EmT88#nxzps~|#qaM|dNJ@U6xZNPjbz{tK35k!HWD>|B~0%ela<o$U}*MxGDi3JWBY9sD@nS+=tap^u;5$*M3umlqzDj;
xL=di&;dw1dGj@Ft)mIbkA`X+E07WgRvu-Td~R7`yd(p&C_ozmJOO{D4b=olY~v&KTYGB<cbN=ZI`Jv*Jx9yyhZ&)+#RreMz&Tv2
G%}2jOor<2`0AOLV(9?}CY!E&>zg{?p;?+l`>sd_+z^cncgTfaqE^s4bYX5VLDI>`Fa(3U%$H5ba0*Ey{4-(`7V1U^Fv@ZaYREZv
YlXU<78}HkpFx%>eicUXr62-qyf0^W7l!E7R|rqZ;b|e|3g_R3ejnH47!zmuNdD^5h0F|>@bZ{@Y;ixlj2RD4OYgTWUX)PbWbMV~
L1-8C;le(e1!>|ZU{HtE_^t2X){RokZmLRIsLkeT5>Z=9*?S{VfXE1gJ99%R`gjj{xQraO<tP|bDHGRt>Nqc9iWK=HrAHq$p&5d{
n654rtaAVmlmtZUZvlp(wK^JT`P~ok`5qV4=KTHna+{EcRI)aT;JrzVZ7*=lN6}LpN)bQ(EldA@%kNfsmJ%b$iL^ml>AF8@aokdC
Hl1T`An`}{V8{!2I;fifktitf@<*0Z9Eqx%V(33vAGq*veYw4Q@JE#VXP$VAwFY6p8n8Ki=wz6t+#?QWiO7)~#=Mz}OtEz0vK7pH
prcB;jdRuH&$_qand!{S+xDUzdx^7PYExCIidbK{b3l#R>Qapq%k=VD%2at1v7&q7v!pbV@uZd+rs;L!afC^@T(EF<57|kgt<AgX
R)fmBC65|-EFWkJz#AM$-pO~ws;i;@-{-kd@()$ikjQBbc7y-Dql4<PDh~B?^80u4ta9#_j4An>I2~C<JrFgHxb_gZed*w49~#zA
y!y5jm>iV4)M@880r@ayS3{m6rQGcjJTEJ8-n;zewYqbZ_A@k**u8ae>nv^MMz5C^firRj2&_|bL;G2+l?D(JFy4BHy0NZ04{g_8
JGX@anTsJ6gdbfF(y=Mo4<lOdU?~x7vMey@4@wE>Krn!Re$fp%Iny~V*DrP-zEkVi4upD$ss@jYLz2+3t*3#Ww$&@K9kp9|F^wkE
d^?hMRG>+I!eIYk?3_=uWo1Xi?4T^-;db@*eMQ2jN)oED$Whzb&Ei7&Y%tNM%?yV`07DR7)Y_dCp?62kX%F(6L`fP5{Ex>qc%gw9
6`F8d&^}BcEe-tS_<o+l@>8*2?98iJ?xSHSb|Aq3@Cm0xbWrd|5-$+_@^VN07@bqv0~MV2ZeDOyo-%TaZ3~SgiHqMxor?7nY0%^G
sKIV7giDc`^y;dT^h6%hd;uMeMOtkl?J7*TNQ8Nu90I2ASw)EwE9H_Gkk6U5C!mku;4Xx>$||4<a8|6$m(=$=90Q#Vq83aRoDIfL
vn_zlVG0jqUVbvz-shQ}zW<Bpx$HTp6~<-m5UXA6J%Ek#=@imQDkfyzyNt&a4KzME7(T}(r&Qlw7)(6<i1VV&8GHR+9ab&t1(f<x
?GD!oO&P$Yam!n!?1Qg=9CYUWNDvyq6~X%NMb)>H8YD%hH{-pwt*L9|dG6K60)^E6t-1xrb<N>s)?Nhax%7b=K7%z2KroLIqhG7`
@!X7j)|hatZ;+`Uj6EOVOBjsG+b3=Su4@<&oAPw~<?Tco7VXjRT7pGHxSXTeW~CZKjQQXniGk3>9g45BfzcgXlh*3y&U74thWMiB
X^eX#W?1fmulIvAaS2rQXyr-sj;QC_vfKfNu%5{iv5gKsm?*-iUR*>9|Jwhfl0DlIIw_AK`O5qzH_MJMI!j8RWJ&&__<05^8=Q+y
zT?bq3@{AJ@o<FhOP*LH(ZBV>Y?~Nt9a4A(A*Too|4Q&yGZY%ve>YL}x*7oW?5vK1pH_frBfB|K!fmie^WF+Hec~X_+3gupAa#8b
e#c6Q_Qag{bfogxAdib%C_mp%_EG~>8FJ0)dpdGU6FD_=)#Evo|Is<p$c7&jiYFiZdQv=?IT-PvS>~E{dNF%0)&+4gm_2eRme8?M
dTlgbqF2kt>hNDl-R3nZ6Q}^<cB?@Gab<5b9vbt0I-PuU?hl<%H3JhRE_8$`zjCMbIMEGO8b{->IvM?3-#bT|^o*Guq>T$-t5oC-
(s64M4iNsjw#4)kO`=&S<19Hl5^u^lx%hVtzf+59KOJWiidsK+r(P&5EO?3*KA-vaQC3UGUt=bTY6Vaf_p#&M-82MkJ)hkL1LpZ^
Gv}P3{0~`@OZp1?R1wq&x`x<&wxv=LdI`ja!vj_Si((M|0B0GPaD+_~;g9AWnUv0N&k(5(0Aqo-e3Hs<S#n~ZcA!wO^G)U}<kOAE
K~F&)G&46*UdaSjF2t2Ng?3*n`l@=115K`My)K&~;pkXaYAswjH#n|{z^JMT54Lx@&&oA|g;@gk1;N265Gmr*kOvi2)VGNdL4o{w
t}AC@IPX<eTapu->eCgy{t-Ywt{JF5nf)%-cXMN5B(xW&Cj#rxzq6P9+eK;sUdr&p#9@wrATa7qCUqv?TLPjJbYJOKk)*c*nk+hV
@p&9{QRB9yd`y2a2F^_!^~&--5SkwnM|1k38erA{tRNJoV(AO_!$vPz6sXr*Nz}<&7I+C2ng4aBIf?8!JAaI~Z9~s`MiDQ}gHvj1
9-?*-6;CHpq1<4FvRCnCDU51OJwoW&ImdO8HQ9eJ`KPL(e{bo{XntQiX}Y@5`|Kx?IYVnna$I=-g4sR-Y#-e5;s(!^)*Z7Bl>Qkg
HDG<wErsP;8Sa(ukm~T=B5Z!gnAU!MOu)>v!Y0j%9bP9m*c~pu58V{w0TyvawObm`lgP$Fa;XUMCeVVCITq3bI&$%LFs-bs2d&FM
!8VDD59?c8pgOvWxX@3AT-*7NJrdHWd8<<x7SDl<2Ibgd16*r-Z{y+*XD=-RXd0U*_wOc%%T}A{TOCW>QbH9tw$b=#Czv^>I0lpc
_r9hi%Q~XH2@qbPC@T~pT|;)eqwV6WAe!>ZFZJMw+tH`m5HOiZ;hD+^QVjVg(~D@_18-ru)Z6u(?72Gy<7QBG*x_Lyv8+8VyQIUZ
U0L4uw$(c<lPaRa>-u8&r~6ws2bal{Y=-nTuM&(xgGf=m?|bn&Z%V=M+`QXGJ{;v|Swa*4mbc~kFC*JIJv)3qW~Y0oQ6L3o0sV_k
^cn`~ev+5rPdRi)u$_^~`be7SO2>83M7hzNPK&DtB$m0H(HXi<l^k6@)3#74`sB=MZmhotMEenH3=cKj8#wf<st%h(pQ~^H{#xi3
%VswCHdTf$?)Q&n8lU`(zMSK2Y~a}Go`If|MHxfLQ|ECeZ*B_l{LKa{dWAA1TYnpRp3*o2;Gu65v)zr?GzF1?eNVA@VPhMNp_j18
L!r9VTA7&(vAW~d^c3wm4y6^^+`ExLt1yVM#1@TY{<`S@i<&kGyL0au$2CYP{o=H-<x~-%d&Od|UBwEpbCP#C`>X{3R>smEn2|P}
1!2T<%}<kWU)EXqo9{^8j_Hq_VHGJ2PsQ|9nmfW8L^V%6;rPUQXhVL}-Plv7Zgi6`d1X>hH18j<F64@#N<Sf)Yb*AE;|Wd3JY2JO
#2OaD-O4zvJTB9NfOzltHo5#XT{eeIJA!aP5^pQVisKz(+52i}W2lhHx7}bveepj_!h{y%-6U+*q-Fw-hpD?LWbCKzDTOpDcvgrW
G|9SFZF4a5EoWh2@?+kq0XreA@obNHWabieZ-1=4W`$9^uHBVJtAc9#<TIp~k?5-jx%!{d%Jq(SNv0(_XNVSS1ULQGwe&~>S6sV>
s<1K4eieZ(L4EGS+N^h{sOQtS&lDWi_=_P6jQe<XwPxX<r{=8|^ofWSfq;qWTOr)w;EkPGm|~Rz(jZP5@w7$ZcdD0obZsHi5WBSD
k$tkFtctjB-v}6j-U57c!6mCP)OOFG_$#y3BIWvyE}_f%p;9W~4qIo?EAoUpN}wgRQ_9`mi(6ed@yS_3c(0F<v`_cP)o#l3HTK~N
xSp8%$t2LHI;tte%bu`X;nnuP77hwsqRQ2iSM?Q_rcakld2IQwS>Ll#V)&^2Q3}*_$6~-*=0U@^y8KGgP1{YRXpk4s{Ze<uJh*l}
@x*AflJiLAwUtBv?>0FcrU1?Q35+m#_*9FE`ja4R@!aSRA}*pEvlajOJGa`IvUZPCHG~*B0L>9~xP-LT9TQ$)6u>j>PADA0$p#?U
XD@CPecOcBs|P6&nwG$3V^52KNR<FN<XlR8%MOUPWCx~*75CT|)_pw8yFf(k-?k@uadosmgN2dk{;SQr|7)Aj%I2)ncnW9BeK|K_
3D#(dl``7;lOD{7N}aG>Cq8Q~dNTTf1qHc?=QN~~NQ%J=1DFtS!{`qSI;S@@l9bE8kIRRl4P_N}7KR_jU2$9>l#AgY-mxDe9Dj^$
dj?`d?`_Dtzm{&3wf!MXWAxkUqVZkGo|)6isir0%e1Lik;e+4CNyPZ>fdvo?Nj&-zO9`&r^v9iT8v|o<UdQsSQB|1QB3c;o9)yls
wQmM*|8bzN0fs-vW^>r}tlY9@4Wcktmbia(2KSb^Hu^b4Xd&F$GrGcuHGD4B&z`VGIl@@{o_@k~vh(m%!)Y#F57GBT@$+|$%zcw2
YBK^($bcbjMpH7>VZ^kUEvFZ6(m15)Y7N<CN&oK})EFiuFCaeH#SRM9D?d@9QTSL58~Rx$E*{!YZl=Eho)s!p+N#|{se+0O_-hy>
kw&kVelaZilsCdYEGiNx{6CA2^T^(l%db{N<d58JgA<7#MAhk^N_3#TL!j4YThn3@NXU$aE%`X?BbrTte9Hea#%HvQW8hr4J(x2O
p=(w#|B55+|6aqtmd=e*R+sYOll}r@AHfBB3r(1F^=sh0Z0d`jC}%YlN-C@lcu_)+Yx<g&c<51sc%_XnEMOIU%PLfmJM};xeGi;(
o)TgqZmXxRfeXGF3t`kkEpUF#&*L?vRoM#ZVS3|zlq{hlA}gUh0tU>vd9+i+?VTk)seH<UQCqD}Pay!5oU-aN^#-@Zzo~g+f+__t
AhQrs`wfs3bWl%XhLY-RqopFbhGtm>BNj66v}it`X$a)O)sg%_MnnPvig#$f;)#RjQ{+RN-<tnTov5zLxBtXUbqy5Og$p&MeyZLe
yE<*DA{2ft?%>|kpgSD$xOFV^?GGv!`NZqwTmO)VPSSl%i3-er=~eib|MxrRC4VBW!&h+>#mrKndDF>v{HSmi=7Sb!D2kp73+qMl
A>yr{oRu-Lt#DfY9kngVqwzNydQL6wudDo{e`((L0fANO%XQJ->(bRLfBRR4t9x&hzo*GUJufn0)XnApe2+W#g%61#Y6X)c%859`
NQGY;r1yuNV|dd2L2UW-^ly<)P4og;Gpp6gQ|5j7UE7PSiSc;Zdt*<x^0P=%#4EmbtxKH7Hy*|ckk$6yzIY$NB^phvm8|+w>a0Q%
9#n>+A#WIr)bzZnS$p5rB(SEut2O!Z&YSd+HabAWupxY_YOv0b#zF<t#S>OHgTrwkM4$MtiR7M)%=n6R*Kl$^3t67zd!o{bCQJu^
{9VG$Q0ukHin+E!6#4UN9#6UIxmA9MU{r7CRkRcn8)5a^w@!0cSXiZ_X5U)Xv^u|CIJa4DCWh`Ck^k$vN;Hd=O?w&TGQY`(JS?0+
MRRcvJ(+tbi+_JI*bjC>tF2V;TdBS^zvpjXw5yqrSdRU_0Z8XW%&-+SuI%ajGO;Pqn$DP|MW`ZXMax&6UsPq0v+uHYC{3s5>l7t2
Z)p;Sr{mOfpa%#EUxl}B>6$Otg5vW&7cQ-mxME>yz;dg(UxYKH3MaN-w`}U+EfKd~`qD7|Qd%#v)wR<sv^}|<+G<6$zP@gajHr`|
fSJxX%lfD77f{-;6UMDeT%6FhvR_9|;bZN=P!Az^u<DgZT5TDCy>0<lyPT+hVy;nm+0?o9J4jJ_j>e&u<dCgkf=wYgpsLg`AHn+D
&$x`Zlg*h_H4-tr$G_T$PN|eRd0o{Xw(5J~4XfSUS&S({r9Hod>G}VlV@ZV#wsmQSvU$$D5YFW)LC0OBA|xS$v{ps&kP!X<CS{mD
Kv&RW-rpNxSE=`aUj44t{8-w!$`obXAR?A^qcs7*5yT%+`z|r1cU-X9sQb`g7Z57AuFpV7g$T>6=ceq;K<bPuGds*~4217fQ91l`
(K9mu>8!)}!d6_KtM*_^%rk6#M4#NXRUQOf(f$BuD&J`^z-{QtM)xT+V5p9cU??^5tWA`Vim-WTSqU1Gsu1f<?n8^m9?v>{do|au
91N)=&g>8*mDwL`M<`0o!o~iqI24>h86q$IB^n<4r*K$K_WkwOzVkAhVmya$LDn?vkSj(sbaNLi7TSMF4O=J$F1D`q*f2U8r>^j&
or{36W(Xy92pRuzs5@4XIBb01qy8M%>m<E;=SR5OX$tH08dn1FYY}L_ZB_h8;^ME`6)e6lVDu|s=bNn2UmF7{&4Vroudp9AgmgbK
?;1~{p$R<d7cY*KNs^eJX6k+s_C|_eNl4cu9N+fC{MIlG<wXy1DDpbLRgUL-$+%%cGu+v#JKX?@Xo0#WQJklWKMC!k#CaO1AI|}L
C}u+?Aupdg_~BR4FMh4GMfuPgB-$(w!<h$eh5YD-gWANn;4bQ<Mk7LmA8^`eO>J39pWSz(|A?om(UmF>j(#O=G*3**uM<PC*X>Yr
`eS_Fr``01cs^soGgtE!9%a>k%nzuemdfA8QPDt)_3*4m%R5CBa{kLnyXA3$bpKEDcgBLM#N8`}*tLCymWbH6jnK44;|ZTdh-Q|e
R*%?`9-<^Ct{j4a#WV3A;8a>If3|VD9{q8YLL9ff_&()Jw^=(OvSHkppCwOoCuNe##ne;~rEHyO6&~AQ5)ba-NzHG+A2my|Q}bIF
|HiQ_2Cj+NV2<xXV9Mu$%cs8S)&m!Mbci?hiOw&|&!7Y$2NbAqs2z{FGfV}jl{WW=EzLrQ6Ey*MwtJ|2GjA7O`LSX7EePNt$8s|b
-CcVl)Xq#}NZtd}q}JbuXgdg<QITo7zhV;<1|6bC87>J+Nu0TC!7BLL=Lcbl{o&(xFrhan{^iOfnepUS5f<+bi#B!2o>@RgVodXq
1wE|dErJX~8rv#%Po|;z$KFU}tj5nR1uIfQde;uQK96OT&Ke+%@?1@NNyOnTZYq6K6grvAMjr<H;l0c*<U=zJFaEuSriirk;AhU#
LI#f!>(<g?u78_K*#%k?6sSk_8q)K30UF;Dvn`uNYTL;u7w>wHNi5<(3+V_H#2q=N5Gy@Cokx`q7?-6Qn(rjKKZM~M3V-4_U0lhq
%26m~R?XaNvJbUj3Rl58UPJ!w?(tQc*f#Q!t!4CYdPiv&NP(zzVq|+=Z21}8Wqg*ani?SQ2v-!kQ&=G?8APD``>vZijkb+gd%v?X
_vDPReCmn}ac@`&BYH?jGrHDf<|ThAt|h9<<--@Ui0&ml)$`?IB{)3!B-I(7o^(1oNoPqz-l@O@s>gy_=KEe%go8JT(SUn3+%R!u
E9*W@J#YRE0rO?Qh<G?Z8(c-oEJ6}qvtPrNv(UAo-|TV{c1R;Drh5)0dgkW#t*-pH(I=qhT)%9n(U)ZhQpU;Xss2&KT+<x(>Z6-S
x1HlEC=&Y#%9<G1pG^<{Jv~R-Lal3H0gu_x1`5C}pN@x|!+WgCv@ih+I-tZozm};|-Uu9qgry7{?v{<6vmJRX+#Yt=3Oujp1~%=f
S;HS{?QKIgasoJ!@M3y8zmFSte7~n9r7zxw1nO#PA#@?oVli`?T_peL3)<EYg<eV?gH%E($GSNbTzBP>QO3L;{rLg{BpF7@3EU*e
^O6F8QiYB+QbFSkIj?#y)Mc`4P?Bu#IEv@s)2rwl`9S3L@1y78tFX>Odr(iGcj~TVvtA-@A|<3y&N2vV<G;?rWd*HQ98g|#5=R6}
st2CHZ(BAe2Nv@rAmx%7wL8u_+nCEQ!ni-dPzcTB*WHF6Z@EK@iE6w5!dDD~L2Z*7P+UqHD6PW_3EcTcVKgb^0-z#}2RCB$9DC=>
K)k_g^}<LTjfAazaq&(A=8lO6{Gp`@R_CjeL#>$vmBs|)e`_6TQEksWZ$WjTkUI{z$Hu8Kfv!r5s_~YTK9^oc${kt5`Mb`jom{dy
v9Bz^#v>L`hY3N^YaR7+r=3ep3)J~o%2pM=)b{6C5cY-wPh<iFOOKTHgJ>Iq6Lz(zm>WBPzv^~Qrp<i~WFk<PYgfM4IMy(~Gs__8
=daMDxLN9^;)iXT033JGg3p*EfNW&m-<3!>rZ1pa2j~gKLl>A%Bj&)hMaQwp+EpfOgs+dyZMoPSbOZ(YsZ-LZQ{U0Yd}}m^;55bN
)erVXJ6#-nQ~8<ZSOwUO%ctOArF$lRtM-`bI$=!rCJTt{d1#~BM%tRb)N_@-C?~on6K7KJL+My8>6s?MD%c>$dkSx&54jHI(#A*g
^pbm<`+3@*AK5~qUTIwo6XCh(GaqpP<3JWJSOdIq4y_{a(fP%^150jOFHB4YZi;C>E-qpx)|t=tE6ndX7$c3eEUaF$9eh>@$F!ON
$z?)d!)<EG@Plcn1=Bv`W3ANT%v(YsjijB*YAuO?)Q$JLtdTM@SJ5)C3ccb<7Tq}{C%h3KV(J<lH#O<rCLl^>$A5;bmlT!XDKep^
FC+{>{-BtbW9@-fjX@@Up2S34J>OmPjAKR%@{m@ILQz9*NQHDN<{(*7-|3YF*;*gyYhq7cf2fOzF_wY+H^7s7O?cJwj4U8@AUU_M
z0TMSMV`08b-H?;o;@p@`q&D9MDvqXxd#}#?q*y5&yG|U*eNkJJ~u}usL{Q<BSIHvnS`{-MRb6=3_qhpXl<Fh(52fWgBHVd>4!W%
5^*kV@GV~W2TF1Vchu|Fh{;=_J%6CCgm+VRq1aaY#?pf#v1LzUWNQp4;m-UB4=*@xEaRlC8KiEEvtkFDA{7jZE7w;LsVP!otRQ6P
y*V3%jiIX9ECSo1z3T}+Sk4@M>c3z$Dv{ME6}^<{xx{V*4vO{ON<5xnT4$dGtfk;Kgyp*?@^#@FRY**@Lb!u2tu-GN`DZ<ByA0~E
Fml-KbreQB@YVQ^DHL1qCjAUfV6oal7-w=<1?AcP-sPbq&NMaFHS7`Qf9@lNJ$1y&Tv$&=@&d3;`&%!JHLTuyqbO;X+KE~hS3&4I
&s<SA;_d9}`|LbNfbzCESMNF*_ogd-(<al%CQE_uW1;ASNAce1lZb@5%`}^5^0<M(#Y_>v5XafqvmJ^3lTgixfwPvl4t`2>$+|#p
T}331w-f$D3!TUCK$EN?RVuuP*oZH6&q#TL!ew!lee>cYxo|~AZ%~I!|C}30%JPLb$dpJqBJs!&@UOC~4`V{2X-ZhvVVY%new}>r
P$<^Grqsq@E9R7$Q{gTgv1!p4?)c+Ww9(*BfC9+iWN6caAWwb(?5IGC)k?Eb=CoJtCfdS;M@Q`$;3T9(tyx;ho08CGws62*zocz+
7afb55`Lx>kZZnzwnmH%8c3_C**eTc<oLet+O|W#{<`U_0Q9Ee&w=NT1o|-kJS8_s7CEd~_fZ-4Er+0(srOAT1;lS?4c7CZyjNBj
-hAb?9}77h16wC-upG>IqoT2tAsSQelsJOV*)f*8Lc?m;F+6D4*iPa>0gMlS^|4G4d&U)7)MCv-=9SZdUR1C?f2VQ%-C#3s@8I*I
oxdHeV$izg;ZT;S!X>=#KW!)@Ge&edUGuj4D7GC45eIcX&3C7r7h6M4=+47aXI+}}LUOlv3~<c#%@(rHaqGjJJJ^)6xn9Zg8EtsX
W}zh%r6_q6r))q31w%-?J1_fTYm7tViFocKoWO`zn|GkmHLhtOyH%E{B1g+%o-<E4tjZeU!|EfI5|I5XIM<Da{JoSkdn(2H61hF?
p}JNid2n3Ag5I!?UP)K(x4DCUy<R$GK4?i|1>8U`A)=;OM#>qQ{XuEogFw*Y!;5m~N~WXf%DH|1gXJ?lv;VSCf&8OJ0=r>1$qj4I
_M|-i_gb42J9wT*+T6=D4o2*@CFhFIb#ByqY$Ud&?)E_&4<W0pIf4w{nr>wN`0zK#qi=!HyOm%_1>_+oBl~h5cTiqCgZ_MKz{vhf
bjoYPLYKaMi0CQhDfL8!IJ|De;Yuijh`SW|R1l}DvvDm&b&?kS@*z2D1-~U8>wEvL@E_6_@9a+u{Zm@N%|=kx31r0EpsW;@a@4(;
uV9FiyN5)Gxb!5tk#n-Ig9c;L1CU$fO46O!c#44FrUG;7nzg%h0wO2XhmfVekFQMx3Lzct(5%B)*UcS~%Z$Y*WJif%JEJa9u=z-}
QxrK6P%?HZwViu`9+qT<TRQ;1o<K8pg2j#Fv<6bzMcXcoX#mU3SHS|Bu3^<Ont=HB1*t9oWt5czTv;#*e(TZiwt9k{n`F1DluEqG
^zenc(K}SprWUUL6kwt6FC1&RKCHJ8-?#I3#si9IY+)YZ+E)p5pd3BOUPW2ONj*N(fsP76TsRV_OJloV8d9pAj|*R?NHN0*ORC#z
(oiX{7}MZyMsA4+Q~m%3i@pt)#oM@Bj&4S5YaVEg-3o4XRzOsL9cb`Z%hSG0W?M7Gzf=x@ua$am3lds{bSriJ`D9iRXBf=N_`5Ew
S~%BQf(!K10v+~(iOfb&wDuqHu8V<Kpfn$W(>X|AKD8rUXV<+2k@Zwnys<7#Ml17><S=hAyOB-%fj1W0eJlVZk(2DCn+{N!P6P7s
8BXCxeeq&vfAHOPcP#(edJUo>&Dq1j0rdzua<+b%)~_DYVT@|G(XPOsd@SvL2VyM|L=Auop@twOtYlDY@|HdoHR1XKkB7bk5q^CK
p=29Eno)a>nIBg#DG$N-azUqeF=XP)$}j+?ziQ1B!*tXdU8#pw(B}smij&bJFv}Bz;Qfj~3;?mB9TP{z&NUj08vXRrJXr;tOhf-D
!Nk(1!>q=P%<;wN6+<Y6_2<gD*2vBi!aK)xqx4@b*37h|KTp*FA4s}dRM-JTSoGp+8&KyW$CxsjGJeqfC2KFvHrC<!piqlQuLmW6
@pYsz3)WqSvu*tVk{$R%>3)#JlIP6QW$swBz7?^Xe$~w~T`^CEydah8lTUz<|MXkGXHzE{bk(n~_j8{TDR9cCV!$i^DZ@k^-f5l;
8I5L?Nz&z39e!>KC#tOL8^hq%6hV9YSQ(NA;Y$-*)l=&=xx`kqm$vPt!Ixho9wy$2Ye3*$Sqf+u7K2FAx|z@5(Ws8{?~Aaq43i$w
bT#OnCLwITnKYXoGogRrEi!=CfA64YcUk+_1X?(}Ab6kYG7d2+v<{m0NA*J%4jI~cAN_n+!A|R9OW5g+r^A(<`G~F>53$jR@@RAp
0l;4Z`%}_b@3_?E%@8GlKV1n0oaSk^1C#^793^dyFNn?n^C+Ph@U=uA!@j{bvG+CeNQn9*96zV9On7Q!LI-{MfEzjJrBrh?exD%0
77o<<l^|;M3aNYh7%#U;cuhDxfLW6p`6?a$|IhFO8kDQG`V02~gFdbK5WkQU$x-@2dq-N)`MBB~bfPi3^s8-Am7oh(PDx7*nOkhD
C=UIUqHgBJ*|g}dD%X4z9(_JTz|f&=z@1s$^2QHa8dJwbv=Y?>f0tXfF$bTMw4<7)#+$)(2LB27m-LX}Iclc=78WSTZfKJRx|;-4
yhI82R(Y4$<58WN_Gk2$?PzJyFRsptwNozU#P?NMx>V!1XL?69bj={vt#Pmj4M6`2YuBN!-6=DxQHuwq#2p?sjKtHIh(bU;v5U@I
bf8VG`=78c)R(RLzTXi^-gAAzWsOK;CY(?@!5l9jiwM2sm&u3xS|{<57|F&)>Zm2ys4uRX;%Q-qM6aC^blfv(@iI-Vu7?2g+~W+C
28%K4Gzg%lY+v3kGDaKno(nJb$+7v`(zVO9BR~kX4K?+r37oKG{0!$G^xM$?>D${^oyCm!eyC+W?nG#cP%Zx^FWL4BQ8Kg)d~2zp
s?+v#%-)go7A=R#X_hd@>DamYVLI6k&_-;dP7dZ~^R&~5e7*szygSy|ywrJ_H#|rC-4eL$c7~ij%H!18!p-cOFHsjINNYjCxP4u4
&rJb<iQVk~uLu)*@{Ur0oI)$_T*>{<zdrjlmcUedMVAIA4WUgIZU1-{;ZG!U%ILRfD2d;S)F!sO;590%ZqXlPFr;usN?9&hKm%wW
r{DlbHu8`JxI2R&I`{gx8RdS#0m>$FZ<y}~1dH%OD{cJZ3i`kwUJ4k5Ws2BBW9K1SFbpDTgXd(^5?WA_=%#ABF<l`KOdjjYc`ji2
p9Sas6Sm)*oUfEqk~%|{b&K_DHU3IQBcV900&^;h`k7aGou{Ro=-5T>xB3~{MfG2C{{~dLF>@qK(m6=V4BmfG$!M~59CLSCjOs`9
{guf%IFW5sGzIJQkNGERA7HnlzK-ba@xS0K7xiBpNTScHa6qz_oUrdX@1;<VM{}CX(GxVTLPGsi#8s;i5BoQm4e_;is`a?%)Ue+R
CY`$`p7SY96du~PQc>MSoB$e4hE%`zp-o}i8;w8g;xq}ytX(GuEb5F!wY=q+XZFu|rKulxR)8D#;lk;!F$Klg^{~Fd<q1m)^NQ#{
Er@Tbu3NAO#QJ!;Q}uv9=$MDJmzOKfh5@73gN>oBp|bJXWxNgTKtADq<1mbN`8M62x{m?7u0!Aqo2%BW25zr;yl={}hLBGD>v)gh
sA0n8E?R~Tn7ZWE(#xrBgjp8y<z3+|WWi#(p}+Mtdr~+W4tkV@X#){lG)F==ZDDm;y<iNh)q6qLeS|6zd4gCl>{z4XCCV8spHhE3
Ju#r*K=y5^I=o`g_++`rJ7=9=tGFT1`lJ`F*(}zr8HmABV-ss_3d5Uf;k&oxqi9V=Nz8v!ODppr)Ra$JYMt$AHz{}REXNl>@n9nF
*=EiEho)`V9aA9|JPQ=ac5#gSm(F%92XI2B?Io1fdI%wC678)TsD;C?UswdmE0dffbt(ZvsS4Awmx5!+xdZtS-Cl~|D-qa*kIznq
daddBd!Y@b?t5t;NU6qE`!aU}LZwvR7ONfcS!m%Pg@K813DG+5PyyzW%Ov>W0;i>>UpQv@RMo_WcF>h0R}KLhO6{;-fcK6#{33z*
tWV*aB%-rjS|F%^T6(l1CZuV9!$hfwMYuNkH=x084w31T^ho-JMrRBj$3+*rOT8dlCl<(!^!up3(5~aHt0-^{?apA@v?7_VO){Dp
Nj;)O6ODvB6-Vt=$={R{RJO?wO>bw>?p75u({`j9K;M!Tx8u^QTBI&{ObdGSeFFNGQ$D7b7?zTPms$rOQa;@Ta~%6EAWl9~spybt
bW2OabwZ(xvFg6JKM1qAeWj?3Ssmh!b=~(NR*QRa%FA6okq~>*EVlEI9lk1cFm0_JTUx=y!E6$DNyf`>oVSqKy9Rl)0?3vF8SqII
kpC0u1%cC3_Yr{NdDFByn~}2{=&udGJo7|JB&FCNRyO;imxfcduNl+44FX>ib$P*GR3zn(Tj-C((5D0<ZWv#+r;?ZDP%bPy{PtYU
<O4D&ytWE5>GkF@+Kxf3-yb(Hy<txu&nvQ~)5PsdzY5htL{8P024|7t>5o!lLokpSs;S$`CJi^-hAIJB(~z`ls-s}fw4qAdj`fWM
OA*wT5I)Jcy<h=gW&cuOJ6GfNNr&3|(Gg9mIO%UIi;ew3_-Fm*1yMlQRCHU1TnnlUpqc#!kfqgQPqK8s7v2M}b|bY%#aR5o@wNSe
h(=Ifa1KQuU@y>yt3RlfzUaZ-pdw!*=X`l%Iq-K<0|8`E(uizoBoxJSC*0%e7#$K_St>1IxMwf?DpTN87Cu`u=&>Q!?`YY}nqj29
_qd*k^jT>Yvtm0ae?{<7vZ~z}2HcJNjfMYX$4zv^S%ZY}C}!Bm<KW;(Yte89F^a{g)W|*LJcM?tg~0krY=%T-6xqRV=I&+Oy&$vB
U@71ULfVDaZzb+%^Gl)8pDV`CN5D`BG~uiuchLzTN(I_b-I1-FYopYIe4Pwgl&M_8=kOp@4knXOZ$0;XPP@Ir$DP(beQzXpqgYN(
PahHR9G<~`A?i>zs2b@qSd@b()+X+G+NTlZT@n4MrKNaXVa`{9Q4!v@;_KD9)HsFCIKnC<@;yNVx3Jaa#8chCOtfXh$C@Tk+K`xd
8I~ihD5~;|nbW$U4!!ul!fYqxom_p8e!N96Gx0msA4V~Tqd-;am9s`@PEJaY!4mX@oJ|_1Bh<05Ws70dlf@<&l&Z&0dU2}a&cYhh
AZx!$(d!z}U1hJ}llQ3Lc_iiS-YjP@IOT;Ke1v?QJz5EN27*5Dw|0aQv;D9uSdo`bTmA1E_?L)9<l%)0<XK`_)iXJfip2FL2}46_
HCRR7)`5{6`tcDr<vJV>arElaF*dM;zdpqhGE5ohl{Hj4^CrlR{ez>MQ*g=Vy6TcxRs>EA?knw+ihPk~10SM(ETcLes|!1HtCU}I
Zl3|k8l!6^ze+(4^BV~E4eDk7QeN?Ey)V1KIRH7TNQn6s4k(;U_1NfnP?**-TmQH5L`b~O3E)CbyDi7fON(a+*{XMwgQr`jlRJ%L
lpuMY`k<Cj*^rqIcAYxO@NyfS>d6AY@%ygLBM}P&H_+0#l3ndEWtj3@kEL3C2mszDN$}TIs`4Kh?sG!9VQx3lI7^oOi;*=7flzzQ
)G=z|w}Uto)^&^aFGH;eQNIkP2|d24<-;!>PazHdob;jqd7fl7lE_>I3b=NAC=`vYmXMoPf3Sb?q}DrFQH_2J?|Oh>6Y4Hl&PE)R
VI{FIfw^POce$G+Sbv>~;m@y<>M4eyBVG)EQwoL(Grt7{T>;Crm@$gd3S<X^B_-`X`n;^;vuC9QxYTU=Tu<QGI(oh2M;Nx~I}sZ0
i3EdJYRTV2yk^<0`#zpC?Yb<MR)+>hG>Ybks;B}tQM<Qq@jR~^>3*>S3&uRQj5^1L67v$>^~7}tg1}$bd!zlI5WmhSA-YN?yxW*|
kGfK~2h1~tLk^_+D*5y!etyFL2j$4uExOA)!_XoOy13L9YPGVkpS5~JcOzE-$@>QrJntPCgR#PxJB}CzabeG{AQ&4S-)aJrcV;;)
*4`wP75)NzBhIpUJ$oJhZep+W+m<42@_J>a3Jh<6H;i$?D;%AZKbjM`I?m@DX-dw-k>&c@UW3d8f1%*oFbdAeLU&6OG|I}M`3dwN
8>yABE?l0lbfR{temo>ilnt)>lf>03Z$skYjT_+0z}}e(=$Xw!!OVF`_U5TG9d2BCsC=P4`2@V1U5a(1<-tLcvhSTq)5=EYS}zul
yBD*i#_ua<0v{esjE)r=Dz|l~N-uk+HpYgFvFkv(>IoNd%d-8JfxLZhm)XO9wFLlLk#RKBAB2&F>JT|^UL%xvJH-6hdX)`q0JTZY
I7Y|Y`9+HHB@bzQ1R;HQ8=6!Camq2E18Y|J6PR+Rm{E|`Jz-$#Kc7F~gJK`MXB6|)y^j}Bk7jp4oaM<#ox1R`I{D1EjLDg-dFL=6
zzYIS%Jv#%ZH?&1Bf6*oFH3qu&<~dDs<N83H?H8ZD#N!ASg!s2UGK3%$5&DKR-L^{-SJa`JwG@rSE7oIF$0iJ+FkpIW-U3E%PW|4
t#y_ePBSQ_v#?q4OL7BsXBVN^HZc0sac599Kt@KI0XgHuHF}%s(?s<a?LTd~xD>IjNh_C^$G7NgnLl$7DB5puoPmLryoM&3`_CT|
I3jww60mYzLdpN5`{Lom13@k2djQ2bGe-CU3r>9jb&Jzkl_j9aG_+A2j`O{==s84HzQ6M69CapUHI<irfIT{xe8VhJFQSsUEk)Cj
Oiu4~jyqJd&G=6C+T>1UmmDSd7^0J0-{1s4d77zt+@;m6dYUqX7+%u&Wwj&i{aef!OWpxN7t)`FSX~8BEz)@j<@=4dVdo`Uap%}k
Nptg{e|Whi7XqZ#JI)9(vGvw3Sl=UbY<(!RP@Z4eJzPWzj#?&BPA7(nLz$as;w0Auqhp)p5eHZi4xU09=8VUgzhD{?xg((SF5}rp
cG~uLnhaSh*NwXQ%ls|AAOcLDd{ZQnO(&kSIHcfd5fEJ{GBnbVbu3--B|_y=oJX=M_Os*eI_wU@%#&FQsE4s-z-$?-*igMeF&npA
pF|rMnz|Gpc(#u??a%ebOIr6YNK61=v#`Kf(FJ?SvUj7O75$|GG&%CAim?~qMAEHinc=a(00000@r13?2)=>a00EYl0_Dd8a1h>e
vBYQl0ssI200dcD
    ''').split(b'\n',1)
    a=json.loads(header)
    stream=iter(body)
    def integer():
        n=0
        for bit in (0,7,14):
            t=next(stream)
            n+=(t&127)<<bit
            if t<128:return n
        raise ArithmeticError('integer encoding')
    witness=[]
    for _ in range(41):
        rows,cols=next(stream),next(stream)
        n=next(stream)+256*next(stream)
        bank=[[0]*cols for _ in range(rows)]
        for j in range(cols):
            for row in bank:row[j]=integer()
        witness.append((bank,[next(stream) for i in range(n)]))
    check(next(stream,None) is None)
    u,v=direction(F(53,100));m=F(39,100)
    check(power(2,-v)<F(1,3))
    rows=[cover_record(m,u,v,k,12,12,a['radius'])for k in range(1,12)]
    check(not any(x.get('open')for x in rows))
    cells=sum(x['cells']for x in rows);check(cells==101)
    n,b=replay(a,witness)
    check(b==1175)
    print('Depth 12 excluded for every maximum.',cells,'cells and',n,'positive definite forms.',flush=True)

def mirror_expansion():
    S=1<<31
    G=2048
    H=1<<16
    W=1<<60
    def need(b):
        if not b: raise ArithmeticError('invalid enclosure')
    def ceildiv(a,b):return -((-a)//b)
    def cube_floor(n):
        need(n>=0)
        if n<2:return n
        # Round once for discovery, then check the bracketing integers explicitly.
        a=max(1,int(n**(1/3)))
        while a*a*a>n:a-=1
        while (a+1)*(a+1)*(a+1)<=n:a+=1
        need(a*a*a<=n<(a+1)**3)
        return a
    def upper_cells():
        """Positive 12-fold half moment, upper bounds in units of 1/S."""
        v=G*G;K=5
        def err(b):return ceildiv(b*S,8*v)
        x=[2*G*i for i in range(G+1)]
        y=[v-i*i for i in range(G+1)]
        d=[v+i*i for i in range(G+1)]
        U=[[0]*(G+1) for i in range(K+1)]
        eq=[2*err(76*4*(k-1)+1120) for k in range(K+1)]
        for i in range(G+1):
            U[1][i]=ceildiv(S*4*x[i]**3*y[i],d[i]**4)+err(304)
        # Descending control index is not necessary. T and A depend only on the two grid nodes.
        # Work in blocks of controls i so that the memory use stays small.
        for begin in range(G,-1,-64):
            end=max(-1,begin-64)
            block={}
            for i in range(begin,end,-1):
                X=x[i];Y=y[i];D=d[i]
                rows=[]
                for j in range(max(0,i-1),G+1):
                    m=x[j];n=y[j];J=d[j]
                    u=m*X+n*Y;l=m*Y-n*X
                    a=m*u;b=X*J*J
                    den=(D*J*J)**4
                    A=ceildiv(S*(u*J)**4,den)
                    B=ceildiv(S*m*l*(a+b)*(a*a+b*b),den)
                    rows.append((A,B*S))
                block[i]=rows
            # The single backwards diagonal dependency at a block boundary is supplied by
            # extending this block with four guard nodes on the low-index side.
            for j in range(end,max(-1,end-4),-1):
                X=x[j];Y=y[j];D=d[j];rows=[]
                for b0 in range(max(0,j-1),G+1):
                    m=x[b0];n=y[b0];J=d[b0]
                    u=m*X+n*Y;l=m*Y-n*X;a=m*u;b=X*J*J
                    den=(D*J*J)**4
                    rows.append((ceildiv(S*(u*J)**4,den),ceildiv(S*m*l*(a+b)*(a*a+b*b),den)*S))
                block[j]=rows
            for k in range(2,K+1):
                last=U[k-1];current=U[k]
                for i in range(begin,max(-1,end-(K-k)),-1):
                    j0=max(0,i-1)
                    row=block[i]
                    a,b=row[0]
                    lo=last[j0]
                    best=a*lo+b;z=best
                    for j1 in range(1,len(row)):
                        c,d0=row[j1];hi=last[j0+j1]
                        w=c*hi+d0
                        h=(a-c)*(hi-lo)
                        best=max(best,max(z,w)+((h+3)//4 if h>0 else 0))
                        a=c;lo=hi;z=w
                    current[i]=ceildiv(best,S)+eq[k]
        cells={}
        for k in range(1,K+1):
            A=[ceildiv(S*y[i]**4,d[i]**4) for i in range(G+1)]
            T=[ceildiv(S*x[i]**5*y[i],d[i]**6) for i in range(G+1)]
            b=[]
            for i in range(G):
                e=max(0,(A[i]-A[i+1])*(U[k][i+1]-U[k][i]))
                b.append(ceildiv(max(A[i]*U[k][i]+S*T[i],A[i+1]*U[k][i+1]+S*T[i+1])+ceildiv(e,4),S)+err(304*k+162))
            cells[k]=b
        return cells


    # Negative polygons with radial expansion at most A / C.
    A=1001
    C=1000
    CUT=W*C//A
    @lru_cache(None)
    def ray(i):
        need(0<=i<=H)
        return H*H-i*i,2*H*i,H*H+i*i
    def strip(previous,i,j):
        X,Y,U=ray(i);x,y,V=ray(j)
        a=ceildiv(max([0]+[q*X+z*Y for q,z in previous]),U)
        b=ceildiv(max([0]+[q*x+z*y for q,z in previous]),V)
        if a==b==0:return []
        t=U*V+X*x+Y*y
        if 25*min(a,b)>9*max(a,b):
            A=ceildiv((a+b)**2*V,2*t*b)
            B=ceildiv((a+b)**2*U,2*t*a)
        else:
            A=ceildiv(2*V*max(a,b),t)
            B=ceildiv(2*U*max(a,b),t)
        p,h=A*X,A*Y
        q,k=B*x,B*y
        if p>q:p,h,q,k=q,k,p,h
        out=[]
        if p<W<q:
            out.append((W,h+ceildiv((k-h)*(W-p),q-p)))
        for u,v in ((p,h),(q,k)):
            if u>W:out.append((W,ceildiv(v*W,u)))
            else:out.append((u,v))
        # A vertex on the kink of max(0,1-|q|/CUT) must be retained for charged labels.
        for i,(u,v) in enumerate(out[:]):
            if u>CUT:
                out.append((CUT,ceildiv(v*CUT,u)))
            for x,y in out[:i]:
                if (u-CUT)*(x-CUT)<0:
                    out.append((CUT,v+ceildiv((y-v)*(CUT-u),x-u)))
        return out
    def caps(box,parts=1):
        a=box[0][0];x,y,_=ray(a);need(x>0)
        prev=[(W,-(W*y//x))]
        left=[(*prev[0],0)]
        for j,(lo,hi) in enumerate(box[1:],1):
            n=max(1,min(hi-lo,parts))
            p=[]
            for i in range(n):
                p.extend(strip(prev,lo+(hi-lo)*i//n,lo+(hi-lo)*(i+1)//n))
            if not p:break
            # For projections in the first quadrant only the highest z at each q matters.
            m={}
            for q,z in p:m[q]=max(m.get(q,0),z)
            prev=list(m.items())
            # A vertical form is safely majorized on all rays by the two uncharged forms of slopes +/-1/W.
            for q,z in prev:left.append((q,z,1<<j) if q else (1,z,0))
        left.sort()
        out=[(-q,z,f) for q,z,f in reversed(left)]+[(q,z,f<<len(box)) for q,z,f in left]
        return out
    TOP=S**4
    D4=S*W**4
    def gauge(rows):
        # Rows (q,z) are sorted by q. Integer heights are rounded upwards by the caller.
        # Return floor-by-term of S*(3/2)*integral max_i ((q_i y+z_i)/W)^(-4).
        hull=[]
        for a,b in rows:
            l=0;d=1
            while hull:
                q,z,n,u=hull[-1]
                if a==q:
                    if b<=z:break
                    hull.pop();continue
                l=z-b;d=a-q
                if len(hull)>1 and l*u<=n*d:
                    hull.pop();continue
                hull.append((a,b,l,d));break
            else:hull.append((a,b,0,1))
        v=0
        q,z,_,_=hull[0]
        for a,b,n,d in hull[1:]:
            g=a*z-q*b
            if g<=0:return TOP
            v+=(-D4*d**4)//(2*q*a*g**3)
            q=a;z=b
        return v
    def lowered(row,scale,den):
        return [(q,z-scale*W*max(0,CUT-abs(q))//(den*CUT),f) for q,z,f in row]
    def root_relax(a,b):
        if b<=a:return 0
        return S-1-cube_floor((a*S**3-1)//b)
    def knot_est(row,base,weight,m,t,eta,full):
        # scale / den is a lower bound for the common decrement per unit of beta.
        base_rows=[(q,z) for q,z,f in row]
        low=lowered(row,t*eta,(1000-t)*(S-weight))
        h=1<<m
        mask=[2*i for i in range(h)]
        if not full:
            rough=base+len(row)
            values=[0]
            for j in mask[1:]:
                g=gauge([(a,b if j&f else z)for (a,b,f),(q,z)in zip(low,base_rows)])
                values.append(root_relax(base,2*g-rough))
            return min(weight*p+(S-weight)*q for p,q in zip(values,reversed(values)))//S
        q=[[0]*h for _ in range(h)]
        for i,mi in enumerate(mask):
            for j in range(i+1):
                flags=mi|(mask[j]<<(m+1))
                if flags:
                    g=gauge([(a,b if flags&f else z)for (a,b,f),(q0,z)in zip(low,base_rows)])
                    q[i][j]=q[j][i]=root_relax(base,g)
        return min(weight*q[i][j]+(S-weight)*q[h-1-i][h-1-j] for i in range(h) for j in range(i+1))//S
    MESH=(33,72,126,184,259,365,500,650,820,955,1000)
    QUICK=(72,184,500,955,1000)
    def lift(row,B,base,m,stage):
        if base>8*B:return True
        if base<3*B or not B:return False
        r=cube_floor((base*S**3)//B)
        if 2*r>=3*S:
            # omega >= (1-d)/(2-d) with d=(1+1.5r)(2-r)/(1+r).
            h=(2*S+3*r)*(2*S-r);v=2*S*(S+r)
            w=max(S//3,S*(v-h)//(2*v-h))
        else:w=S//3
        eta=cube_floor(TOP//base)
        moment=0;prev=0;g0=S;best=0
        for t in (QUICK if stage==1 else MESH):
            d=knot_est(row,base,w,m,t,eta,stage>2) if t!=1000 else 0
            best=max(d,best)
            g=S-d*(1000-t)//1000
            moment+=(t-prev)*S**4*((1000-prev)*g+(1000-t)*g0)//(10**6*g0*g0*g*g)
            g0=g;prev=t
        return r**3*moment>(2*S+3*r-2*best)*S**3
    def positive(cells,l,h):
        i=min(G-1,l*G//H);j=max(i+1,ceildiv(h*G,H))
        return max(cells[i:j])
    def screen(box,cells,stage,parts):
        rows=caps(box,parts)
        p=ceildiv(positive(cells,*box[0])*A**4,C**4)
        t=gauge([(q,z)for q,z,f in rows])
        if t>8*p:return 1
        if stage and lift(rows,p,t,len(box)-1,stage):return 2
        return 0


    def cover(P,k,half,limit=900000):
        need(half in (5,6) and 1<=k<half)
        m=half-k
        count=[0]*7
        unresolved=[]
        def visit(box,depth):
            count[0]+=1
            if count[0]>limit:raise ArithmeticError('branch limit')
            count[6]=max(count[6],depth)
            lo=[v[0]for v in box];hi=[v[1]for v in box]
            for j in range(2,m+1):lo[j]=max(lo[j],lo[j-1])
            for j in range(m-1,0,-1):hi[j]=min(hi[j],hi[j+1])
            if any(a>b for a,b in zip(lo,hi)):
                count[1]+=1;return
            box=tuple(zip(lo,hi))
            stage=(0 if half==5 or k in (1,5) or depth<6 else 1 if depth<17 else 2)
            r=screen(box,P[k],stage,1)
            if r:
                count[2 if r==1 else 2+stage]+=1
                return
            if half==6 and depth>=27 and depth%4==3:
                if screen(box,P[k],3,3):
                    count[5]+=1;return
            x=max(range(m+1),key=lambda j:(hi[j]-lo[j])*(195 if j==0 else 123 if j==m else 100))
            mid=(hi[x]+lo[x])//2
            if mid==lo[x] or depth>=41:
                if len(unresolved)<4:unresolved.append(box)
                if len(unresolved)>=4:raise ArithmeticError((k,unresolved,count))
                return
            visit(box[:x]+((lo[x],mid),)+box[x+1:],depth+1)
            visit(box[:x]+((mid,hi[x]),)+box[x+1:],depth+1)
        visit(((0,H),)*(m+1),0)
        need(not unresolved and count[0]+1==2*sum(count[1:6]))
        return count
    p=upper_cells()
    total=0
    for h in (5,6):
        for k in range(1,h):
            total+=cover(p,k,h)[0]
    print('Mirror section obstruction at 1001/1000.',total,'boxes.',flush=True)

def four_labels():
    from fractions import Fraction as F
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def cross(x,y):
        return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3]for i in range(3))
    def geometry(rows,S):
        pts=[];faces=[[] for p in rows]
        for i,j,k in combinations(range(13),3):
            a,b,c=(rows[h]for h in (i,j,k))
            D=dot(a,cross(b,c))
            if D==0:continue
            X=[sum(t)*S for t in zip(cross(a,b),cross(b,c),cross(c,a))]
            if D<0:X=[-u for u in X];D=-D
            slack=[D*S-dot(n,X) for n in rows]
            if min(slack)<0:continue
            assert slack.count(0)==3, [h for h,z in enumerate(slack)if z==0]
            v=tuple(F(x,D)for x in X);pts.append(v)
            for l in (i,j,k):faces[l].append((set([i,j,k])-{l},v))
        assert len(pts)==22 and len(set(pts))==22
        vol=0;mom=[F(0)]*3
        dvd=[F(0)]*13
        for n,ring in enumerate(faces):
            assert len(ring)>=3
            x=ring[0][1];p=0;seen={p}
            for step in range(1,len(ring)):
                inds=[i for i,(l,v)in enumerate(ring) if i not in seen and ring[p][0]&l]
                assert len(inds)==(2 if step==1 else 1)
                i=inds[0];y=ring[p][1];z=ring[i][1]
                if step>1:
                    dv=abs(dot(x,cross(y,z)))
                    assert dv>0
                    dvd[n]+=dv;vol+=dv
                    for j in range(3):mom[j]+=dv*(x[j]+y[j]+z[j])
                p=i;seen.add(p)
            assert ring[p][0]&ring[0][0]
        cen=[m/(4*vol)for m in mom]
        dist=[S-dot(v,cen)for v in rows];assert min(dist)>0
        q=[tuple(F(u,d)for u in x)for x,d in zip(rows,dist)]
        weights=[a*d/(S*vol)for a,d in zip(dvd,dist)]
        assert sum(weights)==1 and min(weights)>0 and max(weights)<=F(1,4)
        for h in range(3):assert sum(l*v[h]for l,v in zip(weights,q))==0
        return q,weights,len(pts)
    def example():
        # The first four normals form a bounded regular tetrahedron containing the origin.
        A=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
        e=F(1,100)
        for t in range(-4,5):
            x=F(1-t*t,1+t*t);y=F(2*t,1+t*t)
            b=-(1+e-e**5*F(t**3,4*(1+t*t)))/3
            A.append(tuple(b+e**2*u for u in (x+y,-x+y,-2*y)))
        D=math.lcm(*(u.denominator for v in A for u in v))
        rows=[tuple(int(D*w)for w in q)for q in A]
        q,L,n=geometry(rows,D);seen=set();terms=[]
        for i in [1,2,3]:
            s=[-dot(A[i],v)for v in q]
            order=sorted([j for j in range(len(s))if j!=i],key=lambda j:-s[j])
            B=order[:3];gap=s[order[2]]-s[order[3]]
            delta=s[i]+sum(s[j]for j in B)
            assert s[order[2]]>0 and gap>0 and 0<1600*delta<gap
            assert set(B)==set(range(4))-{i}
            seen.update(B);terms.append(delta/gap)
            assert sum(L[j]for j in B)>F(2,3)
        assert seen==set(range(4))
        return dict(faces=len(q),vertices=n,union=sorted(seen),max_ratio_rounded=round(float(max(terms)),11))
    def audit():
        # h0=(1-y/4)^3-(1-y)(1-y/4)^6/(4*(1-y/4)^4)
        #    =3/4*(1-y/4)^2
        # The tangent to S^(1/3) gives this lower bound up to the mean.
        T=F(1)
        def bound(t,xi):
            assert 0<t<=T
            return F(3,4)-t/4+3*t*t/128-2*xi/(3*t*t)
        a=bound(F(8,35),F(1,466));b=bound(F(3,20),F(1,1600))
        assert a>F(2,3) and b>F(694,1000)
        # With one or two positive supports, use the mass cap k/4.
        c=[F(3,2)*t*t*(bound(t,0)-F(k,4))for k,t in [(1,F(1)),(2,F(3,4))]]
        assert c==[F(105,256),F(4185,65536)]
        return dict(lower=str(a),old_lower=str(b),one_two=list(map(str,c)),example=example())
    print('Four-label lemma and example.',audit(),flush=True)

def sharp_moment():
    from fractions import Fraction as F
    def prod(a,b):
        v=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        return v
    def sub(a,b):
        c=[0]*max(len(a),len(b))
        for i,x in enumerate(a):c[i]+=x
        for i,x in enumerate(b):c[i]-=x
        while len(c)>1 and not c[-1]:c.pop()
        return c
    def scale(a,x):return [z*x for z in a]
    def diff(a):return [i*x for i,x in enumerate(a)if i]
    def deriv(a,b):return sub(prod(diff(a),b),prod(a,diff(b)))
    def at(a,x):
        val=0
        for c in reversed(a):val=c+x*val
        return val
    D=[1,1,1];L=[3,2,1];N=[1,2,3]
    P=[1,6,-6,-16,-15,-6]
    def value(r):
        d,l,n=at(D,r),at(L,r),at(N,r)
        return n/(d*l),6*n/l**2
    def tangent(r):
        assert at(P,r)<0 and 0<r<=1
        d,l=at(D,r),at(L,r)
        a=12*(1-r)*(3*r*r+6*r+1)*d*d
        b=-a/(l*at(P,r))
        w,y=value(r)
        return b,y+b*w
    def bound(target,bits=30):
        lo,hi=F(468,1000),F(1)
        assert 0<target<tangent(lo)[0]
        for _ in range(bits):
            z=(lo+hi)/2
            if tangent(z)[0]>target:lo=z
            else:hi=z
        x,a=tangent(hi);y,b=tangent(lo)
        assert x<=target<y
        return ((y-target)*a+(target-x)*b)/(y-x)
    def audit():
        if not __debug__:raise SystemExit('Assertions required')
        assert deriv(N,prod(D,L))==P
        J=sub(prod(diff(N),L),scale(prod(N,diff(L)),2))
        assert J==scale(prod([1,-1],[1,6,3]),2)
        assert deriv(D,L)==[1,4,1]
        I=prod([1,4,1],prod(D,D))
        Z=deriv(I,P)
        assert Z==[0,36,204,492,642,510,186,-24,-66,-30,-6]
        assert min(Z[:6])>=0 and sum(Z[6:])>0
        lo,hi=F(4679,10000),F(468,1000)
        assert at(P,lo)>0>at(P,hi)and sum(x*y<0 for x,y in zip(P,P[1:]))==1
        for _ in range(56):
            z=(lo+hi)/2
            if at(P,z)>0:lo=z
            else:hi=z
        def box(poly):return at(poly,lo),at(poly,hi)
        dl,dh=box(D);ll,lh=box(L);nl,nh=box(N)
        wl,wh=nl/(dh*lh),nh/(dl*ll)
        al,ah=6*nl/lh**2,6*nh/ll**2
        assert F(36993019,10**8)<wl<wh<F(36993020,10**8)
        assert F(90118434,10**8)<al<ah<F(90118440,10**8)
        assert value(F(2,3))==(F(297,817),F(1782,1849))
        H=F(201,200);T=F(1,4)
        t=9*T/(8*H)
        cap=2*H*bound(t)-T
        assert cap<F(417919,214400)
        return dict(r_interval=[str(lo),str(hi)],maximum_w=round(float(wl),12),endpoint_a=round(float(al),12),example_upper=round(float(cap),12),example_margin=round(float(F(397,200)-cap),12))
    print('Face moment envelope.',audit(),flush=True)
if __name__ == "__main__":
  import sys
  if not __debug__:raise SystemExit('Run with assertions enabled.')
  if sys.argv[1:] not in ([],['--supplement'],['--extension']):
    raise SystemExit('Optional argument is --supplement or --extension')
  supplement=sys.argv[1:]==['--supplement']
  extension=sys.argv[1:]==['--extension']
  if supplement:
    _,_,covered=cap_paths_proof()
    verify_paths12(covered)
  else:
    terminal_chain()
    four_labels()
    sharp_moment()
    if extension:
        mirror_expansion()
        raise SystemExit(0)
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


CASES=json.loads(unpack18('''
{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;3N4CN?iagp1?+vTFx~I8O0C=B}6q-@#BUKs@PktBP)|<Jb}^<+_4qo5*%e+D_3kqJC;V8
3kVk!S-LlqtNOc(wHg|WStMN$!sCGS0}zdIq%7p_$=w>o6>7Fg?E8Fx`UMb${c_Jo0+sL4by+VrI&Wfq?u7c5mlIVbQd0+0?{MMN
e`lu;#N`}BBIx(6=hNzmCtvnubvzPx!2H`+kxKeDdTJ*G_4MqdPf58%c^f~uITZ%R>jxXZaj+r;m7O3#73@unY(F!a1e#=COkalp
c;+d7*^HZUSuc3BdFyfTN*6?$f@9-P*u1`0rAMw+Xw1PN&VjbUL}HE9U&y#$?1D9FJDc`2EI#zEN{Ya5$0!>BgX?RN{>I!HhKvQ7
@BV8G%5EUvnjAg1>`)E-1g$zqbrT2RRqIerDx>H_^w|v`w-+$Wwwi!1<^`^B4+%3n`Ey#j`k*m|xh+}k|DBX(o?sw(luH|y;p8Pj
@?@Ye>xur}-Koe`{QiUWnxJJ0j|Y||1P^?YD6$OB=u7|Uf&yq)hU~J72B!iT&zuzF@jt4U8a3J6hiM6p{yTR*GjuWVsKSI}gCE|}
qwSb;++``ux*nyU_tMix`tSm>&q#3ax>ieN=VYolfkY>NJT@PgH?s*Op7-E^UmAY0<kju=YibL*FS%4QH=jv3^@_Yg?%T@{uPmUl
1qL9v5L>ebsP*9}IS5)K({uJ)Vl>D&VcAH@^!ykj;ICm>-|7Zf%IB~ih5koAfVhoJGyUqf$frt=V*U1Z@5O*>cou2jPFnz_h6&V-
L}U7tKGY7w#`XczTx{B8y*6x$&b40@S)|<S0w5}hc;8FYQs8sn)B-*RkN4Qgj6cQks)TI>=^P&SfTOJ%>)bR60aSPuTzR(Ag191o
qe4tB9lhdH14QR;2~N|-2=16!PkOXD04tJ~aV+f{;oP^hgpe}bt|Ag-p+66ySx2i+ysA2$ZR{?Yn!4|7>uhscUD#ktw6yhQ^?S16
5b4QK$sqZ)vj>5V@n6r$J9jkWPUo;?ed7F}$AJ-74cWnF7)TD|M>s_VdPnH$glwUbRWv|RWNSrg)UtkDPrqOfWzA3}=tZcKY!ajx
Q~|YkiMadurjzgNWQ}byhD3jmoLdXO$cuqKhQKuXAQql2``HK9)?s*FYgcR4KzZU{_#p^+7;nvLo$r5{x80g8Z)^0U_NPGjlObuR
DwkuP<Ur>=Pf7-@ht@DvLIp+blU&gUJl%N?<zT(<vPP6&GQHK<s3gMuH%DMypDSqjUCy`(ps11}zL_WO&1_VUxF-~yoeL#h(TC5U
LL*}pZ*H{z^<eL6Zjfq&G*tu#*Cb&x>e1)hY-4TfRw&a<ELNY_+Vy4u2DglYTRnjVP8|Rd@=Vl4sP^MRR+#1Q%7Hlgco=JO)lHBm
0AE8OJEN8(0rq;WfE5*UEPtvwbeya-jefBJV%Z1}PI|tk@gBpGp<Uu_&?|aSN0ouQLtpq5ggj@tx@%AI?j@-`oLy!Zq8QGocwaDT
bI;TWg6K-{EVa=}q+AFLwzo6+yrDGjrL%DJA;ar6Z}62Z_%Xg7q&VMh7KtM-CKNr-KF6-U9w9x`jMP;G@H;EE6|mLB;_I>I0u2-P
a-6~PTI!~XCiGHREtzS&uyT0nmWp>T-@U1k+EGjlRYx8->4Qolp>?}@YWCs>Lj^Q_tpT!oEMMgop|U+1*wJW7^Lor!xhTU~J^AG^
S@Es#dv5;!%9!V#G3;nHh|fCUaqd<umZ)9G41F&OfIXTyP0FvCvS^aL7&MyAnh<<87BDKV(v~;0sd$+{!X562zTAivlP-)2tF_HX
E4U=YjqRl*dRj%02{o?2^JwPmqAs6o&J8uPZ@Z}bncCm~mmI}Y&FAx3%w2<W6Nynv*zq4c*>%xiK`rib><&CHOmMLEs{P{bdS|0l
g^A-Mj+!~qsrjfw;FAo_>;Rtz_qp1o{(;Cjp)9!d(*O_b6#OWxf22;Q+g9KEj{rVIj)oUs0;u_%+)!g%Cam#om=9{WMq*Pj>ycsz
eUrvufcElg8D$yAlI31O((Tyu5f<XYJ`)3(ic(Bdbw^mq*<>K<Qzb}}WrW~q!dF@LWv%MB*bSjSm49+>#oy1fz=bd>z$D1{cBAks
i+>ah7-3n9WSx`C>JGg<;AwqI9%aVzOY>%A-<eZjYjn~42ua>4J@gldk$(Lb_E}XcfZ)&I2NA%=_975)5Hg%=rMA?u17M@t7B<kl
6DOc^PWTDBgV-N#25GD61goqir&siP%ce_XDw{|j4yqcm;6>@r-d06K=&~gNVjfT<jw<*%*4RV?k%U3NC!}051X4%z1=V?hR12{4
>(4W9ER&q<xCD<%vc0n+WhD8(=~Akm#@vLvO-`cXMRj=)6>%!vezw)7W7%u_DUp>qqM2D>o>^1TIh@_S`a1N@N}`S6d!+*4Wj92C
*8eruW;qDJ8N1J46`T|S?jnYG&ymCn!woZl{{w|_WfF`0)8U6-D$fTsjPP3cCqg;%@F>bDKJXq~FLD^$UYOPQq+t*}^MpHDC|ub2
bHNrW*$F{-2i<3_M^7_KCtGAV;1+rX&QpVE#hPWI+bZs2Rl7LHlnG2K-8kjC_x5!@S{3nXuZ{CdqZoh_#VRi9lG0!YnAR2pmjCi-
{6JmDGg)lD(Ey=7$Zl*Tff<BkjeDOGK|OGd9NdH#*TKf(w`Q1uc_LtFa(#52G=>hMs;HH`r0Y+F(i7FX7cE*|E_7BVcmImZ-=*}7
rsb^z&|WVQ3-1zjYwGjSOwOvK20A|1eQ`%lvxHi!SDy^H4d~yIS?XiVbPO|ILmhPw+G>Nw|1zMt`2_jb76y<fL`5(~%qb|~sxTIA
nX30{>HJBO$^ev;%wWc<;^<Uxf(!>l&F&bM@?y!6_X_~;ES}F_r)sS&$t|CLD&ARCxY_eCvD@}f=eRotxs+lv&#9lJ=nkLdX)=6C
`Y!p>B=pKCS(bf~Sz;o-DQKgvUITFyq#k1sjCFnV+d@VSKm2-M15Isc4e;fjv0rV{=a+3d1-82v(z0IRvCz5~Yt>zSK6LNXw!Czh
4Q@E>VaCvA<|s~;-~s@N?>;<Q`du^IM8Rwz+>f~oLF#?xL&Qhkbo7D!8Z^*=gj=FKh%&7~tA|V3nBD1V(`X2%Vh}n9=D8{d%b$1H
epC%%s_H-N%1!3mf&c<m0v>@qefrHzqI1#Fj*6SOM5Ia6Nhb=ZjC6+z@-H_{w34I^Xq9?O8A=Ov$=nS`w%sghdG`J<Q(y!uXXbrj
6!dpmay?=m($gh}pX*CYThLBVDoZiH2nZ0CVm$Y#AT;d6QLQ1!A#MJLs5soXb;(^2$<d4-S0tTrFl%Tl<<oV)9fpTd-0U2!%5N#P
RJ`kG(Wx@g0I)DsgN{hRK&$?zmoWhh8Q1(nkpoARoZ(X!JJSp2u3CSMM6?Ig)Wlv5!I~Q=9>q>qrfC;I{1LQeq==(E8N`+0!H0Nb
3sOovSDY39ha#A^4^vO~PUr$q$Q!KW+*ct4GvfUbWTf)H+L_*pzK)=5fK?sK#H!>V@%b<Y;;w(jf;lh4z&(jcl1s%kENoVpBT<QZ
kN-@5hJ5;XK61{rg~%ti%G3Z9A)V>pKg<G+SHUSCSzp~<>b~Y<6hwwju=oTK@5OJQ8J&}4jl1=4Giy*HCSN`es!cJP^!xavYfhT2
qwS@t6(>4yMuG?gW!hgPb7D31bn`j%8j}c9zwIoi=fsj@c2TS|$sn+JT!9YYs(0Embs}k`6|Ag&A*_seMDjgCnpn&XsHPq0q1}1`
(M!WyNG_z;?&Vv$h{H?Jm0xi&abY`#af;9c`H=;`Xe_edRN-0r)PY?+$wrQjrtWtiT84exgyIb*sQ*6}@&x0r@L5%fiu2o1Jb!AX
sI$AkSOT$1W{iIh@AQcZLX8fyQ(|1;24J=*rcTi!YmIHUt}K4mE~MoqTJfc&s?V5O{-%?tM}J`}W8$0KjwBp!*=E3Q!m2BZt8?-#
lM*-A8^!n%DAVN-qsFa_o~vJL*Guf1F@pjKGbND%YX~4Sy4wcZ>ck)lf%gTG<LaR7=xu;%JWCeaLMdV6iZ$5AJ*ga6eQv5H75R~>
-c3ZO=7KZ~OR+D_%4E+Ja6PC<{pe%Z<!$o#+NEK>6t`bcWyE<D*{X2fV*vV_{l2kTpoDng2~%T1vKY>5uJb+2V=F_1<zC;iWwMsd
JFM0R(l7adE`rIb(kCh%IIoIi|Lwejm;xf4j0dUPt%#FXHF+S!wy>Rc5FLSyuQszgCM7DyTA|9fE^x6G{$nX0yNGhhX@K+;nNwYU
MnZ>z2n_XfsEGf%h;NBuM)4*{0W~(~>)GTOWa}V)8ccZ{tAECR-cNFRtr?jdXNc>Y<}ZGrl&vG=*F9wuokUR1jqNw=v75ujEbRX)
IXWo$BpMszuD5#xFD_t+%2(Uy1m^iJ06)FJltpCXZ^=I8DqseCDTM8$&)}xVLh4>gCT}L8MuhAJE=Xk&5o(Vd$$S+baEQS}ydAEf
)Qy#s-Pe*e;WL2^OH+O#w+W!TEv*SP=J{_46W4%XN|Tb96pC`zOULgTbMs-K)6Sa5s&!;yq5TGDta6H@MaVTw9JgfHsr})i4z4_A
)XXF=qOGQ?(9<O|ga~#M0xNb9ckRBU*u!SW)mD};oW%y*$G>AU``V;2EP%<I@Blorm+IvAEy9W2NrAEkGZAs2+r-7t&U%S;?4P!E
GL?ZlsdE+e000004*baB<a{iE00HJ4`bPi&M>|$JvBYQl0ssI200dcD
'''))
for entry in CASES:
    entry['gauge']=tuple(entry['gauge'])
    for field in ('A','tr'):entry[field]=list(map(tuple,entry[field]))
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
    ids=[i for i in survivors if i not in excluded]
    pairs={(i,t) for i,ends in zip(ids,left) for t in ends}
    if not (all(left) and len(pairs)==219 and (12485,12) in pairs and
            parents(trees(13)[12485])==[-1]+list(range(12))):
        raise ArithmeticError('terminal path')
    # The default command proves that a depth-twelve maximum is impossible.
    pairs.remove((12485,12))
    if len(pairs)!=218 or len({i for i,t in pairs})!=69:raise ArithmeticError()
    print('With the interval run and the 99-tree input, at most',len(pairs),
          'pairs on 69 trees before any inherited mark filters.')
    # Forget only label names, preserving the root, edges and the marked vertex.
    by_depth=[set() for _ in range(13)]
    raw=[0]*13
    for i,t in sorted(pairs):
        p=parents(trees(13)[i])
        j=t
        d=0
        while j:
            j=p[j]
            d+=1
        raw[d]+=1
        by_depth[d].add(canon(p,(t,)))
    sizes=list(map(len,by_depth))
    if raw!=[0]*5+[35,40,49,44,25,16,9,0] or sum(sizes)!=204:
        raise ArithmeticError('marked isomorphism classes')
    print('Marked classes by depth 5 to 11:',sizes[5:12],'total',sum(sizes))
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
