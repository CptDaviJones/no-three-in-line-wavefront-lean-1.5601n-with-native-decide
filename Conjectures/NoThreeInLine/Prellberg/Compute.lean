import Conjectures.NoThreeInLine.Prellberg.Tables

/-!
Executable integer checker for the warped clock. No external program or
floating point computation is called. Coordinates are in ticks and time is
in hundred-millionths. A chart uses two endpoint estimates per direction
bin, each with a component for every corner of the root square.
-/
namespace Wavefront.Prellberg.Check

def A : Nat := 8192
def P : Nat := 327680
def S : Nat := 100000000
def D : Nat := 6400000

structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int
deriving Repr, Inhabited

namespace Quad
@[inline] def fill (x : Int) : Quad := ⟨x,x,x,x⟩
@[inline] def map (f : Int → Int) (v : Quad) : Quad := ⟨f v.a,f v.b,f v.c,f v.d⟩
@[inline] def zip (f : Int → Int → Int) (v w : Quad) : Quad :=
  ⟨f v.a w.a,f v.b w.b,f v.c w.c,f v.d w.d⟩
@[inline] def add (v w : Quad) := zip (·+·) v w
@[inline] def swap (v : Quad) : Quad := ⟨v.a,v.c,v.b,v.d⟩
@[inline] def total (v : Quad) := v.a+v.b+v.c+v.d
@[inline] def peak (v : Quad) := max (max v.a v.b) (max v.c v.d)
@[inline] def bot (v : Quad) := min (min v.a v.b) (min v.c v.d)
@[inline] def tab (f : Nat → Nat → Int) : Quad := ⟨f 0 0,f 1 0,f 0 1,f 1 1⟩
end Quad

structure Cell where
  i : Nat
  j : Nat
  h : Int
  φ : Quad
deriving Repr, Inhabited

def cell (i j : Nat) : Cell :=
  ⟨i,j,((H i j + 3999)/4000 : Nat),Quad.tab (fun a b => Phi (i+a) (j+b))⟩

structure Box where
  x : Nat
  y : Nat
  d : Nat
deriving Repr, Inhabited

@[inline] def Box.sub (b : Box) (a c : Nat) : Box :=
  ⟨b.x+a*(b.d/2),b.y+c*(b.d/2),b.d/2⟩

def macroBox (c : Cell) : Box := ⟨c.i*A,c.j*A,A⟩

@[inline] def interp (q : Quad) (x y : Int) : Int :=
  q.a*A + (q.b-q.a)*x + (q.c-q.a)*y + (q.a+q.d-q.b-q.c)*min x y

@[inline] def phi (c : Cell) (x y : Nat) : Int :=
  interp c.φ ((x:Int) - ↑(c.i*A)) ((y:Int) - ↑(c.j*A))

@[inline] def loSqrt (x : Nat) : Nat := Nat.sqrt (30517578125*x)

@[inline] def lower (c : Cell) (x y : Nat) : Int :=
  ((loSqrt x:Int) + (loSqrt y:Int) + phi c x y / A) / 256

@[inline] def ceilQ (a b : Int) : Int := -((-a) / b)

def upperSqrt (x mid : Nat) : Int :=
  let u := max 1 (loSqrt mid)
  ceilQ ((S:Int)*S*x + (P:Int)*u*u) (2*(P:Int)*u)

def deadlines (c : Cell) (b : Box) : Quad :=
  Quad.tab fun i j =>
    let x := b.x + i*b.d
    let y := b.y + j*b.d
    ceilQ (upperSqrt x (b.x+b.d/2) + upperSqrt y (b.y+b.d/2) + ceilQ (phi c x y) A) 256

def nodes (c : Cell) (b : Box) : Quad :=
  Quad.tab fun i j => lower c (b.x+i*b.d) (b.y+j*b.d)

structure Tile where
  cell : Cell
  t : Quad
deriving Inhabited

def tile (i j : Nat) : Tile :=
  let c := cell i j
  ⟨c,nodes c (macroBox c)⟩

def tiles : List Tile := (List.range 40).flatMap fun i => (List.range 40).map (tile i)

structure Cut where
  box : Box
  down : Bool
  u : Int
  v : Int
  t : Int
  h : Int
deriving Inhabited, Repr

def cut (b : Box) (h : Int) (q : Quad) (down : Bool) : Cut :=
  let u := if down then q.b-q.a else q.d-q.c
  let v := if down then q.d-q.b else q.c-q.a
  ⟨b,down,u,v,q.a,h⟩

inductive Atom where
  | edge (x y d : Nat) (w : Int)
  | tri (f : Cut)
deriving Repr

def edges (b : Box) (h : Int) : List Atom :=
  [.edge b.x b.y b.d h,.edge b.x (b.y+b.d) b.d (-h)]

def partialBox (b : Box) (h : Int) (q : Quad) (t : Int) : List Atom :=
  let a := if min (min q.a q.d) q.b ≤ t then [Atom.tri (cut b h q true)] else []
  let e := if min (min q.a q.d) q.c ≤ t then [Atom.tri (cut b h q false)] else []
  a ++ e

def donors (c : Cell) (low high : Int) : Nat → Box → Quad → List Atom
  | 0,b,q =>
    if q.bot > high then [] else if q.peak ≤ low then edges b c.h
    else partialBox b c.h q high
  | fuel+1,b,q =>
    if q.bot > high then [] else if q.peak ≤ low then edges b c.h
    else
      let f := fun (e : Box) => donors c low high fuel e (nodes c e)
      f (b.sub 0 0) ++ f (b.sub 0 1) ++ f (b.sub 1 0) ++ f (b.sub 1 1)

def paint (low high : Int) (dep ext : Nat) (a : Tile) : List Atom :=
  if a.cell.h = 0 then [] else
    donors a.cell low high
      (if a.cell.i = 0 ∨ a.cell.j = 0 then dep+ext else dep) (macroBox a.cell) a.t

def push (a : Atom) (s : List Atom) : List Atom :=
  match a,s with
  | .edge x y d w, .edge u v e z :: t =>
    if x == u && y == v && d == e then
      if w+z == 0 then t else .edge x y d (w+z) :: t
    else a::s
  | _,_ => a::s

def compress (s : List Atom) := s.foldr push []

def scene (q : Quad) (dep ext : Nat) : List Atom :=
  compress (tiles.flatMap (paint q.bot q.peak dep ext))

structure Root where
  x : Int
  y : Int
  d : Int
  tau : Quad
deriving Inhabited, Repr

def root (b : Box) (q : Quad) : Root := ⟨b.x,b.y,b.d,q⟩
def Root.swap (p : Root) : Root := ⟨p.y,p.x,p.d,p.tau.swap⟩
@[inline] def Root.lo (p : Root) (neg : Bool) : Int :=
  if neg then -(p.y+p.d) else p.y
@[inline] def Root.hi (p : Root) (neg : Bool) : Int :=
  if neg then -p.y else p.y+p.d

/-! A pair of endpoint estimates throughout one slope bin. -/
structure Ends where
  l : Quad
  r : Quad
deriving Repr, Inhabited

def zero : Quad := Quad.fill 0
@[inline] def constEnds (a : Int) : Ends := ⟨Quad.fill a,Quad.fill a⟩
@[inline] def Ends.add (a b : Ends) : Ends := ⟨a.l.add b.l,a.r.add b.r⟩
@[inline] def Ends.map (f : Int → Int) (a : Ends) : Ends := ⟨a.l.map f,a.r.map f⟩
@[inline] def Ends.total (a : Ends) := a.l.total + a.r.total

/-!
For a numerator z and endpoint denominators a,b, the affine upper bound
with endpoint values x,y is checked by x*a ≥ z, y*b ≥ z and
x*b+y*a ≥ 2*z. This is quadratic Bernstein positivity.
-/
structure LR where
  l : Int
  r : Int
deriving Inhabited

@[inline] def up (z : Int) (n a b : Nat) : LR :=
  let v := z.natAbs*n
  if a == 0 || b == 0 then
    let u := -((v / (a+b) : Nat) : Int)
    ⟨u,u⟩
  else if z ≥ 0 then ⟨((v+a-1)/a : Nat),((v+b-1)/b : Nat)⟩
  else
    let l := v/a
    let r := v/b
    let e := (((l*b+r*a-2*v)+(a+b)-1)/(a+b):Nat)
    ⟨(e:Int)-l,(e:Int)-r⟩

@[inline] def up4 (z : Quad) (n a b : Nat) : Ends :=
  let p := up z.a n a b
  let q := up z.b n a b
  let r := up z.c n a b
  let s := up z.d n a b
  ⟨⟨p.l,q.l,r.l,s.l⟩,⟨p.r,q.r,r.r,s.r⟩⟩

structure Wall where
  z : Quad
  n : Nat
  a : Int
  b : Int
deriving Inhabited

@[inline] def Wall.step (g : Wall) (k : Int) := g.a + g.b*k
@[inline] def Wall.offset (g : Wall) (k : Int) : Ends := up4 g.z g.n (g.step k).toNat (g.step (k+1)).toNat
@[inline] def Wall.rank (g : Wall) (k : Int) :=
  let t := g.z.total
  let a := (t.natAbs*g.n / (g.step k + g.step (k+1)).toNat:Nat)
  if t < 0 then -(a:Int) else (a:Int)

@[inline] def Wall.ok (g : Wall) (k : Int) : Bool :=
  let a := g.step k
  let b := g.step (k+1)
  (a > 0 && b > 0) || (a ≥ 0 && b ≥ 0 && a+b > 0 && g.z.peak ≤ 0)

structure Pair where
  hi : Wall
  lo : Wall
deriving Inhabited

@[inline] def select (p : Pair) (g : Wall) (k : Int) : Pair :=
  if g.ok k then
    if g.rank k < p.hi.rank k then ⟨g,p.lo⟩ else p
  else
    let h : Wall := ⟨g.z,g.n,-g.a,-g.b⟩
    if h.ok k && h.rank k < p.lo.rank k then ⟨p.hi,h⟩ else p

@[inline] def outer (p : Root) (b : Box) : Pair :=
  let u := (b.x:Int)-p.x
  let v := u-p.d
  ⟨⟨⟨u+b.d,v+b.d,u+b.d,v+b.d⟩,1,1,0⟩,
   ⟨⟨-u,-v,-u,-v⟩,1,1,0⟩⟩

@[inline] def plane (p : Root) (n s a b c e : Int) : Wall :=
  let r := c-a*p.x-b*p.y
  let f := a*p.d
  let g := b*p.d
  let q := p.tau
  ⟨⟨r+e*q.a,r-f+e*q.b,r-g+e*q.c,r-f-g+e*q.d⟩,n.toNat,a*n,b*s⟩

structure Wedge where
  both : Pair
  first : Wall
  second : Wall
  third : Wall
  size : Int
  h : Int
deriving Inhabited

@[inline] def wedge (p : Root) (n s : Int) (f : Cut) : Wedge :=
  let x : Int := f.box.x
  let y : Int := f.box.y
  let d : Int := f.box.d
  let j := if f.down then 1 else (-1:Int)
  ⟨outer p f.box,plane p n s 0 (-j) (-j*(if f.down then y else y+d)) 0,
    plane p n s (-j) j (j*(y-x)) 0,
    plane p n s f.u f.v (f.u*x+f.v*y-f.t*d) d,d,f.h⟩

def choose (w : Wedge) (k : Int) : Pair :=
  select (select (select w.both w.first k) w.second k) w.third k

def triCost (w : Wedge) (k : Nat) : Ends :=
  let h := choose w k
  let q := ((h.hi.offset k).add (h.lo.offset k)).map (max 0)
  if q.total > 8*w.size then constEnds (w.size*w.h) else q.map (w.h*·)

structure Ray where
  base : Quad
  f : Quad
  len : Int
  w : Int
deriving Inhabited

@[inline] def ray (p : Root) (n s x y d w : Int) : Ray :=
  let r := x+d-p.x
  let a := s*(p.y-y)*n
  let b := s*(p.y+p.d-y)*n
  ⟨⟨r,r-p.d,r,r-p.d⟩,⟨a,a,b,b⟩,d,s*w⟩

@[inline] def rayQ (e : Ray) (k : Int) (pos : Bool) : Ends :=
  let sign := if pos then 1 else (-1:Int)
  let a := up (sign*e.f.a) 1 k.toNat (k+1).toNat
  let b := up (sign*e.f.c) 1 k.toNat (k+1).toNat
  let v := e.base
  ⟨⟨sign*v.a+a.l,sign*v.b+a.l,sign*v.c+b.l,sign*v.d+b.l⟩,
   ⟨sign*v.a+a.r,sign*v.b+a.r,sign*v.c+b.r,sign*v.d+b.r⟩⟩

def edgeCost (e : Ray) (k : Nat) : Ends :=
  let j : Int := k
  let mid := e.base.total*(2*j+1) + 2*e.f.total
  if e.w > 0 then
    if mid > 4*e.len*(2*j+1) || (k == 0 && e.f.peak > 0) then constEnds (e.w*e.len)
    else (rayQ e j true).map fun v => e.w * max 0 v
  else
    if mid ≤ 0 || (k == 0 && e.f.bot < 0) then constEnds 0
    else (rayQ e j false).map fun v => (-e.w)*max (-e.len) v

end Wavefront.Prellberg.Check
