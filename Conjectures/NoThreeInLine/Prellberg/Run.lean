import Conjectures.NoThreeInLine.Prellberg.Compute

/-! Range updates and final angular arithmetic for the split-triangle checker. -/
namespace Wavefront.Prellberg.Check

structure Linear where
  a : Int
  b : Int
deriving Inhabited

@[inline] def Linear.val (f : Linear) (k : Nat) := f.a+f.b*k

structure Band where
  first : Linear
  second : Linear
  whole : Int
deriving Inhabited

@[inline] def slope (neg : Bool) : Int := if neg then -1 else 1

/-- Only bins in which both linear functions can be nonpositive require
an individual evaluation. The other bins use a constant contribution. -/
@[inline] def band (p : Root) (neg : Bool) (n : Nat) (x y u v : Int) (w : Int) : Band :=
  let s := slope neg
  ⟨⟨(p.lo neg-s*y)*n,x-p.x-p.d⟩,⟨(s*v-p.hi neg)*n,p.x-u⟩,w⟩

def triBand (p : Root) (neg : Bool) (n : Nat) (f : Cut) : Band :=
  let x : Int := f.box.x
  let y : Int := f.box.y
  let d : Int := f.box.d
  if neg then band p neg n x y (x+d) (y+d) 0
  else if f.down then band p neg n (x+d) (y+d) (x+d) y 0
  else band p neg n x (y+d) x y 0

def edgeBand (p : Root) (neg : Bool) (n x y d : Nat) (w : Int) : Band :=
  band p neg n x y ((x:Int)+d) y (slope neg*w*d)

@[inline] def Linear.start (f : Linear) (n : Nat) : Nat :=
  if f.b < 0 then (ceilQ f.a (-f.b)).toNat
  else if f.b == 0 && f.a > 0 then n+1 else 0

@[inline] def Linear.stop (f : Linear) (n : Nat) : Nat :=
  if f.b > 0 then ((-f.a)/f.b + 1).toNat
  else if f.b == 0 && f.a > 0 then 0 else n

@[inline] def Band.left (f : Band) (n : Nat) :=
  min n ((max (f.first.start n) (f.second.start n)) - 1)

@[inline] def Band.right (f : Band) (n : Nat) :=
  min n (min (f.first.stop n) (f.second.stop n))

@[inline] def Linear.above (f : Linear) (l r : Nat) : Bool :=
  f.val l > 0 && f.val r > 0

structure Entry where
  vals : Ends
  delta : Int
deriving Inhabited

abbrev Buf := Array Entry

def init (n : Nat) : Buf := Array.replicate n ⟨constEnds 0,0⟩

@[inline] def mark (a : Buf) (i : Nat) (u : Int) : Buf :=
  a.modify i (fun v => ⟨v.vals,v.delta+u⟩)

@[inline] def bump (a : Buf) (i : Nat) (z : Ends) : Buf :=
  a.modify i (fun v => ⟨v.vals.add z,v.delta⟩)

@[specialize] def scatter (f : Nat → Ends) (l : Nat) : Nat → Buf → Buf
  | 0,a => a
  | j+1,a => scatter f l j (bump a (l+j) (f (l+j)))

@[inline] def segment (b : Band) (f : Nat → Ends) (l r : Nat) (a : Buf) : Buf :=
  if l ≥ r then a
  else if b.first.above l r then
    if b.whole == 0 then a else mark (mark a l b.whole) r (-b.whole)
  else if b.second.above l r then a
  else scatter f l (r-l) a

@[inline] def paintBins (b : Band) (f : Nat → Ends) (n : Nat) (a : Buf) : Buf :=
  let l := b.left n
  let r := max l (b.right n)
  let a := segment b f 0 l a
  let a := scatter f l (r-l) a
  segment b f r n a

def paintAtom (p : Root) (neg : Bool) (n : Nat) (a : Buf) : Atom → Buf
  | .edge x y d w =>
    let e := ray p n (slope neg) x y d w
    paintBins (edgeBand p neg n x y d w) (edgeCost e) n a
  | .tri f =>
    let w := wedge p n (slope neg) f
    paintBins (triBand p neg n f) (triCost w) n a

def accumulate (p : Root) (neg : Bool) (n : Nat) (s : List Atom) : Buf :=
  s.foldl (paintAtom p neg n) (init n)

@[inline] def sq (u : Int) : Nat :=
  let z := (u.natAbs+127)/128
  z*z

structure Tot where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  shift : Int
deriving Inhabited

@[inline] def update (a : Tot) (v : Entry) : Tot :=
  let s := a.shift+v.delta
  let f := fun l r => sq (l+s) + sq (r+s)
  let l := v.vals.l
  let r := v.vals.r
  ⟨a.a + f l.a r.a,a.b + f l.b r.b,a.c + f l.c r.c,a.d + f l.d r.d,s⟩

def scan (a : Buf) : Tot := a.foldl update ⟨0,0,0,0,0⟩

def Tot.value (t : Tot) : Quad := ⟨t.a,t.b,t.c,t.d⟩

def chart (p : Root) (neg : Bool) (n : Nat) (s : List Atom) :=
  (scan (accumulate p neg n s)).value

def axis (p : Root) (n : Nat) (s : List Atom) :=
  (chart p false n s).add (chart p true n s)

def score (p : Root) (n : Nat) (s : List Atom) :=
  (axis p n s).add (axis p.swap n s).swap

def checkScore (c : Cell) (b : Box) (n dep ext : Nat) : Quad :=
  let q := deadlines c b
  score (root b q) n (scene q dep ext)

def leaf (c : Cell) (b : Box) (n dep ext : Nat) : Bool :=
  n > 0 && dep+ext ≤ 13 &&
    (checkScore c b n dep ext).peak * 100000 ≤ 328986 * 2 * (n:Int) * D * D

end Wavefront.Prellberg.Check
