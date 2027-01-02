import SplitBranches

/-! The arithmetic checked on each region. The scale is 24 times t*q*h*r*s. -/
namespace Screening.Split.Packet

inductive Band | one | two | three | four | odd | even
inductive Row | flat | first | full | third | fourth | large | wide

structure Data (α : Type) where
  x : α
  y : α
  u : α
  v : α
  h : α
  n : α
  l : α
  d : α

variable {α : Type} [Add α] [Sub α] [Mul α]

def bandL (c : ℕ → α) (b : Band) (j : α) : α :=
  match b with
  | .one => c 2
  | .two | .three => c 3
  | .four => c 4
  | .odd | .even => c 4+j

def bandD (c : ℕ → α) (b : Band) (l : α) : α :=
  match b with
  | .one => c 1
  | .two => c 2
  | .three => c 3
  | .four => c 4
  | .odd => c 2*l-c 3
  | .even => c 2*l-c 2

def data (c : ℕ → α) (b : Band) (overlap : Bool) (p : Env α) : Data α :=
  let l := bandL c b (if overlap then p .f else p .e)
  let d := bandD c b l
  let x := p .c
  let y := p .d
  if overlap then
    ⟨x+p .e,y+p .e,x,y,p .a+c 1,p .b,l,d⟩
  else
    ⟨x,y,x+c 1,y+c 1,p .a+c 1,p .b,l,d⟩

def bandLo (c : ℕ → α) (b : Band) (l : α) :=
  match b with
  | .one => c 0
  | .two | .three | .four => c 1
  | .odd | .even => l

def bandMid (c : ℕ → α) (b : Band) (l : α) :=
  match b with
  | .one | .two => c 1
  | .three | .four => c 2
  | .odd | .even => l

def middle (b : Band) : Row :=
  match b with
  | .one => .first
  | .three => .third
  | .four => .fourth
  | _ => .flat

def eta (c : ℕ → α) (b : Band) (d t : α) :=
  match b with
  | .one => c 0
  | .two | .three | .four => c 24*((d-c 2)*t+c 2)
  | .odd | .even => c 3*(d*d-c 4)*t+c 12*(d+c 2)

def tax (c : ℕ → α) (k : Row) (x q d t : α) :=
  match k with
  | .flat => c 0
  | .first => c 12*t-c 24
  | .full => c 24*t
  | .third => c 24*t-c 16
  | .fourth => c 16*q
  | .large => c 24*t*x-c 12*(d+c 2)*t-c 24
  | .wide => c 24*q

def den (c : ℕ → α) (k : Row) (x : α) :=
  match k with
  | .flat => c 1
  | _ => x

def fee (c : ℕ → α) (k : Row) (z q : α) :=
  match k with
  | .flat | .first | .fourth => c 48*q-z
  | _ => c 24*q

def loss (c : ℕ → α) (x d t e z : α) :=
  c 48*t*x*x-c 24*(d*t+c 2)*x+e-z*(x+c 1)

def gap (c : ℕ → α) (b : Band) (k j : Row) (m n : Bool) (w : Data α) :=
  let q := w.h+w.n
  let t := q+c 1
  let x := w.x
  let y := w.y
  let d := w.d
  let e := eta c b d t
  let zx := tax c k x q d t
  let zy := tax c j y q d t
  let r := den c k x
  let s := den c j y
  let a := c 48*t*r-zx
  let f := c 48*t*s-zy
  let g := loss c x d t e zx
  let l := loss c y d t e zy
  let a₀ := w.h*(c 24*t*q*(w.h+d+c 2-x-y)-fee c k zx q*w.u-fee c j zy q*w.v)
  let a₁ := (a₀+g*q+l*w.h+c 24*q*q*w.n*w.v)*r*s
  let a₂ := if m then a*w.u*q*s*(w.h-w.v) else c 0
  let a₃ := if n then f*w.v*q*r*(w.h-w.u) else c 0
  a₁-a₂-a₃

def Poly.lt (x y : Poly) : Bool := (y-x-1).ok
def Poly.le (x y : Poly) : Bool := (y-x).ok
def Poly.isN (x : Poly) (n : ℕ) : Bool :=
  x.le (number n) && (number n).le x

def pick (b : Band) (x q l : Poly) (wide : Bool) : Option Row :=
  if l.lt x then
    some (if wide && q.le x then .wide else .large)
  else if x.le l then
    let lo := bandLo number b l
    let mid := bandMid number b l
    if x.le lo then some .flat
    else if lo.lt x then
      if x.le mid then some (middle b)
      else if mid.lt x then some .full else none
    else none
  else none

def choosePart (d : Poly) (c : Bool → Bool) : Bool :=
  if d.ok then c true else if (0-d).ok then c false else c true && c false

def testGap (b : Band) (w : Data Poly) (wide : Bool) : Bool :=
  let q := w.h+w.n
  match pick b w.x q w.l wide, pick b w.y q w.l wide with
  | some k, some j =>
    choosePart (w.h-w.v) fun m => choosePart (w.h-w.u) fun n =>
      ((gap number b k j m n w)-1).ok
  | _,_ => false

def leaf (b : Band) (w : Data Poly) : Mode → Bool
  | .small => (w.h+w.n).lt 3
  | .ordinary => testGap b w false
  | .wide => testGap b w true
  | .exact =>
    w.x.isN 1 && w.y.isN 1 && w.u.isN 2 && w.v.isN 2 &&
    w.h.isN 3 && w.n.isN 0 && w.d.isN 1

def test (b : Band) (o : Bool) : Test :=
  fun p => leaf b (data number b o p)

def rat (n : ℕ) : ℚ := n

end Screening.Split.Packet
