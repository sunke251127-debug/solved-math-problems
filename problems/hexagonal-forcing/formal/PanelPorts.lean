import Ribbon

/-! The alternating two-cell interfaces and separating inequalities
in axial coordinates. Consecutive panels share one of these interfaces. -/
namespace Hex.Honey
open Finset Frontier
namespace WheelLine

def start : Tab := ⟨(-5,-1),(-5,-2)⟩
def east : Tab := ⟨(1,0),(1,-1)⟩
def west : Tab := ⟨(6,-3),(7,-4)⟩
def nextEast : Tab := ⟨(11,-2),(11,-3)⟩

def initial (p : Pt) : Prop :=
  p.1 ≤ -5 ∧ (p.1 = -5 → p.2 ≤ -1) ∧ (-7 ≤ p.1 → p.2 ≤ 2)
def low (p : Pt) : Prop :=
  p.1 ≤ 0 ∨ p.1=1 ∧ -1 ≤ p.2 ∨ p.1 ≤ 2 ∧ p.2 ≤ -8
def high (p : Pt) : Prop :=
  p.1 ≤ 2 ∨ p.1 ≤ 4 ∧ p.2 ≤ 0 ∨ p.1 ≤ 6 ∧ p.2 ≤ -3 ∨
  p.1=7 ∧ p.2 ≤ -4 ∨ p.1 ≤ 10 ∧ p.2 ≤ -7 ∨ p.1 ≤ 12 ∧ p.2 ≤ -10
def back (p : Pt) := low (p+(-10,2))

instance : DecidablePred initial := fun _ => by unfold initial;infer_instance
instance : DecidablePred low := fun _ => by unfold low;infer_instance
instance : DecidablePred high := fun _ => by unfold high;infer_instance
instance : DecidablePred back := fun _ => by unfold back;infer_instance

theorem first (p) (m : initial p) : low p := Or.inl (by unfold initial at m;omega)
theorem second (p) (m : low p) : high p := Or.inl (by unfold low at m;omega)
theorem third (p) (m : high p) : back p := by
  simp only [high,back,low,Prod.fst_add,Prod.snd_add] at m ⊢
  omega

end WheelLine
namespace QuotientData
variable {n m d h k : ℕ} (T : QuotientData h n m d)
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {U V' : List (Row m)} {a t : Tab}
  {c b : Bool} {E : Pt → Prop}

structure Fit : Prop where
  positive : 0 < h
  shell : T.Correct
  good : T.Good

theorem accommodate (y : T.Fit) (law : R.legal) (arcs : T.links.accounts R hop)
    (edge : a.correct) (i : T.checkPort a) (o : T.checkPort t)
    (lock : T.closedPort a) (z : T.contacts E a.cells)
    (src : simple R (T.block a.node) c) (dst : simple R (T.block t.node) b)
    (sep : T.block t.node=T.block a.node → c=b)
    (fst : Floor R (fullMask m) (absent (T.block a.node)) k U=true)
    (snd : Floor R (absent (T.block t.node)) (neither (T.block a.node) (T.block t.node)) k V'=true) :
    Adapter T.patch h k a t c b E := by
  have p := T.port a y.good i
  have q := T.port t y.good o
  exact ⟨(T.toLayout.shell y.positive y.shell).flat,T.toMesh.physical y.good.valid,p,q,
    T.match_closed a lock,edge,fun w => T.toLayout.joined z w rfl,
    _,T.bending y.good law arcs p.here q.here src dst sep fst snd⟩

def includes (p : Pt) : Prop :=
  (∃ i, T.cell i=p) ∧ ∀ d : I, ∃ i, T.cell i=p+dir d
def pairedAt (p : Pt) : Prop := ∃ i, T.pt i true=p ∧ T.pt i false=p

end QuotientData
end Hex.Honey
