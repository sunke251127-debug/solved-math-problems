import ZeroFrame

/-! Combine arbitrary invariant subcounts over all zero-defect trees. Incompatibility of different weighted trees is a theorem about actual drawings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup Shores


variable {P : Finset Pt → Prop}

theorem first_six_count {a b c d e f : ℕ}
    (p : CountsClasses (fun A => OfTree 1 A ∧ P A) a)
    (q : CountsClasses (fun A => OfTree 2 A ∧ P A) b)
    (r : CountsClasses (fun A => OfTree 3 A ∧ P A) c)
    (s : CountsClasses (fun A => OfTree 4 A ∧ P A) d)
    (t : CountsClasses (fun A => OfTree 5 A ∧ P A) e)
    (u : CountsClasses (fun A => OfTree 6 A ∧ P A) f) :
    CountsClasses (fun A => MinimalTen A ∧ P A) ((a+(b+c))+(d+(e+f))) := by
  have l := unite q r (fun _ i j => disjoint_trees (by decide +kernel) i.1 j.1)
  have m := unite t u (fun _ i j => disjoint_trees (by decide +kernel) i.1 j.1)
  have x := unite p l (by rintro _ i (j|j) <;> exact disjoint_trees (by decide +kernel) i.1 j.1)
  have y := unite s m (by rintro _ i (j|j) <;> exact disjoint_trees (by decide +kernel) i.1 j.1)
  have z := unite x y (by
    rintro _ (i|i|i) (j|j|j) <;> exact disjoint_trees (by decide +kernel) i.1 j.1)
  apply z.rewrite
  intro A
  rw [MinimalTen.iff]
  unfold FirstSix
  simp only [or_and_right]

structure SixBooks (U₁ U₂ U₃ U₄ U₅ U₆ : Stock) : Prop where
  one : Result (OfTree 1) U₁ ⟨33531,0,0,0⟩
  two : Result (OfTree 2) U₂ ⟨22464,0,0,0⟩
  three : Result (OfTree 3) U₃ ⟨33872,0,0,0⟩
  four : Result (OfTree 4) U₄ ⟨35430,403,0,120⟩
  five : Result (OfTree 5) U₅ ⟨38943,0,0,0⟩
  six : Result (OfTree 6) U₆ ⟨13398,261,0,85⟩

namespace SixBooks
variable {U₁ U₂ U₃ U₄ U₅ U₆ : Stock} (bk : SixBooks U₁ U₂ U₃ U₄ U₅ U₆)
include bk

def combineCount (f : Tally → ℕ) :=
  (f ⟨33531,0,0,0⟩+(f ⟨22464,0,0,0⟩+f ⟨33872,0,0,0⟩))+
    (f ⟨35430,403,0,120⟩+(f ⟨38943,0,0,0⟩+f ⟨13398,261,0,85⟩))

theorem test (f : Test) : CountsClasses (fun A => MinimalTen A ∧ f.holds A)
    (combineCount f.amount) :=
  first_six_count (bk.one.test f) (bk.two.test f) (bk.three.test f)
    (bk.four.test f) (bk.five.test f) (bk.six.test f)

theorem complement (f : Test) : CountsClasses (fun A => MinimalTen A ∧ ¬f.holds A)
    (combineCount (fun c => c.n-f.amount c)) :=
  first_six_count (bk.one.withoutTest f) (bk.two.withoutTest f) (bk.three.withoutTest f)
    (bk.four.withoutTest f) (bk.five.withoutTest f) (bk.six.withoutTest f)

theorem all : CountsClasses MinimalTen 177638 := by
  have f {n i : ℕ} (a : CountsClasses (OfTree n) i) :
      CountsClasses (fun A => OfTree n A ∧ True) i := a.rewrite (by simp)
  apply (first_six_count (f bk.one.number) (f bk.two.number) (f bk.three.number)
    (f bk.four.number) (f bk.five.number) (f bk.six.number)).rewrite
  simp

theorem hands : DirectCount MinimalTen 355071 :=
  count_hands (k:=205) (n:=177433) (bk.test .mirror) (bk.complement .mirror) minimal_stable

end SixBooks

end Grow.Saddle.Gauge

end Hex.Honey
