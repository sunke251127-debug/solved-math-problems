import NinthDesk
import NinthTen

/-! Exact support for marked ten-terminal leaves using a short list of
obstructing rows. The realizable set is allowed to be empty. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
variable {k m : ℕ} {R : Matrix m} {S : Stock} {L : List Tag}
  {A : List Pt} {P : List (Fin m × Bool)} {B : List Seat} {f : V → Fin m}

def Grow.AtTen (S : Stock) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃k : ℕ⦄ ⦃i : D.Area⦄ ⦃t : D.Gate⦄,
    3≤k → Optimal D.A k → D.target i=5 → t ∈ D.joint i →
    Congruent A.toFinset (D.clip i) → D.BranchList i t S

theorem Grow.ten_marked (code : Identified A R f) (v : Pruned R 5 L P)
    (b : SeatsAt A f P B) (q : ∀ s ∈ B, Posed S A.toFinset s.1 (Seat.cap s).toFinset) :
    AtTen S A := by
  intro D k i t hk a y p g
  obtain ⟨c,F,e⟩ := g
  obtain ⟨C,rfl⟩ := code
  have o := D.optimal_compact hk a i
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  have m := v.keep (K.eligible hk a p (by omega))
  exact D.marked_branch o e.symm q (D.display_from_blocks o e.symm b l m p)

theorem World.ten_leaf (D : World) {i : D.Area} {t : D.Gate}
    (hk : 3≤k) (a : Optimal D.A k) (p : t ∈ D.joint i)
    (q : (D.figures i).q=10) (d : (D.figures i).D=0) (w : D.gap i=2)
    (r : OnStock (AtTen S) tenList) : D.BranchList i t S := by
  obtain ⟨z,A,b,e⟩ := D.ten_clip hk a q d w
  exact r A b D hk a z p e

end Hex.Honey
