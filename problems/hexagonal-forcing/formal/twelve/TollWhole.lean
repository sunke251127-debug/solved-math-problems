import TollFloor

/-! The case without an overlap also certifies both initial sizes. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

theorem CenterTable.optimal_floor (t : T.CenterTable L R hop) (p : 1≤k)
    (c : L.toFinset.card=H k) {V' : List (Row m)}
    (b : Floor R (fullMask m) (fullMask m) k V'=true) :
    Optimal L.toFinset k := by
  have q : Discounts R (fullMask m) (fun _ => k) := fun _ => ⟨fullMask m,V',by simp,b⟩
  have w : FixedCost T.patch ∅ k :=
    t.discount (target:=fun _ => k) (by simp) (by simp) q (by intros;rfl)
  exact needed_optimum p c t.flat (T.toLayout.exact_cells t.layout)
    (T.toMesh.physical t.good.valid) w.need

end Hex.Honey.QuotientData
