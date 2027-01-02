import Patterns.AxisFlowTipWords

/-!
# Removing the extra unit in a boundary row

At a nonzero boundary the number of free factors is k.
The Newton parameter can therefore be decreased by one in
the only even case that can have a negative error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer RowNewton WideRow

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z} {bnd : Bool}

namespace Third

def costAt (p k : ℕ) (bnd : Bool) := 2*k+(p-4)-bnd.toNat

theorem budget_four (h : Certified 4 m.z) (hk : 4 ≤ k)
    (hs : bnd=true → s ≤ k) : TrackBudget m 4 k s (costAt 4 k bnd) := by
  cases bnd
  · exact h.budget (by omega)
  have ha := hs rfl
  refine ⟨h.smooth,?_⟩
  intro i hi hik hpos hsk
  have ht := h.tiles (s-i) i
  have hu : s-i+RowNewton.cost i ≤ costAt 4 k true := by
    simp only [costAt,Bool.toNat_true]
    unfold RowNewton.cost
    split <;> omega
  have hv := ht.increase (Fibre.bare_smooth h.smooth _ _) hu
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track] at hv
  exact hv

theorem budget_five (h : AtRate 2 5 m.z)
    (hs : bnd=true → s ≤ k) : TrackBudget m 5 k s (costAt 5 k bnd) := by
  cases bnd
  · exact h.budget (by decide)
  have ha := hs rfl
  refine ⟨h.smooth,?_⟩
  intro i hi hik hpos hsk
  have ht := h.tiles (s-i) i
  have hu : s-i+2*i ≤ costAt 5 k true := by
    simp only [costAt,Bool.toNat_true]
    omega
  have hv := ht.increase (Fibre.bare_smooth h.smooth _ _) hu
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track] at hv
  exact hv

end Third

end Patterns.Weighted.AxisFlow
