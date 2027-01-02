import Patterns.AxisFlowRowDiagonal

/-!
# A variable parameter in the prefix sum test

Requiring a kernel for the entire path permits grouping
spectral factors before testing the length inequalities.
Every additional free factor increases the parameter by one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem Condition.increase (ht : Condition s F) (hf : Smooth F) (hs : s ≤ t) :
    Condition t F := by
  intro i j hij
  have hh := ht i j hij
  have hx := hf.extend unit_kernel.nn i j hij
  have hu : (s:ℝ) ≤ t := by exact_mod_cast hs
  unfold test margin wedge at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx)]

def cost (i : ℕ) := if i=0 then 0 else max 2 (2*i-1)

def Certified (p : ℕ) (z : ℝ) : Prop :=
  ∀ i, Smooth (unmarked p z i) ∧ Condition (cost i) (unmarked p z i)

theorem Certified.smooth (h : Certified p z) : Fibre.SmoothPath p z := fun i => (h i).1

theorem Certified.tiles (h : Certified p m.z) (c i : ℕ) :
    Condition (c+cost i) (Dimer.tiles (Weighted.bare m) p c i) := by
  induction c with
  | zero =>
    rw [tiled_bare,zero_add]
    exact (h i).2
  | succ c ih =>
    rw [← Dimer.extra,show c+1+cost i=1+(c+cost i) by omega]
    exact prepend unit_kernel free_condition (Fibre.bare_smooth h.smooth _ _) ih

theorem Certified.track (h : Certified p m.z) (hk : 2 ≤ k) (hi : i ≤ s)
    (hik : i ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k+1) :
    Condition (2*k) (Avoid.track (Weighted.bare m) p i (s-1)) := by
  have ht := h.tiles (s-i) i
  have hu : s-i+cost i ≤ 2*k := by unfold cost; split <;> omega
  have hv := ht.increase (Fibre.bare_smooth h.smooth _ _) hu
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track] at hv
  exact hv

/-- One parameter controls every track needed at degree `s`. -/
structure TrackBudget (m : Model Z) (p k s t : ℕ) : Prop where
  smooth : Fibre.SmoothPath p m.z
  track : ∀ {i : ℕ}, i ≤ s → i ≤ k → 1 ≤ s → s ≤ k+1 →
    Condition t (Avoid.track (Weighted.bare m) p i (s-1))

theorem Certified.budget (h : Certified p m.z) (hk : 2 ≤ k) : TrackBudget m p k s (2*k) :=
  ⟨h.smooth,fun {_} hi => h.track hk hi⟩

theorem ordered (h : Fibre.SmoothPath p m.z) (hi : i ≤ s) (hij : i ≤ j) (hj : j ≤ i+2) :
    Precedes (Avoid.track (Weighted.bare m) p i s) (Avoid.track (Weighted.bare m) p j s) := by
  rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl|rfl|rfl
  · exact fun _ _ _ => le_of_eq (mul_comm _ _)
  · exact (Fibre.bare_pair h (by omega : i ≤ s+1)).1
  exact Fibre.bare_skip h hi

theorem Certified.order (h : Certified p m.z) (hi : i ≤ s) (hij : i ≤ j) (hj : j ≤ i+2) :
    Precedes (Avoid.track (Weighted.bare m) p i s) (Avoid.track (Weighted.bare m) p j s) :=
  ordered h.smooth hi hij hj

end RowNewton

end Patterns.Weighted.AxisFlow
