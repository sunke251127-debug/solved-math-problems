import Patterns.AxisFlowStemEven

/-!
# The four orientation and parity cases at width one

The presence of a boundary determines which degree may
have an extra slot. A positive next entry supplies precisely
the unused length in the two endpoint comparisons.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem fixed_gain (hz : 1 ≤ m.z) (hw : m.z ≤ 9/2)
    (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k) (hr : k ≤ r) (hu : r ≤ k+1)
    (hs : k ≤ s) (hv : s ≤ k+1) (h₀ : e=false → r=k) (h₁ : e=true → s=k)
    (hi : 0 < fixed m n r s) (hj : 0 < fixed m n (r+1) (s+1)) :
    Third.target m.z < ((k:ℝ)+1)*(1-
      fixed m n (r-1) (s-1)*fixed m n (r+1) (s+1)/fixed m n r s^2) := by
  obtain ⟨hn,hroom⟩ := room he (by omega) hj
  let t := n-r+(r+e.toNat)/2-s
  have ht : 1 ≤ t := by unfold t; omega
  have hh : n-r+(r+e.toNat)/2=s+t := by unfold t; omega
  have hd := rectangle he (by omega) (by omega) hn hh (by omega) ht hi
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    rw [Nat.add_sub_cancel] at hd ⊢
    cases e
    · have hr' := h₀ rfl
      subst k
      simp only [Bool.toNat_false] at hh
      exact odd (by simpa using he) (by omega) (by omega) (by omega) ht hz hw hi hd
    have hs' := h₁ rfl
    subst s
    exact marked (by simpa using he) hz ht hr (by omega) hi hd
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
  rw [show 2*i+2-1=2*i+1 by omega] at hd ⊢
  cases e
  · exact free_gain hz hk hv hi
      (drop_room ht (mul_nonneg (fixed_nn _ _ _ _) (fixed_nn _ _ _ _)) hd)
      (free_loss (by simpa using he) (by omega) n)
  have hs' := h₁ rfl
  subst s
  simp only [Bool.toNat_true] at hh
  exact even (by simpa using he) (by omega) (by omega) (by omega) ht hz hi hd

end Stem

end Patterns.Weighted.AxisFlow
