import Patterns.AxisFlowPivotShortGate

/-!
# Two polynomials for the first two residual lengths

Using the full rate at residual one keeps the two free-slot factors
in the upper row. Three squares suffice in the second case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem short_five_count (hs : 4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(9*((s:ℝ)+1)*(s+2))*((s+q-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(s+q+2)*(s+q+3)*(1/3)*((s+q+3+t).choose (1+t):ℝ) := by
  have hm : 2 ≤ s+q := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t
  · simp only [Nat.add_zero,Nat.choose_zero_right,Nat.choose_one_right]
    rw [ha,hb,← sub_nonneg]
    push_cast
    ring_nf
    positivity
  rw [Nat.choose_one_right,show (1:ℕ)+1=2 by decide,hit_quadratic]
  simp only [Nat.cast_add,Nat.cast_sub hm]
  rw [ha,hb,← sub_nonneg]
  push_cast
  let E : ℝ := (a:ℝ)^3*(2*b-3)^2+50*a^2*((b:ℝ)-2)^2+130*a*((b:ℝ)-1)^2
  have he : 0 ≤ E := by unfold E; positivity
  apply le_trans (div_nonneg he (by norm_num : (0:ℝ) ≤ 6))
  rw [← sub_nonneg]
  unfold E
  ring_nf
  positivity

theorem short_five_boxes (hs : 4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(9*((s:ℝ)+1)*(s+2))*boxes 5 (s-1) (q-1) t ≤
      ((q:ℝ)+2)*(s+q+2)*(s+q+3)*(1/3)*boxes 5 s (q+2) (1+t) := by
  rw [boxes_near (by omega : t < 5),boxes_near (by omega : 1+t < 5),
    Nat.choose_symm_add (a:=s-1+(q-1)),Nat.choose_symm_add (a:=s+(q+2)),
    show s-1+(q-1)=s+q-2 by omega,show s+(q+2)+(1+t)=s+q+3+t by omega]
  exact short_five_count hs hq ht

end Patterns.Weighted.AxisFlow
