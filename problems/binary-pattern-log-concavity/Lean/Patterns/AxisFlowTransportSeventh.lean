import Patterns.AxisFlowTransportCases

/-!
# A single binomial bound for the longer forward edges

At the first two missing lengths it suffices to compare a binomial
of order seven with two elementary polynomials. Both differences
have positive coefficients after shifting the length by five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def EdgeRate (p : ℕ) (A : ℝ) : Prop := 1 ≤ A ∨ 32 ≤ A*((p:ℝ)-1)^2

theorem EdgeRate.short (ha : EdgeRate p A) (hp : 5 ≤ p) (hu : p ≤ 6) : 1 ≤ A := by
  rcases ha with h|h
  · exact h
  rcases (by omega : p=5 ∨ p=6) with h'|h' <;> subst p <;> push_cast at h <;> linarith

theorem hit_seventh (n : ℕ) :
    (n.choose 7:ℝ) =
      (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)*(n-4:ℝ)*(n-5:ℝ)*(n-6:ℝ)/5040 := by
  rw [hit_choose_step n 6,hit_choose_step n 5,hit_quintic]
  push_cast
  ring

theorem seventh_bound (hd : 5 ≤ d) :
    (d:ℝ)^2*(d-1:ℝ) ≤ ((d+5).choose 7:ℝ) ∧
    ((d:ℝ)+1)^2*(d:ℝ)^2*(d-1:ℝ) ≤ 32*((d+5).choose 7:ℝ) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  rw [hit_seventh,ht]
  constructor <;> rw [← sub_nonneg] <;> push_cast <;> ring_nf <;> positivity

theorem edge_long_base (hd : 5 ≤ d) (hs : 5 ≤ s) (ha : 0 ≤ A)
    (he : EdgeRate (d+2) A) :
    (d:ℝ)^2*(d-1:ℝ) ≤ A*((s+d).choose (d-2):ℝ) := by
  have h0 : ((d+5).choose 7:ℝ) ≤ ((s+d).choose (d-2):ℝ) := by
    rw [Nat.choose_symm_of_eq_add (by omega : d+5=7+(d-2))]
    exact_mod_cast Nat.choose_le_choose (d-2) (by omega : d+5 ≤ s+d)
  apply le_trans _ (mul_le_mul_of_nonneg_left h0 ha)
  obtain ⟨hl,hr⟩ := seventh_bound hd
  rcases he with h|h
  · exact hl.trans (le_mul_of_one_le_left (by positivity) h)
  have hh : 32 ≤ A*((d:ℝ)+1)^2 := by
    push_cast at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ (show 0 < ((d:ℝ)+1)^2 by positivity)
  linarith only [hr,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) ((d+5).choose 7))]

end Patterns.Weighted.AxisFlow
