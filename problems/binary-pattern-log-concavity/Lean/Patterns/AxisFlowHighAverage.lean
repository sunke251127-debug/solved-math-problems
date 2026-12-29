import Patterns.AxisFlowHighSum

/-!
# A parity-uniform lower bound around the midpoint

Average the cubic over the delay and discard a
nonnegative third-order term at even width. The
odd case pays a half-step in the reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highMiddle (p N s : ℕ) :=
  highChoose N s-(↑(p%2:ℕ):ℝ)/2*highChoose (N-1) (s-1)

theorem high_average (hp : 18 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D) (A B : ℝ) :
    (p:ℝ)*(A-(↑(p%2:ℕ):ℝ)/2*B-B/2+((p:ℝ)^2-4)/24*C) ≤
      ∑ i ∈ range p, highCubic A B C D ((i:ℝ)+1-((↑(p/2:ℕ)):ℝ)) := by
  rcases Nat.mod_two_eq_zero_or_one p with he|he
  · have hh : (↑(p/2:ℕ):ℝ)=(p:ℝ)/2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show p/2*2=p by omega)
    rw [hh,he,Nat.cast_zero,high_sum_even]
    have hv : (18:ℝ) ≤ p := by exact_mod_cast hp
    have hw : 0 ≤ (p:ℝ)^2-4 := by
      linarith only [pow_le_pow_left₀ (by norm_num) hv 2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    linarith only [mul_nonneg hw hD]
  have hh : (↑(p/2:ℕ):ℝ)=((p:ℝ)-1)/2 := by
    rw [eq_div_iff (by norm_num),eq_sub_iff_add_eq]
    exact_mod_cast (show p/2*2+1=p by omega)
  rw [hh,he,Nat.cast_one,high_sum_odd]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  linarith only [hC]

theorem high_choose_pos (N s : ℕ) : 0 ≤ highChoose N s := Nat.cast_nonneg _

theorem high_difference (hs : 1 ≤ s) (hn : 1 ≤ N) :
    (N:ℝ)*highChoose (N-1) (s-1) = (s:ℝ)*highChoose N s := by
  have hh := Nat.add_one_mul_choose_eq (N-1) (s-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hs,mul_comm _ s] at hh
  unfold highChoose
  exact_mod_cast hh

end Patterns.Weighted.AxisFlow
