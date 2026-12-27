import Patterns.AxisFlowGeoEval

/-!
# A comparison with the geometric mean on the ordinary steps

Symmetrize the two finite sums. Comparing the weights
at consecutive steps is enough to determine the sign
of every term, including when the first mass is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Density

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem geo_first (hp : 0 < p) (hq : 0 < q) (hu : q < 1) :
    (∑ j ∈ range p, ((j:ℝ)+1)*q^(j+1)) =
      (1+mean p q)*(∑ j ∈ range p, q^(j+1)) := by
  have hl (i : ℕ) : (∑ j ∈ range i, ((j:ℝ)+1)*q^(j+1))*(1-q) =
      (∑ j ∈ range i, q^(j+1)) - i*q^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,add_mul,ih,sum_range_succ,Nat.cast_succ,pow_succ q (i+1)]
      ring
  have hh : (∑ j ∈ range p, q^(j+1)) = words p q := by
    simpa only [zero_add,pow_zero,one_mul] using words_sum hq hu p 0
  apply mul_right_cancel₀ (sub_pos.mpr hu).ne'
  rw [hl,hh,words,mean,geom,geom,pow_succ]
  have ht := sub_pos.mpr (pow_lt_one₀ hq.le hu hp.ne')
  have he := sub_pos.mpr hu
  field_simp
  ring

theorem geo_order (hq : 0 < q)
    (hr : ∀ j, j+1 < p → q*f j ≤ f (j+1))
    (hab : a ≤ b) (hb : b < p) : q^(b+1)*f a ≤ q^(a+1)*f b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [pow_succ' q (b+1),mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) hq.le)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr b hb) (by positivity)

theorem geo_compare (hp : 0 < p) (hq : 0 < q) (hu : q < 1)
    (hr : ∀ j, j+1 < p → q*f j ≤ f (j+1)) :
    (1+mean p q)*(∑ j ∈ range p, f j) ≤ ∑ j ∈ range p, ((j:ℝ)+1)*f j := by
  let g (j : ℕ) := q^(j+1)
  have h (a b : ℕ) (ha : a < p) (hb : b < p) :
      (((a:ℝ)+1)*g a)*f b+f a*(((b:ℝ)+1)*g b) ≤
      g a*(((b:ℝ)+1)*f b)+(((a:ℝ)+1)*f a)*g b := by
    rcases le_total a b with hl|hl
    · have ht := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl : (a:ℝ) ≤ b))
        (sub_nonneg.mpr (geo_order hq hr hl hb))
      unfold g
      linarith only [ht]
    have ht := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl : (b:ℝ) ≤ a))
      (sub_nonneg.mpr (geo_order hq hr hl ha))
    unfold g
    linarith only [ht]
  have hh :
      (∑ a ∈ range p, ((a:ℝ)+1)*g a)*(∑ b ∈ range p, f b)+
      (∑ a ∈ range p, f a)*(∑ b ∈ range p, ((b:ℝ)+1)*g b) ≤
      (∑ a ∈ range p, g a)*(∑ b ∈ range p, ((b:ℝ)+1)*f b)+
      (∑ a ∈ range p, ((a:ℝ)+1)*f a)*(∑ b ∈ range p, g b) := by
    simp only [sum_mul]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    exact sum_le_sum fun b hb => h a b (mem_range.mp ha) (mem_range.mp hb)
  have ht : 0 < ∑ j ∈ range p, g j := by
    exact sum_pos (fun _ _ => pow_pos hq _) ⟨0,mem_range.mpr hp⟩
  apply le_of_mul_le_mul_left _ ht
  unfold g at hh ⊢
  rw [geo_first hp hq hu] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
