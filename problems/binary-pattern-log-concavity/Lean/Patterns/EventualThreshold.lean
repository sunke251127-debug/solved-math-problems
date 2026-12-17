import Patterns.EventualParameter

/-! The contact criterion is an ordinary comparison of the minimum length
parameter P with a real threshold that depends only on the odd score. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Switch Low Family

def tilt (j : ℕ) (t : ℝ) :=
  ((j:ℝ)+1)*theta t / multi (j+1) (theta t)

def threshold (j : ℕ) (t : ℝ) :=
  (j:ℝ)/(j+2)*(tilt j t - theta t^2) - theta t^2 - 1

namespace Critical
variable {t u : ℝ} {j k : ℕ} (h : Critical j t)
include h

theorem weight_lt (g : Critical k u) (hlt : j < k) : t < u := by
  have hj := h.odd
  have hk := g.odd
  have ht := h.pos
  let v := shortest 1 le_rfl t ht.le
  have hb := v.envelope_le_column 1 le_rfl t ht.le le_rfl le_rfl (j+1) k (by omega) hlt
  rw [envelope_normalized 1 le_rfl t ht.le (j+1) (j+2) (by omega) (by omega)
    (by omega) (by omega),shortest_odd_limit 1 le_rfl t ht.le k hk] at hb
  simp only [Nat.cast_one,one_pow,div_one] at hb
  have hp := h.eq.symm.trans_lt (odd_next ht.le hj)
  have h' : 0 < oddGap k t := lt_of_lt_of_le (lt_min (by unfold scale; positivity) hp) hb
  by_contra! he
  rcases he.eq_or_lt with rfl|he
  · exact h'.ne' g.eq
  exact (oddGap_strict (by omega : 1 ≤ k) g.pos.le he).not_ge (g.eq.trans_le h'.le)

theorem theta_lt (g : Critical k u) (hlt : j < k) : theta u < theta t := by
  have ht := h.pos
  have hu := g.pos
  have he := h.weight_lt g hlt
  unfold theta
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

theorem multi_lt (g : Critical k u) (hlt : j < k) :
    multi (j+1) (theta t) < multi (k+1) (theta u) := by
  obtain ⟨a,b⟩ := theta_mem h.pos
  obtain ⟨c,d⟩ := theta_mem g.pos
  obtain ⟨a',b'⟩ := multi_mem (Nat.succ_pos j) a b
  obtain ⟨c',d'⟩ := multi_mem (Nat.succ_pos k) c d
  have hj := h.odd
  have hk := g.odd
  have h₀ : (j:ℝ)+3 ≤ (k:ℝ)+1 := by exact_mod_cast (show j+3 ≤ k+1 by omega)
  have h₁ : (j:ℝ)+1 < (k+1:ℝ)*(1-theta t^2) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right h₀ (by nlinarith))
    linarith [h.bound_theta,show theta t^2 < 1 by nlinarith]
  have h₂ : ((j:ℝ)+1)*(1-theta u^2) < (k+1:ℝ)*(1-theta t^2) :=
    lt_of_le_of_lt (by nlinarith [show 0 ≤ ((j:ℝ)+1)*theta u^2 by positivity]) h₁
  have hv {i : ℕ} {s : ℝ} (e : Critical i s) :
      multi (i+1) (theta s)^2 = (i+1:ℝ)/(i+2-theta s^2) := by
    obtain ⟨x,y⟩ := theta_mem e.pos
    rw [eq_div_iff (by nlinarith : (i:ℝ)+2-theta s^2 ≠ 0)]
    linarith only [e.fraction_eq]
  have e : multi (j+1) (theta t)^2 < multi (k+1) (theta u)^2 := by
    rw [hv h,hv g,div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    linarith only [h₂]
  nlinarith only [a',c',e]

theorem tilt_sq : (tilt j t)^2 = ((j:ℝ)+1)*theta t^2*((j:ℝ)+2-theta t^2) := by
  obtain ⟨a,b⟩ := theta_mem h.pos
  have hv := (multi_mem (Nat.succ_pos j) a b).1
  unfold tilt
  field_simp
  linear_combination h.fraction_eq

theorem tilt_lower : theta t^2 < tilt j t := by
  obtain ⟨a,b⟩ := theta_mem h.pos
  obtain ⟨c,d⟩ := multi_mem (Nat.succ_pos j) a b
  rw [tilt,lt_div_iff₀ c]
  nlinarith only [mul_lt_mul_of_pos_left d (sq_pos_of_pos a),
    mul_lt_mul_of_pos_left b a,show 0 ≤ (j:ℝ)*theta t by positivity]

theorem criterion_iff (P : ℕ) : 0 < criterion P j t ↔ threshold j t < P := by
  have ht := h.pos
  have hv := h.tilt_lower
  have he : criterion P j t =
      (((P:ℝ)+1)*(j+2)+2*(j+1)*theta t^2)^2 - (j*tilt j t)^2 := by
    rw [mul_pow (j:ℝ),h.tilt_sq,criterion,check,theta,Real.sq_sqrt (by positivity)]
    ring
  have ha : 0 < ((P:ℝ)+1)*(j+2)+2*(j+1)*theta t^2 + j*tilt j t := by
    have hx : 0 < tilt j t := lt_of_le_of_lt (sq_nonneg _) hv
    positivity
  rw [he,sq_sub_sq,mul_pos_iff_of_pos_left ha,threshold]
  field_simp
  constructor <;> intro e <;> linarith only [e]

end Critical
end Patterns.Weighted.Eventual
