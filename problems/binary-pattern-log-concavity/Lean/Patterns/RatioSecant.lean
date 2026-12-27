import Patterns.RatioProduct

/-!
# Monotonicity with respect to the column index

Both a product and its reciprocal have ordered secants at zero.
Their increments are the previous product divided by y+p and
the negative reciprocal divided by y+p+t, respectively.
-/

noncomputable section
namespace Patterns.Weighted.Ratio

variable {u v y : ℝ}

def spread (r : ℝ) := r + 1/r - 2

theorem spread_eq (hy : 0 < y) : spread y = (y-1)^2/y := by
  rw [spread]
  field_simp <;> ring

theorem spread_pos (h : 1 < y) : 0 < spread y := by
  have hy := zero_lt_one.trans h
  rw [spread_eq hy]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr h)) hy

theorem spread_mono (hu : 1 ≤ u) (h : u ≤ v) : spread u ≤ spread v := by
  have ha : 0 < u := zero_lt_one.trans_le hu
  have hb := ha.trans_le h
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu (hu.trans h)))
  rw [spread_eq ha,spread_eq hb,div_le_div_iff₀ ha hb]
  linarith only [hh]

theorem block_mono (hy : 0 < y) (hu : 0 ≤ u) (h : u ≤ v) (p : ℕ) :
    block y u p ≤ block y v p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih =>
    apply mul_le_mul ih _ (step_pos (by positivity) hu).le (block_pos hy (hu.trans h) p).le
    exact div_le_div_of_nonneg_right (add_le_add le_rfl h) (by positivity)

theorem forward (hy : 0 < y) (hu : 0 < u) (p : ℕ) :
    (block y u (p+1)-1)/u = (block y u p-1)/u + block y u p/(y+p) := by
  have h : 0 < y+p := by positivity
  rw [block,step]
  field_simp <;> ring

theorem backward (hy : 0 < y) (hu : 0 < u) (p : ℕ) :
    (1/block y u (p+1)-1)/u =
      (1/block y u p-1)/u - (1/block y u p)/(y+p+u) := by
  have h : 0 < y+p := by positivity
  have hl := block_pos hy hu.le p
  rw [block,step]
  field_simp <;> ring

theorem secant (hy : 0 < y) (hu : 0 < u) (h : u ≤ v) (p : ℕ) :
    spread (block y u p)/u ≤ spread (block y v p)/v := by
  have hv := hu.trans_le h
  induction p with
  | zero => norm_num [block,spread]
  | succ p ih =>
    have ident (t : ℝ) (ht : 0 < t) :
        spread (block y t (p+1))/t = spread (block y t p)/t +
          block y t p/(y+p) - (1/block y t p)/(y+p+t) := by
      rw [show spread (block y t (p+1)) =
          (block y t (p+1)-1) + (1/block y t (p+1)-1) by unfold spread; ring,
        add_div,forward hy ht,backward hy ht,spread]
      ring
    rw [ident u hu,ident v hv]
    have hm := block_mono hy hu.le h p
    have hn := block_pos hy hu.le p
    have hk := block_pos hy hv.le p
    refine sub_le_sub (add_le_add ih (div_le_div_of_nonneg_right hm (by positivity))) ?_
    exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/block y v p)
      (by positivity) (add_le_add (le_refl (y+p)) h)).trans
      (div_le_div_of_nonneg_right (one_div_le_one_div_of_le hn hm) (by positivity))

end Patterns.Weighted.Ratio
