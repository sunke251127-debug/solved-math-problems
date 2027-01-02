import Patterns.AxisFlowContraction
import Patterns.AxisFlowHalf
import Patterns.AxisPressureWindow

/-!
# An explicit bound on the change of odd loss

At the front of the separated range, 165 binomial orders
fit in the word. Thus the boosted argument stays below the
parameter corresponding to the roots 23.3 and −22.3. The
same square-tail bound pays for the change at all odd scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch AxisPressure

variable {i n s : ℕ} {x u : ℝ}

theorem keep_bounds (hn : 0 < n) (hs : 165*s ≤ n) :
    163/165 ≤ keep n s ∧ keep n s ≤ 1 := by
  have ht : 165*(s:ℝ) ≤ n := by exact_mod_cast hs
  unfold keep
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [ht]
  exact sub_le_self _ (by positivity)

theorem square_expense (hi : 279 ≤ i) (ho : i%2=1)
    (hx : 0 ≤ x) (hu : x ≤ 506) (hk : 163/165 ≤ u) :
    ((i:ℝ)+1)^2 * loss i (x/u^2) ≤ 3/2 := by
  have hk' : 0 < u := by linarith
  have hh : x/u^2 ≤ (223/10)*(223/10+1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hu,hk,sq_nonneg (u-163/165)]
  have hw := square_tail (a:=223/10) (by norm_num) (by norm_num) hi ho
  have he : 41/10*280^2*ratioRoot (223/10)^280 ≤ 3/2 := by
    rw [show (280:ℕ) = 70*4 by decide,pow_mul]
    norm_num [ratioRoot]
  refine le_trans ?_ (hw.trans he)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases hh.eq_or_lt with e|l
  · rw [e]
  exact (loss_strict i (by omega) (by positivity) l).le

theorem expense (hi : 279 ≤ i) (ho : i%2=1) (hx : 0 ≤ x) (hu : x ≤ 506)
    (hn : 0 < n) (hs : 165*s ≤ n) (hd : s ≤ i+1) :
    loss i (x/(keep n s)^2) - loss i x ≤ 6/(n:ℝ) := by
  obtain ⟨hk,hk'⟩ := keep_bounds hn hs
  have ht : 0 < keep n s := by linarith
  have hv : 0 ≤ x/(keep n s)^2 := by positivity
  have hh := loss_change i hv ht.le hk'
  rw [show keep n s^2*(x/keep n s^2)=x by field_simp] at hh
  apply le_trans hh
  have he : 1-keep n s = 2*(s:ℝ)/n := by unfold keep; ring
  have hd' : (s:ℝ) ≤ i+1 := by exact_mod_cast hd
  have hw : (i:ℝ)*s ≤ ((i:ℝ)+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) i),
      Nat.cast_nonneg (α:=ℝ) i]
  have hl : 0 ≤ loss i (x/(keep n s)^2) := by unfold loss; positivity
  rw [he,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hw hl,square_expense hi ho hx hu hk]

end Patterns.Weighted.AxisFlow
