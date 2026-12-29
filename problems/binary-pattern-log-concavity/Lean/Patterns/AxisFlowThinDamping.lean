import Patterns.AxisFlowThinCut

/-!
# Two hundred blocks at the shorter cutoff

Even the coarse quadratic scale bound gives
enough decay in the score range used for the
Gaussian approximation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_magnitude (hw : 1000000000000000000 ≤ w) (hq : 0 < q) (hh : q^2 ≤ 512*w)
    (hn : w ≤ 402*(n:ℝ)) : w ≤ 20000000000000000*((n:ℝ)*((9/100000)/q))^2 := by
  have hp : 0 < w := by linarith only [hw]
  apply le_of_mul_le_mul_right _ (pow_pos hq 2)
  rw [mul_assoc 20000000000000000,← mul_pow,mul_assoc (n:ℝ),div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,pow_le_pow_left₀ hp.le hn 2,
    sq_nonneg (n:ℝ)]

theorem thin_magnitude_power (hw : 1000000000000000000 ≤ w) (hy : 0 ≤ y)
    (hh : w ≤ 20000000000000000*y^2) :
    10^12*76*w^5 ≤ (1+y)^200 := by
  have hp : 0 < w := by linarith only [hw]
  have he : 5 ≤ 1+y := by
    have ht : 4 ≤ y := le_of_sq_le_sq (by linarith only [hh,hw]) hy
    linarith only [ht]
  have hj : 10^12*76*20000000000000000^5 ≤ (1+y)^190 :=
    (by norm_num : (10:ℝ)^12*76*20000000000000000^5 ≤ (5)^190).trans
      (pow_le_pow_left₀ (by norm_num) he _)
  have hk : y^10 ≤ (1+y)^10 := pow_le_pow_left₀ hy (le_add_of_nonneg_left zero_le_one) _
  rw [show (200:ℕ)=190+10 by decide,pow_add]
  apply le_trans _ (mul_le_mul hj hk (by positivity) (by positivity))
  linarith only [pow_le_pow_left₀ hp.le hh 5]

theorem thin_blocks (hk : 1000000000000000000 ≤ k) (hq : 0 < q)
    (hh : q^2 ≤ 512*((k:ℝ)+3)) (hy : 0 ≤ y) (hu : y ≤ 1)
    (ht : y^2*(1+(9/100000)/q) ≤ 1) : OuterSmall k y := by
  let n := (k-3)/400
  have hw : 1000000000000000000 ≤ (k:ℝ)+3 := by exact_mod_cast (by omega : 1000000000000000000 ≤ k+3)
  have hn : (k:ℝ)+3 ≤ 402*(n:ℝ) := by
    exact_mod_cast (show k+3 ≤ 402*n by unfold n; omega)
  have hm : 2*n*200 ≤ k-3 := by unfold n; omega
  exact outer_block hy hu (by positivity) ht hm
    (thin_magnitude_power hw (by positivity) (thin_magnitude hw hq hh hn))

theorem SaddlePoint.thin_small (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : OuterSmall c.k (waveCut x (thinAngle c.p)) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨ha,hb⟩ := wave_decay hu (arc_norm hx.le (thinAngle c.p))
  exact thin_blocks hk (outer_scale_pos (show 0 < c.p from c.hp) hx hu) (h.outer_large hr (by omega))
    ha.le hb (thin_reciprocal hr.1 hx hu)

end Patterns.Weighted.AxisFlow
