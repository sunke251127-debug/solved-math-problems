import Patterns.AxisFlowThinPower

/-!
# Selecting a lower bound on the odd loss

Below one percent use the trial weight. Above
one percent two blocks of powers make the other
branch small enough to take the trivial bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_decay (hr : 1000000000000000000 ≤ r) (he : 1/100 ≤ e) :
    (r:ℝ)*thinPower r e ≤ 1/1000 := by
  have hh : (1000000000000000000:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < e := by linarith only [he]
  let n := (r-1)/2
  have hn : r ≤ 3*n := by unfold n; omega
  have hk : (r:ℝ) ≤ 3*n := by exact_mod_cast hn
  have ht : (r:ℝ)/300 ≤ (1+19/10*e)^n := by
    linarith only [hk,one_add_mul_le_pow (show -2 ≤ 19/10*e by linarith only [hp]) n,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [← pow_mul] at hu
  have hv := hu.trans (pow_le_pow_right₀ (by linarith only [hp]) (show n*2 ≤ r-1 by
    unfold n; omega))
  rw [thinPower,thinRatio,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  linarith only [hv,hh,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg r)]

def ThinChoice (r j : ℕ) (e t w : ℝ) : Prop :=
  0 ≤ w ∧ w < 1 ∧ 4*w ≤ (1-w)^2*loss j t ∧
    (102/100*thinPower r e ≤ w ∨ (r:ℝ)*thinPower r e ≤ 1/1000)

theorem SaddlePoint.thin_choice (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    ∃ w, ThinChoice (slotsAt c) (firstOddAtLeast c.k) (Density.share c.p x z)
      (z/(c.p:ℝ)^2) w := by
  have hs := (slot_range c).1
  have ha := hk.trans hs
  have hz := h.weight
  rcases le_total (Density.share c.p x z) (1/100) with ht|ht
  · have he := (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 hz).1
    have hb := h.thin_weight hr ht
    have hm := thin_size (show (1000:ℝ) ≤ c.k by exact_mod_cast (show 1000 ≤ c.k by omega))
      (Nat.cast_le.mpr hs) he hb hr.2.2.2.2.2.1
    obtain ⟨hl,hq⟩ := thin_trial he ht hb
    have hu := show 0 < 5/(7*Density.share c.p x z) by positivity
    obtain ⟨hx,hy⟩ := ratio_range hu
    have hi := thin_loss (firstOddAtLeast_odd c.k) hu hl
    refine ⟨ratioRoot (5/(7*Density.share c.p x z))^(firstOddAtLeast c.k+1),
      (pow_pos hx _).le,pow_lt_one₀ hx.le hy (Nat.succ_ne_zero _),hi,.inl ?_⟩
    rw [hq]
    exact thin_dominates (by omega) ((odd_le_succ c.k).trans (by omega)) he ht hm
  refine ⟨0,le_rfl,zero_lt_one,?_,.inr (thin_decay ha ht)⟩
  rw [mul_zero]
  unfold Switch.loss
  positivity

end Patterns.Weighted.AxisFlow
