import Patterns.AxisPressureOffsetPower
import Patterns.AxisPressureFloors
import Patterns.AxisBandOdd
import Patterns.AxisWords

/-!
# The loss before the end of the offset interval

An actual pattern with excess length 55 can be used even
when the reference has a smaller starting parameter.
The odd branch always uses the original denominator P².
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch Axis AxisBand Low

variable {P K j : ℕ} {z : ℝ}

theorem offset_root (hp : 1 ≤ P) (hu : P ≤ 55) :
    27 ≤ (1513:ℝ)/P := by
  have hh : (P:ℝ) ≤ 55 := by exact_mod_cast hu
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem offset_loss (hp : 1 ≤ P) (hu : P ≤ 55) (hj : 1 ≤ j)
    (ho : j%2=1) (hn : 45000 ≤ P*(j+1))
    (hz : 0 ≤ z) (ht : z ≤ 756*55^2) :
    ((j:ℝ)+1)^2*loss j (z/(P:ℝ)^2) < 1/100 := by
  let a := (1513:ℝ)/P
  have ha : 27 ≤ a := offset_root hp hu
  have ha' : 0 < a := by linarith
  have hv : z/(P:ℝ)^2 < a*(a+1) := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    have he : 1513/(P:ℝ)*(1513/P+1)*(P:ℝ)^2 = 1513*(1513+(P:ℝ)) := by
      field_simp <;> ring
    rw [he]
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) P]
  have hq := offset_power hp hu hn
  rw [Nat.cast_succ] at hq
  have hq' : ratioRoot a^(j+1) ≤ 1/100 := by
    have hh : ratioRoot a^(j+1) ≤ ((j:ℝ)+1)^2 * ratioRoot a^(j+1) :=
      le_mul_of_one_le_left (pow_nonneg (ratio_range ha').1.le _) (by
        nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)])
    exact hh.trans (hq.le.trans (by norm_num))
  have hb : 4+1/(a*(a+1)) ≤ 5*(1-1/100)^2 := by
    have hl : 1/(a*(a+1)) ≤ 1/100 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hl := (loss_strict j hj (by positivity) hv).trans_le
    (trial_loss_le ha' ho hq' (by norm_num) hb)
  have h := mul_lt_mul_of_pos_left hl (show 0 < ((j:ℝ)+1)^2 by positivity)
  change ((j:ℝ)+1)^2*ratioRoot a^(j+1) < 1/500 at hq
  linarith only [h,hq]

theorem offset_drop (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 278 ≤ K)
    (hn : 45000 ≤ P*K) (hz : 0 < z) (ht : z ≤ 756*55^2) :
    drop P (firstOddAtLeast K) z < 1/100 ∧ 98/100 ≤ reference P K z := by
  let j := firstOddAtLeast K
  have hj : 278 ≤ j := hk.trans (le_firstOddAtLeast K)
  have ho : j%2=1 := firstOddAtLeast_odd K
  have he := offset_loss hp hu (by omega : 1 ≤ j) ho
    (hn.trans (Nat.mul_le_mul_left P ((le_firstOddAtLeast K).trans (Nat.le_succ _)))) hz.le ht
  have hs : scale 1 j ≤ 1 := by
    unfold scale
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl : 0 ≤ loss j (z/(P:ℝ)^2) := by unfold loss; positivity
  have hq : scale 1 j - oddBranch P j z ≤ ((j:ℝ)+1)*loss j (z/(P:ℝ)^2) := by
    rw [oddBranch,oddGap]
    linarith only [mul_le_mul_of_nonneg_right hs
      (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl)]
  obtain ⟨hx,hy⟩ := drop_bounds hp hz ho
  have hd : drop P j z < 1/100 := by
    linarith only [hy,he,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg j),
      mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl]
  refine ⟨hd,le_min (le_trans (by norm_num) (scale_floor hk)) ?_⟩
  change 98/100 ≤ oddBranch P j z
  linarith only [hx,hd,scale_floor hj]

end Patterns.Weighted.AxisPressure
