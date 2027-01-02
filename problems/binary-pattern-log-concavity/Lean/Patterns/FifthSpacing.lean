import Patterns.FifthSpeed

/-!
# Integer consequences of the pole at the septic root

Changing from the shifted variable to the original word length
does not change the leading constant. Consecutive switches have
spacing asymptotic to that same constant divided by the squared
word length.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Filter Topology Set

variable {t : ℝ}

theorem integer_speed (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun z => ((12 + ⌈X z⌉₊ : ℕ):ℝ) * (z-t)) (𝓝[>] t) (𝓝 (speed t)) := by
  have hd : Tendsto (fun z => z-t) (𝓝[>] t) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] t ≤ 𝓝 t)).sub_const t)
  have hs := X_speed ht he
  have hu := hs.add (hd.const_mul 13)
  rw [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu
  · filter_upwards [self_mem_nhdsWithin] with z hz
    push_cast
    exact mul_le_mul_of_nonneg_right
      ((Nat.le_ceil (X z)).trans (le_add_of_nonneg_left (by norm_num))) (sub_pos.mpr hz).le
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have h := Nat.ceil_lt_add_one (X_spec ht he hz).1.le
    push_cast
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hz).le

theorem shifted_speed (ht : 0 < t) (he : septic t = 0) (a : ℝ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+a)*(switch i-t)) atTop (𝓝 (speed t)) := by
  have h := (switch_speed ht he).add (((switch_limit ht he).sub_const t).const_mul (a-12))
  rw [sub_self,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with i
  ring

theorem spacing (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun i : ℕ => ((i:ℝ)+24)^2 * (switch i - switch (i+1))) atTop
      (𝓝 (speed t)) := by
  have h₁ := shifted_speed ht he 24
  have h₂ := (shifted_speed ht he 23).comp (tendsto_add_atTop_nat 1)
  have hd := switch_offset ht he
  have hδ := (tendsto_const_nhds (x := (1:ℝ))).add
    (hd.sub (hd.comp (tendsto_add_atTop_nat 1)))
  have h := ((h₁.mul h₂).mul hδ).div_const (speed t)
  have hp := speed_pos ht he
  rw [sub_self,add_zero,mul_one,mul_div_cancel_right₀ _ hp.ne'] at h
  apply h.congr'
  filter_upwards with i
  have ha := sub_pos.mpr (switch_gt ht he i)
  have hb := sub_pos.mpr (switch_gt ht he (i+1))
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Patterns.Weighted.Fifth.Steps
