import Patterns.FixedRateCap

/-!
# Sharp cutoffs two and three

A single point on the shape curve already beats every
short center. At cutoff two let the ratio grow without
bound to get the value four.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Filter Topology

variable {r : ℝ} {P : ℕ} {c : Center}

theorem two_shape (hr : 1 < r) : shape 2 r = 4/(1+1/r)^2 := by
  have ha := zero_lt_one.trans hr
  have hb := pow_gt hr (show 1 ≤ 2 by decide)
  rw [shape,Ratio.spread_eq (by positivity),div_div_eq_mul_div]
  have ht : 0 < 1+1/r := by positivity
  rw [div_eq_div_iff (sq_pos_of_pos (sub_pos.mpr hb)).ne' (pow_ne_zero _ ht.ne')]
  field_simp <;> ring

theorem cap_two : cap 2 = 4 := by
  have hp : 2 ≤ 2 := le_rfl
  apply le_antisymm
  · apply (cap_lub hp).2
    rintro _ ⟨r,hr,rfl⟩
    have h := shape_lt hr hp
    norm_num at h
    exact h.le
  have ht : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := (tendsto_const_nhds (x:=(4:ℝ))).div
    (((tendsto_const_nhds (x:=(1:ℝ))).add ht).pow 2) (by norm_num)
  rw [add_zero,one_pow,div_one] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  rw [Pi.div_apply,← two_shape hr]
  exact shape_le hp hr

theorem above_half (hp : 2 ≤ P) (hl : P ≤ 3) : 1/2 < cap P := by
  have h : 1/2 < shape 3 2 := by norm_num [shape,Ratio.spread]
  have hr : (1:ℝ) < 2 := by norm_num
  exact h.trans_le ((shape_mono (by omega) hr hl).trans (shape_le hp hr))

theorem low_lt (hp : 2 ≤ P) (hl : P ≤ 3) (hc : P ≤ c.p) : normalized c < cap P := by
  rcases lt_or_ge c.n (Ratio.needed c) with hn|hn
  · exact (short_bound (hp.trans hc) hn).trans (above_half hp hl)
  exact full_lt hp hc hn

theorem low_lub (hp : 2 ≤ P) (hl : P ≤ 3) (K : ℕ) : IsLUB (values P K) (cap P) := by
  refine ⟨?_,fun _ hu => cap_lower hp hu⟩
  rintro _ ⟨c,h,_,rfl⟩
  exact (low_lt hp hl h.1).le

theorem low_omitted (hp : 2 ≤ P) (hl : P ≤ 3) (K : ℕ) : cap P ∉ values P K := by
  rintro ⟨c,h,_,he⟩
  exact (low_lt hp hl h.1).ne' he

end Patterns.Weighted.FixedRate
