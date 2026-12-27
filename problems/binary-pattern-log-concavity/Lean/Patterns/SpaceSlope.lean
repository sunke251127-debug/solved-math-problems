import Patterns.SpaceDegree
import Patterns.SlopeAsymptote

/-!
# Comparing the top-degree slope to the reference

If the neighboring degrees sum to less than twice the middle
degree plus one, the scaled gap tends to zero. In the equality
case the limiting ratio depends only on three coefficients.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Filter Topology

variable {P K l m u e : ℕ} {c : Center}

def speed (c : Center) (l m u : ℕ) :=
  ((c.k:ℝ)+1)*coeff c (c.k-1) l*coeff c (c.k+1) u/(coeff c c.k m)^2

theorem cancel (h : l+u+e = 2*m+1) {z b : ℝ} (hz : 0 < z) (hb : b ≠ 0) (k a d : ℝ) :
    k*(a/z^l)*(d/z^u)/(b/z^m)^2 / z^e - k/z = -(k*(1-a*d/b^2))/z := by
  have hp : z^l*z^u*z^e = (z^m)^2*z := by
    rw [← pow_add,← pow_add,h,pow_succ,show 2*m = m*2 by omega,pow_mul]
  calc
    _ = k*a*d*(z^m)^2/(b^2*(z^l*z^u*z^e)) - k/z := by field_simp <;> ring
    _ = _ := by rw [hp]; field_simp <;> ring

theorem scaled (hl : atMost c (c.k-1) l) (hm : Top c c.k m) (hu : atMost c (c.k+1) u)
    (h : l+u+e = 2*m+1) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop
      (𝓝 (if e = 0 then speed c l m u else 0)) := by
  have h₁ := row_limit c _ hl
  have h₂ := row_limit c _ hm.bound
  have h₃ := row_limit c _ hu
  have hg := (((tendsto_const_nhds (x:=(c.k:ℝ)+1)).mul h₁).mul h₃).div
    (h₂.pow 2) (pow_ne_zero 2 hm.pos.ne')
  have hh : Tendsto (fun z : ℝ => ((c.k:ℝ)+1)*(c.row z (c.k-1)/z^l)*
      (c.row z (c.k+1)/z^u)/(c.row z c.k/z^m)^2 / z^e)
      atTop (𝓝 (if e = 0 then speed c l m u else 0)) := by
    by_cases he : e = 0
    · simp only [he,pow_zero,div_one,if_true]
      exact hg
    rw [if_neg he]
    exact hg.div_atTop (tendsto_pow_atTop he)
  have hk : Tendsto (fun z : ℝ => ((c.k:ℝ)+1)/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hx := hh.sub hk
  rw [sub_zero] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),h₂.eventually_const_lt hm.pos] with z hz hb
  have hn : c.row z c.k ≠ 0 := by
    intro he
    rw [he,zero_div] at hb
    exact lt_irrefl _ hb
  exact cancel h hz hn _ _ _

theorem necessary (hp : 1 ≤ P) (hf : ∃ᶠ z : ℝ in atTop, fails P K c z)
    {v : ℝ} (h : Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 v)) :
    Ray.rate P (firstOddAtLeast K) ≤ v := by
  let j := firstOddAtLeast K
  have hr : Tendsto (fun z : ℝ => Slope.intercept P j/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := h.add hr
  rw [add_zero] at he
  by_contra! hh
  obtain ⟨z,hz,hi,hl⟩ :=
    (hf.and_eventually ((eventually_gt_atTop (0:ℝ)).and (he.eventually_lt_const hh))).exists
  have hx := Slope.parallel hp K hi.le
  change -c.gap z / z + Slope.intercept P j/z < Ray.rate P j at hl
  rw [← add_div,div_lt_iff₀ hi] at hl
  linarith only [hz.2.2,hl,hx]

theorem excess (hp : 1 ≤ P) (hf : ∃ᶠ z : ℝ in atTop, fails P K c z)
    (hl : Top c (c.k-1) l) (hm : Top c c.k m) (hu : Top c (c.k+1) u) :
    2*m < l+u := by
  by_contra! hh
  have ht := scaled (e:=2*m+1-(l+u)) hl.bound hm hu.bound (by omega)
  rw [if_neg (by omega)] at ht
  exact (Ray.rate_pos hp _).not_ge (necessary hp hf ht)

theorem descent (hp : 1 ≤ P) (hf : ∃ᶠ z : ℝ in atTop, fails P K c z)
    (hl : Top c (c.k-1) (m+1)) (hm : Top c c.k m) (hu : Top c (c.k+1) m) :
    Ray.rate P (firstOddAtLeast K) ≤ speed c (m+1) m m := by
  have ht := scaled (e:=0) hl.bound hm hu.bound (by omega)
  rw [if_pos rfl] at ht
  exact necessary hp hf ht

end Patterns.Weighted.Space
