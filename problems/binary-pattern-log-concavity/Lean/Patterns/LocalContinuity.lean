import Patterns.LocalRadius
import Mathlib.Tactic.FunProp

/-!
# Compact sets for computing the capped density

Only finitely many pattern lengths and a closed subinterval of
radii for each of these lengths are needed on 0 < z ≤ U.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Set Filter Topology

def candidates (P : ℕ) (U : ℝ) :=
  {p : ℕ | P ≤ p ∧ 14 ≤ p ∧ ((p:ℝ)+2)^2 < 16*U}

variable {P p : ℕ} {x z U : ℝ}

theorem candidates_finite (P : ℕ) (U : ℝ) : (candidates P U).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (16*U)
  apply (finite_Iic n).subset
  rintro p ⟨_,_,hp⟩
  have h : (p:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
  exact_mod_cast h

theorem dip_location (hp : 1 ≤ P) (hp' : P ≤ p) (hx : x ∈ Ioo 0 1)
    (hz : 0 < z) (hu : z ≤ U) (hd : profile p x z ≤ 1) :
    p ∈ candidates P U ∧ x ∈ radii p U := by
  have hh := hp.trans hp'
  have hs : 13 < p := lt_of_not_ge fun he => hd.not_gt (short_profile hh he hx.1 hx.2 hz)
  exact ⟨⟨hp',hs,(weight_bound hh hx.1 hx.2 hz hd).trans_le
    (mul_le_mul_of_nonneg_left hu (by norm_num))⟩,dip_radius hh hx.1 hx.2 hz hu hd⟩

theorem profile_pos (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    0 < profile p x z := by
  obtain ⟨he,he'⟩ := share_bounds hp hx.1 hx.2 hz
  have hs := slope_lower hp hx.1 hx.2 he he'
  have hm := mean_nonneg hp hx.1 hx.2
  have hg := geom_pos hx.1 hx.2
  exact div_pos (pow_pos (lt_of_lt_of_le (by positivity) hs) 2) (spread_pos hp hx.1 hx.2 he he')

theorem profile_continuous (hp : 0 < p) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    ContinuousAt (fun y : ℝ × ℝ => profile p y.1 y.2) (x,z) := by
  have ha := (sub_pos.mpr hx.2).ne'
  have hb := (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hp.ne')).ne'
  have hc : Real.sqrt (words p x ^ 2 + 4*z*x^p) ≠ 0 := by
    have := hx.1
    positivity
  have hf : ContinuousAt (fun y : ℝ × ℝ => words p y.1) (x,z) := by
    unfold words
    fun_prop (disch := exact ha)
  have hg : ContinuousAt (fun y : ℝ × ℝ => geom y.1) (x,z) := by
    unfold geom
    fun_prop (disch := exact ha)
  have hi : ContinuousAt (fun y : ℝ × ℝ => geom (y.1^p)) (x,z) := by
    unfold geom
    fun_prop (disch := exact hb)
  have he : ContinuousAt (fun y : ℝ × ℝ => share p y.1 y.2) (x,z) := by
    unfold share
    fun_prop (disch := exact hc)
  obtain ⟨hl,hu⟩ := share_bounds hp hx.1 hx.2 hz
  unfold profile
  have hs : ContinuousAt (fun y : ℝ × ℝ => slope p y.1 (share p y.1 y.2)) (x,z) := by
    unfold slope mean
    fun_prop
  have hw : ContinuousAt (fun y : ℝ × ℝ => spread p y.1 (share p y.1 y.2)) (x,z) := by
    unfold spread variance mean
    fun_prop
  exact (hs.pow 2).div hw (spread_pos hp hx.1 hx.2 hl hu).ne'

end Patterns.Weighted.LocalAxis
