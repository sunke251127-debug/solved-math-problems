import Patterns.DensityWords

/-! Exact length threshold for the logarithmic derivatives of the limiting
series ratio. No saddle-point approximation is used in this theorem. -/

noncomputable section
namespace Patterns.Density
open Weighted Filter Topology

variable {Z : ℝ} (w : Family Z) {x : ℝ}

def wordPressure (x : ℝ) : ℝ :=
  Real.log (limUnder atTop (fun k => series w (k+1) x / series w k x))

def wordProfile (x : ℝ) : ℝ :=
  euler (wordPressure w) x ^ 2 / euler (euler (wordPressure w)) x

theorem wordPressure_eq (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) :
    wordPressure w x = pressure (w.a+w.b) w.z x := by
  unfold wordPressure pressure
  rw [(series_ratio w hx h hz).limUnder_eq]

theorem wordProfile_eq (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) :
    wordProfile w x = profile (w.a+w.b) x w.z := by
  have ht : wordPressure w =ᶠ[𝓝 x] pressure (w.a+w.b) w.z := by
    filter_upwards [Ioo_mem_nhds hx h] with y hy
    exact wordPressure_eq w hy.1 hy.2 hz
  have hd : euler (wordPressure w) =ᶠ[𝓝 x] euler (pressure (w.a+w.b) w.z) := by
    filter_upwards [ht.deriv] with y hy
    exact congrArg (fun t => y*t) hy
  unfold wordProfile
  rw [← curvature_eq w.hp hx h hz]
  unfold curvature
  rw [hd.eq_of_nhds]
  exact congrArg (fun t => euler (pressure (w.a+w.b) w.z) x ^ 2 / (x*t)) hd.deriv_eq

/-- Keep the two literal patterns and vary the hit weight independently. -/
def reweight (z : ℝ) (hz : 0 < z) : Family z :=
  ⟨w.base,w.start,w.a,w.b,w.hp,z,hz.le,le_rfl⟩

theorem short_words (hp : w.a+w.b+2 ≤ 15) (hx : 0 < x) (h : x < 1) (hz : 0 < w.z) :
    1 < wordProfile w x := by
  rw [wordProfile_eq w hx h hz]
  exact short_profile w.hp (by omega) hx h hz

theorem long_words (hp : 16 ≤ w.a+w.b+2) (hx : 0 < x) (h : x ≤ 1/101) :
    ∃ (z : ℝ) (hz : 0 < z), wordProfile (reweight w z hz) x < 1 := by
  have hx' : x < 1 := by linarith
  have hz := witness_pos w.hp hx hx'
  refine ⟨_,hz,?_⟩
  rw [wordProfile_eq _ hx hx' hz]
  exact long_profile (by omega : 14 ≤ w.a+w.b) hx h

/-- Universal strictness above 1 holds exactly through extra length 15,
in each of the four orientations and for every split into two runs. -/
theorem wordProfile_iff :
    (∀ (z : ℝ) (hz : 0 < z) (x : ℝ), 0 < x → x < 1 → 1 < wordProfile (reweight w z hz) x)
      ↔ w.a+w.b+2 ≤ 15 := by
  constructor
  · intro hall
    by_contra hn
    have hx : (0:ℝ) < 1/101 := by norm_num
    obtain ⟨z,hz,ht⟩ := long_words w (by omega) hx le_rfl
    exact ht.not_ge (hall z hz _ hx (by norm_num)).le
  · intro h z hz x hx hx'
    exact short_words _ h hx hx' hz

end Patterns.Density
