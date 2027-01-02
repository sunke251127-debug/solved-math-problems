import Patterns.AxisPressureStationary
import Mathlib.Topology.Sequences

/-!
# Convergence of the score at an arbitrary maximizing term

The maximizing score divided by word length tends to
the reciprocal of the slope, even if there are ties at
infinitely many lengths. In particular the score grows.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Filter Topology Set

variable {Z : ℝ} (m : Model Z) {p : ℕ} {x : ℝ}

theorem compact_limit {f : ℕ → ℝ} {b : ℝ} (hf : ∀ n, f n ∈ Icc 0 1)
    (he : ∀ u : ℕ → ℕ, StrictMono u → ∀ a : ℝ, Tendsto (f ∘ u) atTop (𝓝 a) → a = b) :
    Tendsto f atTop (𝓝 b) := by
  rw [tendsto_def]
  intro S hS
  change ∀ᶠ i in atTop, f i ∈ S
  by_contra h
  have hh : ∃ᶠ i in atTop, f i ∉ S := by
    rw [Filter.Frequently]
    exact fun hh => h (hh.mono fun _ hi => not_not.mp hi)
  obtain ⟨v,hv,hn⟩ := extraction_of_frequently_atTop hh
  obtain ⟨a,_,u,hu,ha⟩ := isCompact_Icc.tendsto_subseq
    (x:=f ∘ v) (fun n => hf (v n))
  have ht := he (v ∘ u) (hv.comp hu) a ha
  subst a
  obtain ⟨i,hi⟩ := (ha.eventually (eventually_mem_set.mpr hS)).exists
  exact hn (u i) hi

theorem score_mem (p : ℕ) (x : ℝ) (n : ℕ) : score m p x n ∈ Icc 0 1 := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [score]
  unfold score
  refine ⟨div_nonneg (by positivity) (by positivity),?_⟩
  apply (div_le_one (show 0 < (n:ℝ) by positivity)).mpr
  exact_mod_cast mode_le m p (price p m.z x) n

theorem score_limit (hp : 2 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z) :
    Tendsto (score m p x) atTop (𝓝 (1 / speed p m.z x)) := by
  have h₀ : 0 < p := by omega
  apply compact_limit (score_mem m p x)
  intro u hu a ha
  apply (eq_div_iff (speed_pos hp hx h hz).ne').mpr
  exact stationary h₀ hx h hz (local_max m h₀ hx h hz hu.tendsto_atTop ha)

theorem eventually_large (hp : 2 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z) (K : ℕ) :
    ∀ᶠ n in atTop, K < mode m p (price p m.z x) n := by
  have hl : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := hl.eventually_lt (score_limit m hp hx h hz)
    (one_div_pos.mpr (speed_pos hp hx h hz))
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  unfold score at hn
  exact_mod_cast (div_lt_div_iff_of_pos_right (show 0 < (n:ℝ) by positivity)).mp hn

end Patterns.Weighted.AxisPressure
