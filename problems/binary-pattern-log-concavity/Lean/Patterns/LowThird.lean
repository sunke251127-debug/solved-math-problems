import Patterns.LowColumn
import Patterns.ThresholdInfimum
import Patterns.StripFamily

/-! For the shortest descending family, column three has the same nonnegative
thresholds as its limiting gap, even with the shortest words removed. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Low
open Threshold

theorem third_boundary (z : ℝ) : oddGap 3 z = boundary z := by
  norm_num [oddGap,scale,Switch.loss,Switch.pol,boundary]
  ring

private theorem decreasing {z : ℝ} (hl : 1 ≤ z) (hu : z ≤ 22/5) :
    StrictAnti (fun n : ℕ => value n z) := by
  have hz : 0 < z := by linarith
  have hv : 5/22 ≤ z⁻¹ := by rw [← one_div,le_div_iff₀ hz]; linarith
  have ht : z⁻¹ ≤ 1 := by rw [← one_div,div_le_iff₀ hz]; linarith
  have hd : lead z⁻¹ < 0 :=
    ((coefficients_mono (by norm_num) hv ht).1).trans_lt (by norm_num [lead])
  obtain ⟨a,b,c,d,e,f⟩ := coefficients_pos (by linarith : 2/9 ≤ z⁻¹) ht
  apply strictAnti_nat_of_succ_lt
  intro i
  apply (neighbor_sign i hz).1.mpr
  rw [step_eq _ hz]
  have h : 0 < lower i z⁻¹ := by unfold lower; positivity
  exact mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hd.le (by positivity)).trans_lt h))

variable {Z : ℝ} (w : Family Z)
variable (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 1)
include hb hs hp

theorem third_strict (hz : w.z ≤ 22/5) (n : ℕ) (hi : 0 < w.words n 3) :
    boundary w.z < w.gap false n 3 := by
  rcases le_or_gt w.z 1 with hu|hu
  · let v : Family := ⟨w.base,w.start,w.a,w.b,w.hp,w.z,w.hz,hu⟩
    have hen : 1 ≤ n := by
      rcases n with _|n
      · exact False.elim ((lt_irrefl 0) (show (0:ℝ) < 0 from hi))
      · omega
    have h : column v.model (v.correction false) 3 = boundary w.z :=
      tendsto_nhds_unique (v.gap_tendsto false 3 (by decide)) (word_limit v hb hs hp)
    exact h.symm.trans_lt (v.all_column_bound false n 3 hen (by decide) hi)
  have hz' : 0 < w.z := by linarith
  have ha := decreasing hu.le hz
  have h6 := (third_support w hb hs hp hz' n).mp hi
  obtain ⟨i,rfl⟩ : ∃ i, n=i+6 := ⟨n-6,by omega⟩
  rw [(third_gap w hb hs hp hz' i).2]
  refine lt_of_le_of_lt ?_ (ha (Nat.lt_succ_self i))
  apply le_of_tendsto (word_limit w hb hs hp)
  filter_upwards [eventually_ge_atTop (i+7)] with m hm
  obtain ⟨j,rfl⟩ : ∃ j, m=j+6 := ⟨m-6,by omega⟩
  rw [(third_gap w hb hs hp hz' j).2]
  exact ha.antitone (by omega)

theorem third_test (N : ℕ) {η : ℝ} (he : 0 ≤ η) :
    (∀ n : ℕ, N ≤ n → 0 < w.words n 3 → η < w.gap false n 3) ↔ η ≤ boundary w.z := by
  constructor
  · intro hh
    apply ge_of_tendsto (word_limit w hb hs hp)
    filter_upwards [eventually_ge_atTop N, w.supported_eventually 3] with n hn hi
    exact (hh n hn hi).le
  · intro h n _ hi
    have hz : w.z ≤ 22/5 := by
      by_contra! hu
      have l := oddGap_strict (by decide : 1 ≤ 3) (by norm_num : (0:ℝ) ≤ 2)
        (show 2 < w.z by linarith)
      rw [third_boundary,third_boundary] at l
      exact (he.trans h).not_gt (l.trans (by norm_num [boundary]))
    exact h.trans_lt (third_strict w hb hs hp hz n hi)

theorem third_positive (N : ℕ) :
    (∀ n : ℕ, N ≤ n → 0 < w.words n 3 → 0 < w.gap false n 3) ↔
      4*w.z^3 ≤ (1+2*w.z)^2 := by
  have hz := w.hz
  rw [third_test w hb hs hp N le_rfl, boundary, mul_nonneg_iff_of_pos_left (by norm_num),
      sub_nonneg, div_le_one (by positivity)]

theorem third_eighth (N : ℕ) :
    (∀ n : ℕ, N ≤ n → 0 < w.words n 3 → 1/8 < w.gap false n 3) ↔ w.z ≤ 3/2 := by
  rw [third_test w hb hs hp N (by norm_num), ← third_boundary]
  exact oddGap_le_iff (by decide) (by norm_num) (by rw [third_boundary]; norm_num [boundary]) w.hz

end Patterns.Weighted.Low
