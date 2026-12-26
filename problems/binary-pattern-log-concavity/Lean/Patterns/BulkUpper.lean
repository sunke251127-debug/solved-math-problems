import Patterns.BulkPoint
import Patterns.BulkDescent

/-! An explicit converse, within one unit of the asymptotic constant
in the lower bound. No transcendental numerical approximation enters
the choice of radius or the exact monomer fraction. -/

noncomputable section
namespace Patterns.Density.Barrier
open Set

private lemma arithmetic {N : ℝ} (hn : 300000 ≤ N) :
    excess N (N/12.013) 0.8925 + (N+1+0.8925)*N*(1/150000) < 0 := by
  have hp : 0 < N := by linarith
  unfold excess
  rw [show (12.013:ℝ) = 12013/1000 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,hp]

theorem witness_low {p : ℕ} {x z : ℝ} (hp : 300000 ≤ p)
    (hx : x ∈ Ioo 0 (testRadius p)) (he : share p x z = 0.8925) :
    profile p x z < 1 := by
  have hi : (300000:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < p := by omega
  have h := hx.2.trans (test_mem hp).2
  obtain ⟨hm,hr⟩ := estimates hp hx.1 hx.2.le
  have hm' : 0 ≤ 1+mean p x := by linarith [mean_nonneg hp' hx.1 h]
  have hb := excess_mono (Nat.cast_nonneg p) hm' hm (by norm_num : (0:ℝ) < 0.8925)
    (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hr
    (show (0:ℝ) ≤ (p+1+0.8925)*p by positivity)
  rw [profile,he,div_lt_one (spread_pos hp' hx.1 h (by norm_num) (by norm_num)),
    ← sub_neg,balance]
  exact (add_le_add hb hc).trans_lt (arithmetic hi)

theorem long_dip {p : ℕ} {z : ℝ} (hp : 300000 ≤ p) (hz : 73*(p:ℝ)^2 ≤ z) :
    ∃ x ∈ Ioo 0 1, profile p x z < 1 := by
  obtain ⟨x,hx,he⟩ := target hp hz
  exact ⟨x,⟨hx.1,hx.2.trans (test_mem hp).2⟩,witness_low hp hx he⟩

end Patterns.Density.Barrier
