import Patterns.BulkBalance
import Patterns.DensityDerivative
import Patterns.LocalContinuity

/-! At fixed monomer fraction the exact excess is strictly increasing
in the radius. The decomposition in BulkBalance avoids differentiating
the variance a second time. -/

noncomputable section
namespace Patterns.Density.Barrier
open Set

variable {p : ℕ} {x y e : ℝ}

theorem mean_mono (hp : 0 < p) : MonotoneOn (mean p) (Ioo 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun t => variance p t / t)
  · exact fun _ ht => (mean_deriv hp ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have hh : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    exact (mean_deriv hp hh.1 hh.2).hasDerivWithinAt
  · intro t ht
    have hh : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    exact div_nonneg (variance_nonneg hp hh.1 hh.2) hh.1.le

theorem geom_lt (_hx : 0 < x) (h : x < y) (hy : y < 1) : geom x < geom y := by
  have h₁ := sub_pos.mpr (h.trans hy)
  have h₂ := sub_pos.mpr hy
  unfold geom
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [h]

theorem excess_mono {P M N : ℝ} (hp : 0 ≤ P) (hm : 0 ≤ M) (hn : M ≤ N)
    (he : 0 < e) (he' : e < 1) : excess P M e ≤ excess P N e := by
  have ht : 0 ≤ 1-e^2 := by nlinarith
  unfold excess
  apply sub_le_sub _ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hn 2) (by positivity))
    (mul_le_mul_of_nonneg_left hn (by positivity))

theorem gap_order (hp : 0 < p) (hx : 0 < x) (h : x < y) (hy : y < 1)
    (he : 0 < e) (he' : e < 1) :
    slope p x e ^ 2 - spread p x e < slope p y e ^ 2 - spread p y e := by
  have h1 := h.trans hy
  have h2 := hx.trans h
  have hm := mean_mono hp ⟨hx,h1⟩ ⟨h2,hy⟩ h.le
  have hg := geom_lt (pow_pos hx p) (pow_lt_pow_left₀ h hx.le hp.ne')
    (pow_lt_one₀ h2.le hy hp.ne')
  rw [balance,balance]
  have hh : 0 ≤ 1 + mean p x := by linarith [mean_nonneg hp hx h1]
  exact add_lt_add_of_le_of_lt
    (excess_mono (Nat.cast_nonneg p) hh (add_le_add le_rfl hm) he he')
    (mul_lt_mul_of_pos_left hg (by positivity))

end Patterns.Density.Barrier
