import Patterns.ZeroGap
import Patterns.ZeroLimits

/-! The full moving-column criterion in the flat zero-weight case. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology

variable (w : Family)

private theorem density_bounds (hp : w.a+w.b=1) (hz : w.z=0) (u : Bool)
    (hc : w.correction u=0) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr : w.regular k) (hu : 0 < w.words n k) :
    (k:ℝ)/n ≤ w.gap u n k - 1 ∧
    ((k:ℝ)/n < 1/8 → w.gap u n k - 1 ≤ 24*((k:ℝ)/n)) := by
  have ht := (w.zero_support hp hz n k hn hk).mp hu
  obtain ⟨e,hen⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hl,hv⟩ := w.weighted_three_zero_bounds hp hz u hc n k e hk hr hen
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply le_trans _ hl
    rw [div_le_div_iff₀ hn' (by positivity)]
    have hei : (e:ℝ)+1 ≤ n := by exact_mod_cast (show e+1 ≤ n by omega)
    exact (mul_le_mul_of_nonneg_left hei (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hn'.le)
  · intro h
    have hh : 8*k < n := by
      rw [div_lt_div_iff₀ hn' (by norm_num)] at h
      exact_mod_cast (show (8:ℝ)*k < n by linarith)
    have hd : w.model.degreeShift ≤ 1 := by simp [model]; split <;> simp
    have ht' : w.model.rowShift ≤ 1 := by simp [model]; split <;> simp
    have hs : (k:ℝ)+w.model.degreeShift ≤ 2*k := by
      exact_mod_cast (show k+w.model.degreeShift ≤ 2*k by omega)
    have hne : (n:ℝ) ≤ 2*((e:ℝ)+1) := by exact_mod_cast (show n ≤ 2*(e+1) by omega)
    apply le_trans hv
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn']
    nlinarith only [mul_le_mul_of_nonneg_right hs hn'.le,
      mul_le_mul_of_nonneg_left hne (Nat.cast_nonneg (α:=ℝ) k)]

/-- Zero weight and zero scale correction. Extremizing sequences are
precisely the sparse ones, with the first type-II score eventually absent. -/
theorem weighted_three_zero_moving (hp : w.a+w.b=1) (hz : w.z=0)
    (u : Bool) (hc : w.correction u=0) (K : ℕ) (hK : 1 ≤ K)
    (len col : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ len i ∧ K ≤ col i ∧ 0 < w.words (len i) (col i)) :
    Tendsto (fun i => w.gap u (len i) (col i)) atTop (𝓝 (w.best u K)) ↔
      (∀ᶠ i in atTop, w.regular (col i)) ∧
      Tendsto (fun i => (col i:ℝ)/len i) atTop (𝓝 0) := by
  have hb := w.weighted_three_zero_best hp hz u hc K hK
  rw [hb]
  constructor
  · intro hg
    have hr : ∀ᶠ i in atTop, w.regular (col i) := by
      filter_upwards [hg.eventually_lt_const (by norm_num : (1:ℝ) < 3/2)] with i hi
      obtain ⟨hn,hk,hu⟩ := hs i
      by_contra h
      have he := w.weighted_three_column_bound hp u (len i) (col i) hn (by omega) hu
      rw [(w.weighted_three_zero_limit hp hz u hc (col i) (by omega)).2 h] at he
      exact hi.asymm he
    refine ⟨hr,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro a ha
      exact Eventually.of_forall (fun i => ha.trans_le (by positivity))
    · intro a ha
      filter_upwards [hr,hg.eventually_lt_const (by linarith : (1:ℝ) < 1+a)] with i hi hl
      obtain ⟨hn,hk,hu⟩ := hs i
      have he := (w.density_bounds hp hz u hc (len i) (col i) hn (by omega) hi hu).1
      linarith
  · rintro ⟨hr,hd⟩
    apply tendsto_order.mpr
    constructor
    · intro a ha
      apply Eventually.of_forall
      intro i
      obtain ⟨hn,hk,hu⟩ := hs i
      have hh := w.weighted_three_cutoff_bound hp u K hK _ _ hn hk hu
      rw [hb] at hh
      exact ha.trans hh
    · intro a ha
      filter_upwards [hr,hd.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
        hd.eventually_lt_const (by linarith : (0:ℝ) < (a-1)/24)] with i hi hs' hl
      obtain ⟨hn,hk,hu⟩ := hs i
      have he := (w.density_bounds hp hz u hc (len i) (col i) hn (by omega) hi hu).2 hs'
      linarith

end Patterns.Weighted.Family
