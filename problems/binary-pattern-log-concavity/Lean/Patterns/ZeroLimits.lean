import Patterns.ZeroCounts
import Patterns.WeightedThreeAll

/-! At zero hit weight only the first column of orientation II can have a
different limit on the degree scale. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

theorem regular_iff (k : ℕ) (hk : 1 ≤ k) :
    w.regular k ↔ ¬(k=1 ∧ w.base=false ∧ w.start=true) := by
  cases hb : w.base <;> cases hs : w.start <;>
    simp [regular,offset,model,hb,hs] <;> omega

theorem weighted_three_zero_limit (hp : w.a+w.b=1) (hz : w.z=0)
    (u : Bool) (hc : w.correction u=0) (k : ℕ) (hk : 1 ≤ k) :
    (w.regular k → column w.model (w.correction u) k=1) ∧
    (¬ w.regular k → column w.model (w.correction u) k=3/2) := by
  have hscale : scale (w.correction u) k=1 := by
    simp [scale,hc,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
  rw [column,hscale,one_mul]
  constructor
  · intro hr
    have hd : det w.model k=0 := by
      rcases hr with ho|ho
      · have ht : w.model.boundary=0 := by
          unfold offset at ho
          split at ho
          · next h => simp [model,h]
          · omega
        simp [det,ht, show w.model.z=0 from hz]
      · simp [det,show w.model.z=0 from hz, zero_pow (by omega : k+w.model.rowShift-1 ≠ 0)]
    simp [gamma,hd]
  · intro hr
    rw [w.regular_iff k hk,not_not] at hr
    obtain ⟨rfl,hb,hs⟩ := hr
    have hp' : (w.a:ℝ)+w.b=1 := by exact_mod_cast hp
    norm_num [gamma,det,model,hb,hs,hp',hz,mass]

theorem weighted_three_zero_best (hp : w.a+w.b=1) (hz : w.z=0)
    (u : Bool) (hc : w.correction u=0) (K : ℕ) (hK : 1 ≤ K) :
    w.best u K = 1 := by
  have h := w.weighted_three_zero_limit hp hz u hc K hK
  have hh := (w.weighted_three_zero_limit hp hz u hc (K+1) (by omega)).1
    (Or.inr (by omega))
  rw [best,cutoff,hh]
  by_cases hr : w.regular K
  · rw [h.1 hr,min_self]
  · rw [h.2 hr]; norm_num

end Patterns.Weighted.Family
