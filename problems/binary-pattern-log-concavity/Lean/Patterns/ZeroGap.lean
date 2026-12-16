import Patterns.ZeroCounts
import Patterns.ZeroBound

/-! Sharp order of the flat-limit error. -/

noncomputable section
namespace Patterns.Weighted.Family
open Avoid

variable (w : Family)

private theorem zero_window (hp : w.a+w.b=1) (hz : w.z=0)
    (n k e : ℕ) (hk : 1 ≤ k) (hr : w.regular k) (he : 1 ≤ e)
    (hen : n=(k+w.model.rowShift)+(k+w.model.degreeShift)+e) :
    Fits (k+w.model.degreeShift:ℕ) e (w.words n (k-1)) (w.words n k) (w.words n (k+1)) := by
  have ho : w.offset ≤ 1 := by unfold offset; split <;> omega
  have hn : 1 ≤ n := by omega
  unfold regular at hr
  have h₀ : w.index (k-1) ≤ n := by unfold index; omega
  rw [w.zero_counts hp hz n (k-1) hn (Or.inr h₀) (by omega),
    w.zero_counts hp hz n k hn (Or.inl (by omega)) (by omega),
    w.zero_counts hp hz n (k+1) hn (Or.inl (by omega)) (by omega)]
  let s := k+w.model.degreeShift
  let t := s+e
  have ht : t=s+e := rfl
  have hs : 1 ≤ s := by dsimp [s]; omega
  rw [show k-1+w.model.degreeShift=s-1 by dsimp [s]; omega,
    show k+1+w.model.degreeShift=s+1 by dsimp [s]; omega,
    show n-(k-1+w.model.rowShift)=t+1 by dsimp [t,s]; omega,
    show n-(k+w.model.rowShift)=t by dsimp [t,s]; omega,
    show n-(k+1+w.model.rowShift)=t-1 by dsimp [t,s]; omega]
  have h := Avoid.binomial s e t hs he (Or.inl ht)
  by_cases hw : w.offset=0
  · simpa only [hw,if_true,add_zero] using h
  · simp only [if_neg hw]
    have hh := Avoid.binomial s e (t-1) hs he (Or.inr (by omega))
    rw [show t-1+1=t+1-1 by omega] at hh
    exact h.add hh

/-- A quantitative substitute for a fixed extremizing column when z=0. -/
theorem weighted_three_zero_bounds (hp : w.a+w.b=1) (hz : w.z=0)
    (u : Bool) (hc : w.correction u=0)
    (n k e : ℕ) (hk : 1 ≤ k) (hr : w.regular k)
    (hen : n=(k+w.model.rowShift)+(k+w.model.degreeShift)+e) :
    ((k:ℝ)+w.model.degreeShift)/(e+1) ≤ w.gap u n k - 1 ∧
    w.gap u n k - 1 ≤ 6*((k:ℝ)+w.model.degreeShift)/(e+1) := by
  have hn : 1 ≤ n := by omega
  have hb := (w.zero_support hp hz n k hn hk).mpr (by omega)
  have hs : (if u then (k:ℝ)+w.model.degreeShift else k) = (k:ℝ)+w.model.degreeShift := by
    cases u <;> simp [correction] at hc ⊢
    exact hc
  rw [gap,hs]
  rcases Nat.eq_zero_or_pos e with he|he
  · have hu : w.words n (k+1)=0 := by
      have hv : ¬ 0 < w.words n (k+1) := by
        rw [w.zero_support hp hz n (k+1) hn (by omega)]
        omega
      rw [w.weighted_path_count hp n (k+1) hn (Or.inl (by omega))] at hv ⊢
      exact le_antisymm (not_lt.mp hv) (w.pathLaw.entry_nn _ _ _)
    rw [hu,he]
    simp
    linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) w.model.degreeShift]
  · have h := (w.zero_window hp hz n k e hk hr he hen).bounds
      (by exact_mod_cast (show 0 < k+w.model.degreeShift by omega)) (by exact_mod_cast he) hb
    simpa only [Nat.cast_add] using h

end Patterns.Weighted.Family
