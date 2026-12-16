import Patterns.WeightedThreeAll
import Patterns.SwitchClassification

/-! The complete high-score tail is bounded by one rational function. -/

noncomputable section
namespace Patterns.Weighted.Down
variable (w : Family)

theorem even_tail_limit (hb : w.base=true) (hu : w.start=true)
    (M k : ℕ) (hm : 10 ≤ M) (he : M%2=0) (hk : M ≤ k) :
    ((M:ℝ)+1)/(M+2) ≤ w.baseLimit k := by
  have hr := w.descending_default hb hu M (by omega) (Or.inr hm)
  have ht : w.best false M = w.baseLimit M := min_eq_left hr.le
  have hv : w.best false M ≤ w.baseLimit k :=
    (w.best_isLeast false M (by omega)).2 ⟨k,hk,rfl⟩
  apply le_trans _ hv
  have hs : (-1:ℝ)^M=1 := by
    obtain ⟨j,rfl⟩ : ∃ j,M=2*j := ⟨M/2,by omega⟩
    rw [pow_mul]; norm_num
  rw [ht,w.descending_limit hb hu M (by omega),hs]
  have hx := w.effective_range.1
  have hz : 0 ≤ Switch.loss M w.effective := by unfold Switch.loss; positivity
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

/-- Uniform in the length-three weight, including both zero and one. -/
theorem even_tail (hb : w.base=true) (hu : w.start=true) (hp : w.a+w.b=1)
    (n M k : ℕ) (hn : 1 ≤ n) (hm : 10 ≤ M) (he : M%2=0) (hk : M ≤ k)
    (hw : 0 < w.words n k) :
    ((M:ℝ)+1)/(M+2) * (1 + ((M:ℝ)-3)/((n:ℝ)-M-((M+1)/2:ℕ))) ≤
      w.gap false n k := by
  have hi : w.index k=k := by simp [Family.index,Family.model,Family.offset,hb,hu]
  have hs : w.model.degreeShift=1 := by simp [Family.model,hb,hu]
  have hc : w.correction false=1 := by simp [Family.correction,hs]
  have hv := hw
  rw [w.weighted_path_count hp n k hn (Or.inl (by omega)),hi,hs] at hv
  have ht := w.pathLaw.entry_range _ _ _ (by omega) hv
  let e := n-(k+1)/2-(k+1)
  have hg := w.weighted_three_correction hp false n k e hn (by omega) hw (by omega)
    (by unfold e; omega)
  rw [hs, Nat.cast_one,show (k:ℝ)+1-4=k-3 by ring] at hg
  apply le_trans _ hg
  rw [mul_add,mul_one]
  apply add_le_add (even_tail_limit w hb hu M k hm he hk)
  have hmk : (M:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (10:ℝ) ≤ M := by exact_mod_cast hm
  have hd : (e:ℝ)+1 ≤ (n:ℝ)-M-((M+1)/2:ℕ) := by
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    exact_mod_cast (show e+1+(M+1)/2+M ≤ n by unfold e; omega)
  have hd' := lt_of_lt_of_le (show (0:ℝ) < e+1 by positivity) hd
  have ha : ((M:ℝ)+1)/(M+2) ≤ scale (w.correction false) k := by
    rw [hc,scale,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hmk]
  have h₃ : (0:ℝ) ≤ (M:ℝ)-3 := by linarith
  exact mul_le_mul ha (div_le_div₀ (by linarith) (by linarith) (by positivity) hd)
    (div_nonneg h₃ hd'.le) (by rw [hc,scale]; positivity)

end Patterns.Weighted.Down
