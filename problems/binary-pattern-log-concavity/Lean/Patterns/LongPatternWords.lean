import Patterns.LongPatternPerturb
import Patterns.LongPatternRadius
import Patterns.LongPatternSlack
import Patterns.AvoidBridge

/-!
# Three consecutive scores, including score zero as a neighbor

The avoidance comparison uses the same exponents, orientation
and word length. It changes only the activity.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {Z : ℝ} (w : Family Z) {n k i : ℕ}

def avoid : Family := ⟨w.base,w.start,w.a,w.b,w.hp,0,le_rfl,zero_le_one⟩

def value (n i : ℕ) := w.words n i / mass w.model (i+w.model.rowShift)

theorem value_eq (hn : 1 ≤ n) (i : ℕ) :
    value w n i =
      norm w.model (w.a+w.b) n (i+w.model.degreeShift) (i+w.model.rowShift) w.offset := by
  rw [value,w.words_eq_entry n i hn,entry,norm]

theorem avoid_nonnegative (hn : 1 ≤ n) (i : ℕ) :
    0 ≤ value (avoid w) n i := by
  rw [value_eq _ hn]
  exact norm_nonnegative _ (by simp [Family.model]) rfl _ _ _ _

theorem words_ratio (hp : 5 ≤ w.a+w.b)
    (h : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ)) (hn : 1 ≤ n) (hi : i ≤ k+1) :
    Ratio n (radius k) (value w n i) (value (avoid w) n i) := by
  have hs : i+w.model.degreeShift+1 ≤ k+3 := by
    simp only [Family.model]; split <;> omega
  have hr : i+w.model.rowShift ≤ k+2 := by
    simp only [Family.model]; split <;> omega
  have ha : w.offset+(i+w.model.rowShift)*(w.a+w.b) ≤ (k+3)*(w.a+w.b) := by
    have hm := Nat.mul_le_mul_right (w.a+w.b) hr
    rw [Nat.succ_mul (k+2)]
    have ho : w.offset ≤ 1 := by unfold Family.offset; split <;> omega
    omega
  apply Ratio.mono _ (cost_le w.hp w.hz h hr) (avoid_nonnegative w hn i)
  rw [value_eq w hn,value_eq (avoid w) hn]
  exact perturb w.model (avoid w).model hp (by simp [Family.model])
    (by simp [Family.model,avoid]) rfl rfl
    (by simp only [Family.model]; split <;> norm_num)
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using h) hs (by omega) ha n

theorem supported (hp : 5 ≤ w.a+w.b)
    (h : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ))
    (hn : 1 ≤ n) (hb : 0 < w.words n k) : 0 < (avoid w).words n k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv := (words_ratio w hp h hn (Nat.le_succ k)).base_pos hn'
    (radius_nonnegative k) (div_pos hb (mass_pos w.model _))
  unfold value at hv
  rwa [lt_div_iff₀ (mass_pos _ _),zero_mul] at hv

end Patterns.Weighted.LongPattern
