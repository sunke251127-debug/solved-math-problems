import Patterns.LongPatternGap
import Patterns.LongPatternCross

/-!
# A strict quantitative margin over the limit of the same column

The lower bound holds for either scale, every orientation and
every supported word length, including n below the pattern length.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {Z : ℝ} (w : Family Z) (useDegree : Bool) {n k : ℕ}

theorem margin (hp : 5 ≤ w.a+w.b)
    (h : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 0 < w.words n k) :
    let g := column w.model (w.correction useDegree) k
    let t := multiplier w useDegree k
    g < t ∧ g+(t-g)*(retained k/n) ≤ w.gap useDegree n k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hv := cross w hp h hn hk hb
  have he := gap_algebra (s:=(k:ℝ)+w.model.degreeShift) (by positivity)
    (mass_pos w.model (k-1+w.model.rowShift)) (mass_pos w.model (k+w.model.rowShift))
    (mass_pos w.model (k+1+w.model.rowShift)) hb (scale_pos w useDegree k) hv
  change _ ∧ _ ≤ multiplier w useDegree k *
    (1-w.words n (k-1)*w.words n (k+1)/w.words n k^2)
  rw [multiplier_eq,column,gamma,det_eq _ k hk]
  exact he

theorem strict (hp : 5 ≤ w.a+w.b)
    (h : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  obtain ⟨hg,he⟩ := margin w useDegree hp h hn hk hb
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hg)
    (div_pos (retained_pos k) (by exact_mod_cast hn)))).trans_le he

end Patterns.Weighted.LongPattern
