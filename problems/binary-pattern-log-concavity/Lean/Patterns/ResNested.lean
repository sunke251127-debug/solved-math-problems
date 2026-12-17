import Patterns.ResSharp
import Patterns.NestedReduction

/-! Identify the two-pattern specialization of a nested chain at every positive weight. -/

noncomputable section
namespace Patterns.Nested.Chain
open Weighted Filter

variable (p : Chain)

/-- Keep only the first extra pattern, with an explicit activity range. -/
def single (base u : Bool) {Z z : ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z) : Family Z :=
  ⟨base, u, p.a 0, p.b 0, p.hp, z, hz, hZ⟩

theorem single_count (base u : Bool) {Z z : ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z) (n k : ℕ) :
    p.count base u 1 z n k = (p.single base u hz hZ).words n k := by
  cases n with
  | zero => rfl
  | succ n => simp [count, joint, extra, factor, Family.words, single, Weighted.count]

theorem single_gap (base u : Bool) {Z z : ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (useDegree : Bool) (n k : ℕ) :
    p.gap base u 1 z useDegree n k = (p.single base u hz hZ).gap useDegree n k := by
  simp only [gap, Family.gap, p.single_count base u hz hZ]
  rfl

theorem pair_necessary (base u : Bool) {z : ℝ} (hz : 0 < z) (K : ℕ)
    (hs : p.StrictFactorial base u 1 z K) :
    base ≠ u ∧ z = (p.width 0 : ℝ)+1 := by
  let w := p.single base u hz.le le_rfl
  have hb : w.balanced := by
    refine w.balanced_of_tail hz 1 K ?_
    intro n k hn _ hk hu
    rw [← p.single_count base u hz.le le_rfl] at hu
    rw [← p.single_gap base u hz.le le_rfl]
    exact (hs n k hn hk hu).le
  simpa only [Family.balanced, w, single, width, Nat.cast_add] using hb

theorem pair_iff (base u : Bool) (hw : p.width 0 = 1) {z : ℝ} (hz : 0 < z)
    (K : ℕ) (hK : 1 ≤ K) :
    p.StrictFactorial base u 1 z K ↔ base ≠ u ∧ z = 2 := by
  have h := (p.single base u hz.le le_rfl).balanced_iff_tail hw hz 1 K hK
  simp only [StrictFactorial, p.single_count base u hz.le le_rfl, p.single_gap base u hz.le le_rfl]
  exact ⟨fun h₁ => h.mp fun n k hn _ => h₁ n k hn,
    fun h₁ n k hn => h.mpr h₁ n k hn hn⟩

theorem pair_sInf (base u : Bool) (hw : p.width 0 = 1) (hb : base ≠ u)
    (useDegree : Bool) (N K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k, 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < p.count base u 1 2 n k ∧
      x = p.gap base u 1 2 useDegree n k} = 1 := by
  let h : (0:ℝ) ≤ 2 := by norm_num
  simp only [p.single_count base u h le_rfl, p.single_gap base u h le_rfl]
  have hp : (p.a 0 : ℝ)+p.b 0 = 1 := by exact_mod_cast (show p.a 0+p.b 0=1 from hw)
  refine (p.single base u h le_rfl).balanced_sInf ⟨hb,?_⟩ hw useDegree N K hK
  change (2:ℝ) = p.a 0 + (p.b 0:ℝ) + 1
  rw [hp,one_add_one_eq_two]

end Patterns.Nested.Chain
