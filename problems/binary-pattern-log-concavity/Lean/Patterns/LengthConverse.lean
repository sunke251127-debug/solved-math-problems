import Patterns.LengthSharp

/-! A local converse. Requiring the four-unit inequality after each
change of origin detects the ordinary adjacent log-concavity test. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs}

theorem kernel_of_adjacent (h₀ : m 0 = 0) (hn : ∀ i, 0 ≤ m i) (hi : IntervalRow m)
    (ha : ∀ i, m i*m (i+2) ≤ m (i+1)^2) : Kernel m := by
  have he (i j : ℕ) (hij : i ≤ j) : m i*m (j+1) ≤ m (i+1)*m j := by
    induction j,hij using Nat.le_induction with
    | base => rw [mul_comm]
    | succ j hij ih =>
      by_cases hp : 0 < m i*m (j+1+1)
      · have hx := pos_of_mul_pos_left hp (hn _)
        have hy := pos_of_mul_pos_right hp (hn _)
        have hz := hi (by omega : i ≤ j+1) (by omega) hx hy
        apply le_of_mul_le_mul_right _ hz
        linarith only [mul_le_mul_of_nonneg_right ih hy.le,
          mul_le_mul_of_nonneg_left (ha j) (hn (i+1))]
      · exact (le_of_not_gt hp).trans (mul_nonneg (hn _) (hn _))
  refine ⟨h₀,hn,?_⟩
  intro i j d hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc,← add_assoc]
    by_cases hp : 0 < m i*m (j+d+1)
    · have hx := pos_of_mul_pos_left hp (hn _)
      have hy := pos_of_mul_pos_right hp (hn _)
      have hz := hi (by omega : i ≤ i+d) (by omega) hx hy
      apply le_of_mul_le_mul_right _ hz
      linarith only [mul_le_mul_of_nonneg_right ih (hn (i+d+1)),
        mul_le_mul_of_nonneg_left (he (i+d) (j+d) (by omega)) hx.le]
    · exact (le_of_not_gt hp).trans (mul_nonneg (hn _) (hn _))

def tail (m : Coeffs) (d i : ℕ) : ℝ := if i=0 then 0 else m (i+d)

theorem Kernel.tail (hm : Kernel m) (d : ℕ) : Kernel (Length.tail m d) := by
  refine ⟨rfl,fun i => by unfold Length.tail; split; exact le_rfl; exact hm.nn _,?_⟩
  intro i j a hij
  by_cases hz : i=0
  · simp only [Length.tail,hz,if_true,zero_mul]
    exact mul_nonneg (by split; exact le_rfl; exact hm.nn _)
      (by split; exact le_rfl; exact hm.nn _)
  · simpa only [Length.tail,if_neg hz,if_neg (show j ≠ 0 by omega),
      if_neg (show i+a ≠ 0 by omega),if_neg (show j+a ≠ 0 by omega),
      add_right_comm i a d,add_right_comm j a d] using
      hm.cross (i+d) (j+d) a (by omega)

theorem four_iff (h₀ : m 0=0) (h : 0 ≤ m 1) :
    normalized m 4 2 * normalized m 4 4 ≤ normalized m 4 3^2 ↔
      m 1*m 3 ≤ m 2^2 := by
  have he : normalized m 4 3^2 - normalized m 4 2 * normalized m 4 4 =
      2/3*m 1^4*(m 2^2-m 1*m 3) := by
    norm_num [normalized,parts_two,show parts m 3=m ⊛ parts m 2 by rfl,
      show parts m 4=m ⊛ parts m 3 by rfl,Nat.choose,convolve,sum_range_succ,h₀]
    ring
  rw [← sub_nonneg,he]
  rcases h.eq_or_lt with h|h
  · rw [← h]; simp [sq_nonneg]
  · rw [mul_nonneg_iff_of_pos_left (by positivity : 0 < 2/3*m 1^4),sub_nonneg]

theorem kernel_iff_four (h₀ : m 0=0) (hn : ∀ i, 0 ≤ m i) (hi : IntervalRow m) :
    Kernel m ↔ ∀ d, normalized (tail m d) 4 2 * normalized (tail m d) 4 4 ≤
      normalized (tail m d) 4 3^2 := by
  constructor
  · exact fun hm d => (hm.tail d).ultra (by decide) (by decide)
  · intro h
    apply kernel_of_adjacent h₀ hn hi
    intro i
    cases i with
    | zero => simp [h₀,sq_nonneg]
    | succ i =>
      have ht := (four_iff (m := tail m i) rfl (hn (1+i))).mp (h i)
      simpa only [tail,show 1+i=i+1 by omega,show 2+i=i+1+1 by omega,
        show 3+i=i+1+2 by omega,ite_false,Nat.succ_ne_zero] using ht

end Patterns.Length
