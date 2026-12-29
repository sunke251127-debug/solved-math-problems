import Patterns.AxisFlowArcSeries
import Patterns.AxisFlowKernel
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The binomial series and its length moment

The binomial vanishes below its offset. The first
length moment uses just the same binomial and
the binomial one order higher.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

def arcFree (s a : ℕ) (X : ℂ) := X^(a+s)*(1/(1-X)^(s+1))

def freeRate (s a : ℕ) (X : ℂ) := (a:ℂ)+s+(s+1:ℂ)*X/(1-X)

theorem arc_free (s a : ℕ) :
    ArcSeries (fun n => shifted n s a) (arcFree s a) := by
  intro X _ hx
  rw [← hasSum_nat_add_iff' (a+s)]
  have hz : ∑ i ∈ range (a+s), (shifted i s a:ℂ)*X^i = 0 := by
    apply sum_eq_zero
    intro i hi
    have ht := mem_range.mp hi
    by_cases he : a ≤ i
    · simp [shifted,he,Nat.choose_eq_zero_of_lt (show i-a < s by omega)]
    simp [shifted,he]
  rw [hz,sub_zero]
  apply ((hasSum_choose_mul_geometric_of_norm_lt_one s hx).mul_left (X^(a+s))).congr_fun
  intro i
  simp only [shifted,if_pos (by omega : a ≤ i+(a+s)),show i+(a+s)-a=i+s by omega,pow_add X i]
  push_cast
  ring

theorem free_moment (s a n : ℕ) :
    ((a:ℝ)+s)*shifted n s a+((s:ℝ)+1)*shifted n (s+1) a =
      (n:ℝ)*shifted n s a := by
  rcases le_or_gt a n with ha|ha
  · have he : (((n-a).choose (s+1)):ℝ)*↑(s+1:ℕ) =
        (↑((n-a).choose s):ℝ)*↑(n-a-s:ℕ) := by exact_mod_cast Nat.choose_succ_right_eq (n-a) s
    rw [shifted,if_pos ha,shifted,if_pos ha]
    rcases le_or_gt s (n-a) with hs|hs
    · rw [Nat.cast_sub hs,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one] at he
      linarith only [he]
    rw [Nat.choose_eq_zero_of_lt hs,Nat.choose_eq_zero_of_lt (by omega : n-a < s+1)]
    simp
  simp [shifted,ha.not_ge]

theorem arc_free_length (s a : ℕ) :
    ArcSeries (fun n => (n:ℝ)*shifted n s a) (fun X => arcFree s a X*freeRate s a X) := by
  refine (((arc_free s a).scale ((a:ℝ)+s)).add
    ((arc_free (s+1) a).scale ((s:ℝ)+1))).congr (free_moment s a) ?_
  intro X
  unfold arcFree freeRate
  rw [← Nat.add_assoc a s 1,pow_succ X (a+s),pow_succ (1-X) (s+1)]
  simp only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Patterns.Weighted.AxisFlow
