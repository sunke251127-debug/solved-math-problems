import Patterns.IntegerSearchSupport
import Mathlib.Algebra.Polynomial.Reverse

/-!
# A pair of polynomials in the original length

Reflect the two reciprocal-length polynomials at the same degree.
The denominator at each integer in range is exactly the square
of the literal count, with its multiplicities and weights.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LastShift LongPattern Polynomial

def order (c : Center) := 2*(c.k+degreeShift c)
def top (c : Center) (z : ℝ) := reflect (order c) (specialize z (quotient c).top)
def bot (c : Center) (z : ℝ) := reflect (order c) (specialize z (quotient c).bot)

variable {c : Center} {z : ℝ} {n : ℕ}

theorem reflect_degree {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)

theorem reflect_eval {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) (hn : 1 ≤ n) :
    (reflect N p).eval (n:ℝ) = p.eval (1/(n:ℝ)) * (n:ℝ)^N := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  letI : Invertible (n:ℝ) := invertibleOfNonzero hn'.ne'
  have he := eval₂_reflect_mul_pow (RingHom.id ℝ) (n:ℝ) N (reflect N p) (reflect_degree hp)
  rw [reflect_reflect,eval₂_id,eval₂_id,invOf_eq_inv] at he
  rw [one_div,he]

theorem top_degree (c : Center) (z : ℝ) : (top c z).natDegree ≤ order c :=
  reflect_degree (natDegree_map_le.trans (quotient_degree c).1)

theorem bot_degree (c : Center) (z : ℝ) : (bot c z).natDegree ≤ order c :=
  reflect_degree (natDegree_map_le.trans (quotient_degree c).2)

theorem top_eval (hz : 0 ≤ z) (hn : start c ≤ n) :
    (top c z).eval (n:ℝ) = trial c z n * counts c z n c.k ^ 2 := by
  have hs := (start_pos c).trans hn
  have hc : LastShift.cutoff c ≤ n := (le_max_left _ _).trans hn
  have hh := literal (c:=c) (y:=0) hz hs hc (active hz hn)
  rw [level_eval,zero_mul,sub_zero,sub_zero] at hh
  rw [top,reflect_eval (N:=order c) (p:=specialize z (quotient c).top)
    (natDegree_map_le.trans (quotient_degree c).1) hs,
    specialize_eval,order,Nat.mul_comm 2]
  exact hh

theorem bot_eval (hz : 0 ≤ z) (hn : start c ≤ n) :
    (bot c z).eval (n:ℝ) = counts c z n c.k ^ 2 := by
  have hs := (start_pos c).trans hn
  have hc : LastShift.cutoff c ≤ n := (le_max_left _ _).trans hn
  have hh : offset c + (c.k+rowShift c)*c.p ≤ n :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.le_succ c.k) _)) _) hc
  rw [bot,reflect_eval (N:=order c) (p:=specialize z (quotient c).bot)
    (natDegree_map_le.trans (quotient_degree c).2) hs,
    specialize_eval,order,Nat.mul_comm 2,← exact_count hz hs hh]
  change atPair z _ (normalized c c.k ^ 2) * _ = _
  rw [map_pow,extended,mul_pow,pow_mul]

theorem bot_pos (hz : 0 ≤ z) (hn : start c ≤ n) : 0 < (bot c z).eval (n:ℝ) := by
  rw [bot_eval hz hn]
  exact sq_pos_of_pos (active hz hn)

end Patterns.Weighted.IntegerSearch
