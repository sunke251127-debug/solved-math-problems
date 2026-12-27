import WeightSign
import GraphPolynomial
import Mathlib.Algebra.Polynomial.Derivative

/-! First moments on actual maximum independent sets. All graphs
under comparison have equal mass. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}

open Polynomial

theorem sum_derivative (A : Finset Pt) :
    (derivative (forcingSum A (X : ℝ[X]))).eval 1=(costSum A id : ℝ) := by
  simp [forcingSum,costSum,eval_finset_sum,derivative_X_pow]

theorem at_one (n i j : ℕ) :
    (weightBetween n i j (X : ℝ[X])).eval 1=weightBetween n i j (1:ℝ) := by
  have e := map_weight (evalRingHom (1:ℝ)) X n i j
  simpa using e

theorem derivative_gap (g : i≤j) (v : j≤n/2) :
    (derivative (profileAt n i (X : ℝ[X]))).eval 1 -
      (derivative (profileAt n j (X : ℝ[X]))).eval 1=
      weightBetween n i j (1:ℝ)*88 := by
  rw [← eval_sub,← map_sub,profile_difference g v,derivative_mul,derivative_mul (f:=X-1)]
  simp only [eval_add,eval_mul,eval_sub,map_sub,eval_one,eval_X,derivative_X,derivative_one,
    sub_zero,sub_self,zero_mul,mul_zero,one_mul,zero_add,add_zero,at_one]
  congr 1
  norm_num [quintic]

theorem cost_gap (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4))
    (g : i≤j) (v : j≤n/2) (e : frequency A=pattern n i) (f : frequency B=pattern n j) :
    (costSum A id : ℝ) - (costSum B id : ℝ)=weightBetween n i j (1:ℝ)*88 := by
  rw [← sum_derivative A,← sum_derivative B,sum_at_pattern p a (g.trans v) e,
    sum_at_pattern p b v f]
  exact derivative_gap g v

theorem cost_strict (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4))
    (o : frequency B (4*n+4)<frequency A (4*n+4)) :
    costSum B id<costSum A id := by
  obtain ⟨i,⟨u,e⟩,_⟩ := extra_spectrum p a
  obtain ⟨j,⟨v,f⟩,_⟩ := extra_spectrum p b
  rw [e,f,low_at p u,low_at p v] at o
  have h : i<j := by
    rcases lt_trichotomy i j with y|y|y
    · exact y
    · exact (o.ne (congrArg _ y.symm)).elim
    exact (o.not_ge (low_descends y u).le).elim
  have w : (0:ℝ)<(costSum A id : ℝ) - (costSum B id : ℝ) :=
    (cost_gap p a b h.le v e f).symm ▸ mul_pos (weight_positive (by norm_num) h n) (by norm_num)
  exact_mod_cast sub_pos.mp w

theorem cost_iff (p : 0<n) (a : JointOptimal A (4*n+4)) (b : JointOptimal B (4*n+4)) :
    costSum A id=costSum B id ↔ frequency A=frequency B := by
  constructor
  · intro e
    apply (extra_low_iff p a b).mpr
    exact le_antisymm (le_of_not_gt fun h => (cost_strict p a b h).ne e.symm)
      (le_of_not_gt fun h => (cost_strict p b a h).ne e)
  intro x
  obtain ⟨j,⟨v,e⟩,_⟩ := extra_spectrum p a
  have h := cost_gap p a b le_rfl v e (x.symm.trans e)
  simp only [weightBetween,Finset.Ico_self,Finset.sum_empty,zero_mul,sub_eq_zero] at h
  exact_mod_cast h

end Hex.Honey
