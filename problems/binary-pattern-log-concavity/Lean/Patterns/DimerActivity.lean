import Patterns.DimerProducts
import Patterns.DimerPathMark

/-! Homogenisation in the number of slots. All operations are
finite coefficient sums. There is no division by an activity or a series. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open Polynomial

def basis (p : ℕ) (z : ℝ) (n i : ℕ) :=
  parts (step p) (n-2*i) ⊛ parts (z • domino p) i

def inflate (p : ℕ) (z : ℝ) (n : ℕ) (P : ℝ[X]) : Coeffs :=
  ∑ i ∈ range (n/2+1), P.coeff i • basis p z n i

theorem conv_sum (X : Coeffs) {α : Type} (S : Finset α) (f : α → Coeffs) :
    X ⊛ (∑ i ∈ S, f i)=∑ i ∈ S, X ⊛ f i := by
  funext n
  simp only [convolve,sum_apply,mul_sum]
  rw [sum_comm]

variable (p : ℕ) (z : ℝ) (n : ℕ)

theorem inflate_add (P Q : ℝ[X]) :
    inflate p z n (P+Q)=inflate p z n P+inflate p z n Q := by
  simp only [inflate,coeff_add,add_smul,sum_add_distrib]

theorem inflate_scale (x : ℝ) (P : ℝ[X]) :
    inflate p z n (C x*P)=x • inflate p z n P := by
  simp only [inflate,coeff_C_mul,mul_smul,Finset.smul_sum]

theorem inflate_zero : inflate p z n 0=0 := by simp [inflate]

theorem inflate_one : inflate p z n 1=parts (step p) n := by
  simp only [inflate,coeff_one,ite_smul,one_smul,zero_smul]
  rw [sum_ite_eq' _ 0,if_pos (by simp)]
  unfold basis
  rw [mul_zero,Nat.sub_zero]
  exact identity_right _

theorem inflate_X (P : ℝ[X]) :
    inflate p z (n+2) (X*P)=(z • domino p) ⊛ inflate p z n P := by
  rw [inflate,show (n+2)/2+1=n/2+1+1 by omega,sum_range_succ',inflate,conv_sum]
  simp only [coeff_X_mul,coeff_zero_eq_eval_zero,eval_mul,eval_X,zero_mul,zero_smul,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [right_scale,basis,basis,parts,Length.swap (z • domino p),
    show n+2-2*(i+1)=n-2*i by omega]

theorem inflate_step {P : ℝ[X]} (hd : P.natDegree ≤ n/2) :
    inflate p z (n+1) P=step p ⊛ inflate p z n P := by
  rw [inflate,inflate,conv_sum]
  symm
  refine sum_congr rfl (g:=fun i => P.coeff i • basis p z (n+1) i) ?_ |>.trans ?_
  · intro i hi
    rw [mem_range] at hi
    dsimp only
    rw [right_scale,basis,basis,show n+1-2*i=n-2*i+1 by omega,parts,Length.assoc]
  · apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_smul]

theorem inflate_factor (a : ℝ) {P : ℝ[X]} (hd : P.natDegree ≤ n/2) :
    inflate p z (n+2) (PathSpectrum.factor a*P)=pair p (a*z) ⊛ inflate p z n P := by
  rw [PathSpectrum.factor,add_mul,one_mul,mul_assoc,inflate_add,inflate_scale,inflate_X,
    inflate_step _ _ (n+1) (hd.trans (by omega)),inflate_step _ _ n hd,
    pair,Length.add_left,scale_product,Length.assoc,scale_product,mul_smul,add_comm]

end Patterns.Weighted.Dimer
