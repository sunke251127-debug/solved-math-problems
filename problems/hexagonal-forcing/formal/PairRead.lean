import PairDiff
import PairUpper

/-! Comparing the two integer moments is equivalent to comparing
the two integer scores. For equal first moments the entire linear
term cancels as a polynomial, before taking the second derivative. -/
namespace Hex.Honey.Radial
open Finset Charge Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {L W : List ℕ} {n k d r i j : ℕ} {A B : Finset Pt}
local notation "Z" => (X : ℤ[X])
noncomputable section

theorem slope_score (k : ℕ) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) :
    slope (output k W)=slope (output k L) ↔ lowScore n (code W)=lowScore n (code L) := by
  have h := congrArg slope (difference k x y u v)
  rw [slope_const,slope_delta,eval_mul,at_common,eval_add,eval_mul,eval_sub,
    at_linear,at_linear,linear_one,linear_one,show (delta Z).eval 1=0 by simp [delta],
    zero_mul,add_zero,← mul_sub] at h
  have h' := congrArg (fun t : ℤ => t=0) h
  have a : (4:ℤ)^(n+1)≠0 := by positivity
  have b : (2:ℤ)^W.sum*2^(n+1)≠0 := by positivity
  have c : (32:ℤ)^n≠0 := by positivity
  have d : (-2:ℤ)≠0 := by decide
  apply Iff.of_eq
  simpa only [mul_eq_zero,a,b,c,d,pow_ne_zero,two_ne_zero,false_or,sub_eq_zero] using h'

theorem slope_fold (k : ℕ) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) :
    slope (output k W)=slope (output k L) ↔
      ∀ i, i≤n → foldAt n (code W) i=foldAt n (code L) i := by
  rw [slope_score k x y u v,low_iff (code_sparse x u).toSmall
    (code_sparse y (by omega)).toSmall]

theorem curve_score (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (e : slope (output k W)=slope (output k L)) :
    curve (output k W)=curve (output k L) ↔ highScore n (code W)=highScore n (code L) := by
  have h := difference k x y u v
  have p := linear_same Z ((slope_fold k x y u v).mp e)
  rw [p,sub_self,zero_add,mul_left_comm (common k W.sum n)] at h
  have q := congrArg curve h
  rw [curve_const,curve_delta,eval_mul,at_common,eval_sub,at_cross,at_cross,mul_left_comm (8:ℤ),
    mul_sub (8:ℤ),cross_one x,cross_one y,← mul_sub] at q
  have h' := congrArg (fun t : ℤ => t=0) q
  have a : (4:ℤ)^(n+1)≠0 := by positivity
  have b : (2:ℤ)^W.sum*2^(n+1)≠0 := by positivity
  have c : (32:ℤ)^n≠0 := by positivity
  apply Iff.of_eq
  simpa only [mul_eq_zero,a,b,c,false_or,sub_eq_zero] using h'

theorem word_of_moments (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (a : slope (output k W)=slope (output k L))
    (b : curve (output k W)=curve (output k L)) : W=L ∨ W=L.reverse :=
  code_recover x y u (by omega) ((slope_score k x y u v).mp a) ((curve_score x y u v a).mp b)

end
end Hex.Honey.Radial