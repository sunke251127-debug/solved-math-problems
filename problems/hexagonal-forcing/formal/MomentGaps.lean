import TwoVariations

/-! Exact differences of graph moments. In particular every
nonzero first difference is at least 2^(k-3) in absolute value.
For tied first moments the second differences have the same divisor. -/
namespace Hex.Honey.Radial
open Finset Charge Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {L W : List ℕ} {n k d r i j : ℕ} {A B : Finset Pt}
local notation "Z" => (X : ℤ[X])
noncomputable section

theorem common_scale (n r : ℕ) :
    (4:ℤ)^(n+1)*2^(4*n+r)=2*(2^r*2^(n+1))*32^n := by
  rw [show (4:ℤ)=2^2 by decide, show (32:ℤ)=2^5 by decide,← pow_mul,← pow_mul,
    ← pow_add,← pow_add,← pow_succ',← pow_add]
  congr 1
  omega

theorem first_gap (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (z : k-3=4*n+W.sum) :
    slope (output k W)-slope (output k L)=
      2^(k-3)*(lowScore n (code L)-lowScore n (code W)) := by
  have h := congrArg slope (difference k x y u v)
  rw [slope_const,slope_delta,eval_mul,at_common,eval_add,eval_mul,eval_sub,
    at_linear,at_linear,linear_one,linear_one,show (delta Z).eval 1=0 by simp [delta],
    zero_mul,add_zero,← mul_sub] at h
  apply mul_left_cancel₀ (show (4:ℤ)^(n+1)≠0 by positivity)
  rw [h,z,← mul_assoc ((4:ℤ)^(n+1)),common_scale]
  ring

theorem second_gap (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (z : k-3=4*n+W.sum)
    (e : slope (output k W)=slope (output k L)) :
    curve (output k W)-curve (output k L)=
      2^(k-3)*(halfScore n (code W)-halfScore n (code L)) := by
  have h := difference k x y u v
  have p := linear_same Z ((slope_fold k x y u v).mp e)
  rw [p,sub_self,zero_add,mul_left_comm (common k W.sum n)] at h
  have q := congrArg curve h
  rw [curve_const,curve_delta,eval_mul,at_common,eval_sub,at_cross,at_cross,mul_left_comm (8:ℤ),
    mul_sub (8:ℤ),cross_one x,cross_one y,← mul_sub,twice_half,twice_half] at q
  apply mul_left_cancel₀ (show (4:ℤ)^(n+1)≠0 by positivity)
  rw [q,z,← mul_assoc ((4:ℤ)^(n+1)),common_scale]
  ring

end
end Hex.Honey.Radial