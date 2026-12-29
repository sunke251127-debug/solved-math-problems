import PairMaps
import PairFactor
import WordMass
import Mathlib.Algebra.Polynomial.Derivative

/-! Polynomial derivatives over the integers. Factoring out the
common constant and one or two copies of 1-X² avoids division. -/
namespace Hex.Honey.Radial
open Finset Charge Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {L W : List ℕ} {n k d r i j : ℕ} {A B : Finset Pt}
local notation "Z" => (X : ℤ[X])
noncomputable section

def output (k : ℕ) (W : List ℕ) := Z^k*series Z W
def common (k r n : ℕ) := Z^k*2^r*(1+Z)^(n+1)
def slope (P : ℤ[X]) := (derivative P).eval 1
def curve (P : ℤ[X]) := (derivative (derivative P)).eval 1

theorem difference (k : ℕ) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) :
    4^(n+1)*(output k W-output k L)=delta Z*(common k W.sum n*
      (linearTerm n Z W-linearTerm n Z L+delta Z*(crossTerm n Z W-crossTerm n Z L))) := by
  have a := factor Z W u
  have b := factor Z L (by omega)
  rw [x,expansion _ x] at a
  rw [y,expansion _ y,← v] at b
  rw [output,output,common]
  linear_combination Z^k*a-Z^k*b

theorem at_common (k r n : ℕ) : (common k r n).eval 1=2^r*2^(n+1) := by
  norm_num [common]

theorem at_linear (n : ℕ) (W : List ℕ) :
    (linearTerm n Z W).eval 1=linearTerm n (1:ℤ) W := by
  simpa using map_linear (evalRingHom (1:ℤ)) n Z W

theorem at_cross (n : ℕ) (W : List ℕ) :
    (crossTerm n Z W).eval 1=crossTerm n (1:ℤ) W := by
  simpa using map_cross (evalRingHom (1:ℤ)) n Z W

theorem slope_const (P Q : ℤ[X]) (n : ℕ) :
    slope (4^n*(P-Q))=4^n*(slope P-slope Q) := by
  rw [show (4:ℤ[X])^n=C ((4:ℤ)^n) by simp]
  simp only [slope,derivative_mul,derivative_C,zero_mul,zero_add,map_sub,eval_mul,eval_C,eval_sub]

theorem curve_const (P Q : ℤ[X]) (n : ℕ) :
    curve (4^n*(P-Q))=4^n*(curve P-curve Q) := by
  rw [show (4:ℤ[X])^n=C ((4:ℤ)^n) by simp]
  simp only [curve,derivative_mul,derivative_C,zero_mul,zero_add,map_sub,eval_mul,eval_C,eval_sub]

theorem slope_delta (P : ℤ[X]) : slope (delta Z*P)= -2*P.eval 1 := by
  norm_num [slope,delta,derivative_mul,derivative_X_pow]

theorem curve_delta (P : ℤ[X]) : curve (delta Z*(delta Z*P))=8*P.eval 1 := by
  norm_num [curve,delta,derivative_mul,derivative_X_pow]
  ring

end
end Hex.Honey.Radial