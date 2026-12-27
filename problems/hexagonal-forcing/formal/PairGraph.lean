import PairDiff
import GraphPolynomial

/-! The input moments count maximum independent sets of the graph
itself. No normalization or floating point evaluation is required. -/
namespace Hex.Honey.Radial
open Finset Charge Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {L W : List ℕ} {n k d r i j : ℕ} {A B : Finset Pt}
local notation "Z" => (X : ℤ[X])
noncomputable section

theorem reverse_output (k : ℕ) (u : W.sum≤3) :
    output k W.reverse=output k W := by
  have t := factor Z W.reverse (by simpa using u)
  rw [List.length_reverse,List.sum_reverse,line_flip,← factor Z W u] at t
  rw [output,output,mul_left_cancel₀ (show (4:ℤ[X])^W.length≠0 by
    exact pow_ne_zero _ (by norm_num)) t]

theorem readout_eq (k : ℕ) (W : List ℕ) :
    (X^k*series (X:ℕ[X]) W).map (Nat.castRingHom ℤ)=output k W := by
  let f := mapRingHom (Nat.castRingHom ℤ)
  change f (X^k*series X W)=_
  have h : f X=Z := by simp [f]
  rw [map_mul,map_pow,map_series,h,output]

theorem readout_iff (k : ℕ) (W L : List ℕ) :
    readout k W=readout k L ↔ output k W=output k L := by
  rw [← readout_eq,← readout_eq]
  constructor
  · intro e
    have g : X^k*series (X:ℕ[X]) W=X^k*series (X:ℕ[X]) L :=
      Polynomial.ext fun i => congrFun e i
    rw [g]
  intro e
  have g := Polynomial.map_injective _ (show Function.Injective (Nat.castRingHom ℤ) by
    intro x y h
    exact Int.ofNat_inj.mp h) e
  rw [readout,readout,g]

theorem output_of_graph (D : World) (p : frequency D.A=readout k W) :
    forcingSum D.A Z=output k W := by
  have a : forcingSum D.A (X:ℕ[X])=X^k*series X W := by
    ext i
    rw [sum_coeff D,p,readout]
  rw [← readout_eq,← a]
  let f := mapRingHom (Nat.castRingHom ℤ)
  change _=f (forcingSum D.A X)
  rw [map_forcingSum,show f X=Z by simp [f]]

theorem slope_graph (A : Finset Pt) : slope (forcingSum A Z)=costSum A id := by
  simp [slope,forcingSum,costSum,eval_finset_sum,derivative_X_pow]

theorem curve_graph (A : Finset Pt) :
    curve (forcingSum A Z)=costSum A (fun j => j*(j-1)) := by
  simp [curve,forcingSum,costSum,eval_finset_sum,derivative_X_pow,derivative_mul]

end
end Hex.Honey.Radial