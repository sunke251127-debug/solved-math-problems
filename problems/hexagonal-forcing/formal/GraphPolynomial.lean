import Position
import CostMoments
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A generating function defined directly on maximum independent
sets. Its equality to the transfer polynomial holds in any
commutative semiring. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}

open Polynomial
variable {R S : Type} [CommSemiring R] [CommSemiring S]

noncomputable def forcingSum (A : Finset Pt) (z : R) :=
  ∑ I ∈ maxima A, z^priceOf A I

theorem map_forcingSum (A : Finset Pt) (z : R) (f : R →+* S) :
    f (forcingSum A z)=forcingSum A (f z) := by
  simp only [forcingSum,map_sum,map_pow]

theorem sum_one (A : Finset Pt) : forcingSum A (1:ℕ)=(maxima A).card := by
  simp [forcingSum]

theorem sum_coeff (D : World) (j : ℕ) :
    (forcingSum D.A (X : ℕ[X])).coeff j=frequency D.A j := by
  have e : (maxima D.A).filter (fun I => j=priceOf D.A I)=bin D.A j := by
    ext I
    rw [mem_filter,in_maxima,in_bin]
    refine ⟨fun ⟨m,g⟩ => ⟨m,?_⟩,fun ⟨m,h⟩ => ⟨m,(price_unique h).symm⟩⟩
    obtain ⟨f,h,rfl⟩ := D.coding.decode m
    rw [g,price_unique (D.coding.price h)]
    exact D.coding.price h
  simp [forcingSum,finset_sum_coeff,coeff_X_pow,sum_boole,frequency,e]

theorem sum_at_pattern (p : 0<n) (a : JointOptimal A (4*n+4)) (h : j≤n/2)
    (w : frequency A=pattern n j) (z : R) :
    forcingSum A z=z^(4*n+4)*Charge.moved (n-1-j) j z := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  have x : forcingSum A (X : ℕ[X])=X^(4*n+4)*Charge.moved (n-1-j) j X := by
    ext k
    rw [show (forcingSum A (X : ℕ[X])).coeff k=frequency A k from sum_coeff D k,w,
      pattern,recordAt,height,show n-1-j+1+j=n by omega]
  let F := eval₂RingHom (Nat.castRingHom R) z
  have e := congrArg F x
  have y : F X=z := by simp [F]
  rw [map_forcingSum,map_mul,map_pow,map_moved,y] at e
  exact e

end Hex.Honey
