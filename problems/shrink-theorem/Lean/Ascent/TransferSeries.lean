import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix PowerSeries
open scoped Matrix

namespace Ascent.TransferSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- One coefficient equation for each start state and length, with ordinary convolution. -/
def Convolution (T : Matrix ι ι (PowerSeries R)) (P F : ι → PowerSeries R) : Prop :=
  ∀ i n, coeff n (F i) = coeff n (P i) +
    ∑ j, ∑ a ∈ Finset.antidiagonal n, coeff a.1 (T i j) * coeff a.2 (F j)

omit [DecidableEq ι] in
theorem convolution_iff (T : Matrix ι ι (PowerSeries R)) (P F : ι → PowerSeries R) :
    Convolution T P F ↔ F = P + T *ᵥ F := by
  constructor
  · intro h
    funext i
    apply PowerSeries.ext
    intro n
    simpa [Matrix.mulVec,dotProduct,map_sum,PowerSeries.coeff_mul] using h i n
  · intro h i n
    have hh := congrArg (fun v : ι → PowerSeries R => coeff n (v i)) h
    simpa [Matrix.mulVec,dotProduct,map_sum,PowerSeries.coeff_mul] using hh

/-- The determinant of I−T has constant coefficient 1 whenever every transition has
    positive length. This includes every finite truncation in the binary-prefix parameter. -/
theorem constant_det (T : Matrix ι ι (PowerSeries R))
    (hz : ∀ i j, constantCoeff (T i j) = 0) :
    constantCoeff (1 - T).det = 1 := by
  let c : PowerSeries R →+* R := constantCoeff
  have hmap : c.mapMatrix T = 0 := by
    ext i j
    exact hz i j
  change c (1 - T).det = 1
  rw [c.map_det,map_sub,map_one,hmap,sub_zero,Matrix.det_one]

private theorem balance (T : Matrix ι ι (PowerSeries R)) (P F : ι → PowerSeries R)
    (h : Convolution T P F) : (1-T) *ᵥ F = P := by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  exact sub_eq_iff_eq_add.mpr ((convolution_iff T P F).mp h)

theorem solution (T : Matrix ι ι (PowerSeries R)) (P F : ι → PowerSeries R)
    (hz : ∀ i j, constantCoeff (T i j) = 0) (h : Convolution T P F) :
    F = (1-T)⁻¹ *ᵥ P := by
  have hd : IsUnit (1-T).det := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constant_det T hz]; exact isUnit_one)
  rw [← balance T P F h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]

/-- Direct interface for coefficient arrays such as H, g, and their transfer kernels. -/
theorem from_coefficients (t : ι → ι → ℕ → R) (p f : ι → ℕ → R)
    (hz : ∀ i j, t i j 0 = 0)
    (eqn : ∀ i n, f i n = p i n +
      ∑ j, ∑ a ∈ Finset.antidiagonal n, t i j a.1 * f j a.2) :
    (fun i => PowerSeries.mk (f i)) =
      (1 - (Matrix.of fun i j => PowerSeries.mk (t i j)))⁻¹ *ᵥ
        (fun i => PowerSeries.mk (p i)) := by
  apply solution
  · intro i j
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hz i j
  · intro i n
    simpa using eqn i n

/-- A common polynomial denominator, with constant term 1, for every component of
    a polynomial transfer problem. The numerators are the entries of adj(I−T)P. -/
theorem rational_components (T : Matrix ι ι (Polynomial R)) (P : ι → Polynomial R)
    (F : ι → PowerSeries R) (hz : ∀ i j, (T i j).coeff 0 = 0)
    (h : Convolution (Polynomial.coeToPowerSeries.ringHom.mapMatrix T)
      (fun i => (P i : PowerSeries R)) F) :
    ∃ (q : Polynomial R) (p : ι → Polynomial R), q.coeff 0 = 1 ∧
      ∀ i, (q : PowerSeries R) * F i = (p i : PowerSeries R) := by
  let φ : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let U := 1 - T
  have hu : φ.mapMatrix U = 1 - φ.mapMatrix T := by
    change φ.mapMatrix (1-T) = 1 - φ.mapMatrix T
    rw [map_sub,map_one]
  have hz' : ∀ i j, constantCoeff ((φ.mapMatrix T) i j) = 0 := by
    intro i j
    change constantCoeff ((T i j : Polynomial R) : PowerSeries R) = 0
    simpa using hz i j
  have hf : (φ.mapMatrix U) *ᵥ F = φ ∘ P := by
    rw [hu]
    exact balance _ _ _ h
  refine ⟨U.det,U.adjugate *ᵥ P,?_,?_⟩
  · change constantCoeff (φ U.det) = 1
    rw [φ.map_det,hu,constant_det _ hz']
  · intro i
    change φ U.det * F i = φ ((U.adjugate *ᵥ P) i)
    rw [φ.map_det,φ.map_mulVec]
    change ((φ.mapMatrix U).det • F) i = (φ.mapMatrix U.adjugate *ᵥ (φ ∘ P)) i
    rw [φ.map_adjugate, ← hf, Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
      Matrix.one_mulVec]

end Ascent.TransferSeries
