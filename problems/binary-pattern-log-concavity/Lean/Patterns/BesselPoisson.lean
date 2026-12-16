import Patterns.BesselRates

/-! At zero curvature parameter, independent scales are possible.
The tilt test is an equality in every column (Poisson references). -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {x y : ℝ}

private theorem poi_step (x : ℝ) (i : ℕ) :
    law x 0 (i+1) = law x 0 i*x/((i:ℝ)+1) := by simp [law]

theorem poisson_ref (hx : 0 < x) : InfiniteRef (law x 0) := by
  have hp := law_pos hx le_rfl zero_lt_one
  have hr (i : ℕ) : rightRatio (law x 0) i = x/((i:ℝ)+1) := by
    have hh := hp i
    rw [rightRatio,poi_step]
    field_simp
  have hl (i : ℕ) : leftRatio (law x 0) i = (i:ℝ)/x := by
    cases i with
    | zero => simp [leftRatio,prev]
    | succ i => rw [ratio_inverse,hr,inv_div,Nat.cast_succ]
  refine ⟨hp,?_,?_⟩
  · intro i
    simp only [Curved,hr]
    push_cast
    field_simp
    linarith only [hx]
  · intro i
    simp only [Curved,hl]
    push_cast
    exact le_of_eq (by ring)

private theorem point_moment {f : Coeffs} (hf : advance (moment f)=x • f)
    (g : Coeffs) (i : ℕ) : convolve (moment f) g (i+1)=x*convolve f g i := by
  change advance (convolve (moment f) g) i=_
  rw [advance_product (by simp [moment] : moment f 0=0),hf,scale_product]
  rfl

private theorem poi_tilt (x y t : ℝ) (i : ℕ) :
    ((i:ℝ)+1)*poly (law x 0) (law y 0) t (i+1) =
      (x*t+y)*poly (law x 0) (law y 0) t i := by
  let f (j : ℕ) := law x 0 j*t^j
  have hf : advance (moment f)=(x*t) • f := by
    funext j
    simp only [advance,moment,f,poi_step,Pi.smul_apply,smul_eq_mul,Nat.cast_succ,pow_succ]
    field_simp
  have hg : advance (moment (law y 0))=y • law y 0 := by
    funext j
    simp only [advance,moment,poi_step,Pi.smul_apply,smul_eq_mul,Nat.cast_succ]
    field_simp
  have h := congrFun (moment_product f (law y 0)) (i+1)
  rw [Pi.add_apply,Length.comm f (moment _),point_moment hf,point_moment hg,
    Length.comm (law y 0) f,moment,Nat.cast_succ,← add_mul] at h
  exact h

private theorem poi_cross (x y t : ℝ) (i : ℕ) :
    let P := poly (law x 0) (law y 0) t
    ((i:ℝ)+2)*(P i*P (i+2))=((i:ℝ)+1)*P (i+1)^2 := by
  have he := poi_tilt x y t (i+1)
  push_cast at he
  dsimp only
  linarith only [congrArg (fun z => z*poly (law x 0) (law y 0) t i) he,
    congrArg (fun z => z*poly (law x 0) (law y 0) t (i+1)) (poi_tilt x y t i)]

theorem poisson_closed (hx : 0 < x) (hy : 0 < y) : GlobalClosed (law x 0) (law y 0) := by
  have hf := poisson_ref hx
  have hg := poisson_ref hy
  apply (global_closed_iff hf hg).mpr
  intro k t _
  let H := convolve (law x 0) (law y 0)
  have hp : 0 < H (k+1) := positive_conv hf.pos hg.pos _
  have hh : poly (law x 0) (law y 0) 1 = H := by simp [poly,H]
  have hr : ratio H k=((k:ℝ)+1)/(k+2) := by
    have he := poi_cross x y 1 k
    simp only [hh] at he
    rw [ratio,div_eq_div_iff (pow_pos hp 2).ne' (by positivity)]
    linarith only [he]
  rw [hr,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_eq (by linarith only [poi_cross x y t k])

end Patterns.Relative
