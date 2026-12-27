import WidePeriod

/-! The polynomial controlling the order of the spectra. The first
two end differences give the initial data for any length. -/
namespace Hex.Honey.Charge
variable {R : Type} [CommRing R]

def quintic (z : R) := 2*z^5+15*z^4+36*z^3+32*z^2+10*z-7

def strike (z : R) :=
  32*(z-1)*(1+z)^6*quintic z

def endDiff (z : R) (v : Vec R) :=
  16*(z-1)*(1+z)^5*((2*z^3+3*z^2+2*z-1)*v.a+(3*z^3+3*z^2+3*z-1)*v.b)

set_option maxHeartbeats 3000000 in
theorem end_diff (z : R) (v : Vec R) :
    finish (wideStride (stride v z) z) z-finish (stride (wideStride v z) z) z=endDiff z v := by
  simp only [finish,wideStride,stride,endDiff]
  ring

theorem end_zero (z : R) : endDiff z (seed 0 z)=strike z := by
  norm_num [endDiff,seed,strike,quintic]
  ring

set_option maxHeartbeats 3000000 in
theorem end_one (z : R) :
    endDiff z (stride (seed 0 z) z)=traceK z*strike z := by
  norm_num [endDiff,seed,stride,traceK,strike,quintic]
  ring

theorem signed_end (z : R) (l : ℕ) :
    moved (l+1) 0 z-moved l 1 z=endDiff z (after 0 z l) := end_diff _ _

end Hex.Honey.Charge
