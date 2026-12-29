import Patterns.AxisFlowPivotFivePoly

/-!
# Comparing the forward and reverse ratios at long lengths

Once twice the residual length plus one reaches five times the
unused slot count, the forward ratio is below the existing reverse
bound. A translation of three nonnegative variables verifies this
claim without estimates of any box counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

set_option maxHeartbeats 1000000 in
theorem endpoint_long (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    let Q := 1+2*A
    let H := B+1
    let S := Q+2*H-1+C
    let T := 5*A+2+D
    Q*(Q+1)*(T+3*H)*(T+3*H+1)*(3*S+6) ≤
      (Q+H)*(Q+1+2*H)*(T+1)*(T+2)*(3*S+5) := by
  dsimp only
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem long_ratio (hq : 1 ≤ q) (hd : 1 ≤ d) (hs : q+2*d ≤ s+1)
    (ht : 5*q ≤ 2*t+1) :
    fiveAhead s q t d ≤ fiveRatio q d := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₃ : (q:ℝ)+2*d ≤ s+1 := by exact_mod_cast hs
  have h₄ : 5*(q:ℝ) ≤ 2*t+1 := by exact_mod_cast ht
  have hq' : 0 < q := by omega
  let A := ((q:ℝ)-1)/2
  have h := endpoint_long (show 0 ≤ A by unfold A; linarith only [h₁])
    (sub_nonneg.mpr h₂) (show 0 ≤ (s:ℝ)-((q:ℝ)+2*d-1) by linarith only [h₃])
    (show 0 ≤ (t:ℝ)-(5*A+2) by unfold A; linarith only [h₄])
  dsimp only at h
  rw [show 1+2*A=(q:ℝ) by unfold A; ring,sub_add_cancel,
    show (q:ℝ)+2*d-1+((s:ℝ)-(q+2*d-1))=s by ring,
    show 5*A+2+((t:ℝ)-(5*A+2))=t by ring] at h
  rw [fiveAhead,fiveLead,fivePace,fiveRatio]
  field_simp
  linarith only [h]

end FiveMoment

end Patterns.Weighted.AxisFlow
