import Patterns.PeakCertificate

/-!
# Checking a row by exact arithmetic

The three literals supplied to `peak_point` give the coordinates A, B
and the multiplier m. The goal supplies the integer p and lower bound c.
All estimates at the trial radius, including both residuals, are checked
by the ordinary rational normalization tactic.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

macro "peak_point " u:term:max ", " v:term:max ", " w:term:max : tactic =>
  `(tactic| (
    refine certify (A := $u) (B := $v) (m := $w)
      (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · norm_num [edge]
    · norm_num [edge]
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        norm_num [abs_le,extra,tailGap,tailY,tailA,coefY,coefA,coefMix,
          cross,coeff,gain,linearY,linearA,logY,logA,baseY,baseA,trial]
    · norm_num [result,price,factor,trial,height,extra,baseGap,tailGap]))

end Patterns.Density.Peak
