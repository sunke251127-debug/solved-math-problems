import Patterns.AxisFlowWaveLine

/-!
# The slot term and the bounded boundary correction

At each root the coefficient of the score
difference is the same rate difference used
on the real radius. The orientation leaves at
most two extra geometric factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveExtra (c : Center) := (degreeShift c:ℝ)+1-rowShift c

theorem wave_extra (c : Center) : 0 ≤ waveExtra c ∧ waveExtra c ≤ 2 := by
  cases hb : c.base <;> cases hs : c.start <;>
    norm_num [waveExtra,degreeShift,rowShift,hb,hs]

def waveOffset (d : ArcSide) (c : Center) (z x : ℝ) (X D : ℂ) :=
  waveMain d c z x X D+(waveExtra c:ℂ)*saddleTilt c.p x*waveDelta x X

theorem wave_affine (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X D : ℂ) :
    waveSignal d c z x i X+(↑(i+rowShift c:ℕ):ℂ)*(waveJ c.p x X/D) =
      waveOffset d c z x X D+((i:ℂ)-c.k)*waveLine c.p x X D := by
  unfold waveOffset waveMain waveExtra waveSignal waveLine slotsAt
  push_cast
  ring

def waveAmp (d : ArcSide) (c : Center) (z x : ℝ) (X D A : ℂ) :=
  waveOffset d c z x X D*(A+boundary c) +
    (waveEdge c z x:ℂ)*(A-Density.root c.p z x) +
    waveJ c.p x X/D*(A-arcStep c.p X/D*(A+boundary c))

def waveCoefAt (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X D A : ℂ) :=
  waveAmp d c z x X D A+((i:ℂ)-c.k)*waveLine c.p x X D*(A+boundary c)

theorem wave_coef_eq (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X D A : ℂ) :
    waveCoeff (arcStep c.p X) D A (boundary c) (Density.root c.p z x) (waveEdge c z x)
        (waveJ c.p x X) (waveSignal d c z x i X) (i+rowShift c) =
      waveCoefAt d c z x i X D A := by
  rw [waveCoeff,wave_affine,waveCoefAt,waveAmp]
  ring

end Patterns.Weighted.AxisFlow
