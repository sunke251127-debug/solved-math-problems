import Patterns.AxisFlowWaveAffine
import Patterns.AxisFlowWaveAt

/-!
# Three waves from the same two roots

In each mode use the same free weight and
geometric progression. Only the two coefficients
of the affine factor change.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

inductive WaveMode
  | count | move | rate

def WaveMode.input (m : WaveMode) (a : ArcPanel) (c : Center) (z : ℝ) : ℕ → ℂ → ℂ :=
  match m with
  | .count => fun i => arcWords c i z
  | .move => a.diffWave c z
  | .rate => a.rateWave c z

def waveMove (d : ArcSide) (c : Center) (x : ℝ) (X : ℂ) :=
  (↑((c.p:ℝ)*saddleScale c):ℂ)*(d.phase x X-1)

def WaveMode.level (m : WaveMode) (d : ArcSide) (c : Center) (z x : ℝ) (X D A : ℂ) : ℂ :=
  match m with
  | .count => A+boundary c
  | .move => waveMove d c x X*(A+boundary c)
  | .rate => waveAmp d c z x X D A

def WaveMode.step (m : WaveMode) (c : Center) (x : ℝ) (X D A : ℂ) : ℂ :=
  match m with
  | .count => 0
  | .move => 0
  | .rate => waveLine c.p x X D*(A+boundary c)

def wavePower (c : Center) (i : ℕ) (X A : ℂ) :=
  arcFree (i+degreeShift c) (offset c) X*A^(i+rowShift c)

def waveTerm (c : Center) (X A H J : ℂ) (i : ℕ) :=
  wavePower c i X A*(H+((i:ℂ)-c.k)*J)

def WaveMode.term (m : WaveMode) (d : ArcSide) (c : Center) (z x : ℝ)
    (X D A : ℂ) (i : ℕ) :=
  waveTerm c X A (m.level d c z x X D A) (m.step c x X D A) i

theorem SaddlePoint.move_wave (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) (X : ℂ) :
    (h.panel d).diffWave c z i X = waveMove d c x X*arcWords c i z X := by
  simp only [ArcPanel.diffWave,arcMove,panel,waveMove]
  ring

end Patterns.Weighted.AxisFlow
