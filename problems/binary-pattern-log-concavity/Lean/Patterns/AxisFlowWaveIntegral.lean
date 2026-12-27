import Patterns.AxisFlowWaveBlend

/-!
# All nine quantities on one circle

Each quantity is the real part of a normalized
coefficient integral. The three rows of the
calculation use the original count, a first
difference of lengths and the marked wave.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def WaveMode.data (m : WaveMode) (a : ArcPanel) (c : Center) (z t : ℝ) :=
  match m with
  | .count => a.basic c z t
  | .move => a.shifted c z t
  | .rate => a.marked c z t

def WavePart.integrand (w : WavePart) (m : WaveMode) (a : ArcPanel)
    (c : Center) (z : ℝ) (X : ℂ) :=
  w.combine c a.scale (saddleScale c) (fun i => m.input a c z i X)

theorem WavePart.collect (w : WavePart) (a : ArcPanel) (c : Center) (z t : ℝ)
    (F : ℕ → ℂ → ℂ) :
    w.read (a.collect c z t F) =
      a.extract c z (fun X => w.combine c a.scale t (fun i => F i X)) := by
  cases w with
  | mid => rfl
  | curv =>
    simp only [ArcPanel.collect,read,combine,blend]
    apply congrArg (a.extract c z)
    funext X
    unfold arcBlend
    push_cast
    ring
  | skew =>
    simp only [ArcPanel.collect,read,combine,blend]
    apply congrArg (a.extract c z)
    funext X
    unfold arcBlend
    push_cast
    ring

theorem WavePart.integral (w : WavePart) (m : WaveMode) (a : ArcPanel)
    (c : Center) (z : ℝ) :
    w.read (m.data a c z (saddleScale c)) =
      a.extract c z (w.integrand m a c z) := by
  have he := w.collect a c z (saddleScale c) (m.input a c z)
  cases m <;> exact he

end Patterns.Weighted.AxisFlow
