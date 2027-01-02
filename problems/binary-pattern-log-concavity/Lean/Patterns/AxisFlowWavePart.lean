import Patterns.AxisFlowWaveSplit

/-!
# Coordinates of a single root contribution

Use one common factor evaluated one score to
the left. This removes the need for a reciprocal
of the moving root or a boundary amplitude.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

inductive WavePart
  | mid | curv | skew

def WavePart.read : WavePart → ArcTriple → ℝ
  | .mid, f => f.mid
  | .curv, f => f.curv
  | .skew, f => f.skew

def WavePart.blend : WavePart → ℝ → ℂ → ℂ → ℂ → ℂ
  | .mid, _, _, M, _ => M
  | .curv, t, L, M, R => (t:ℂ)^2*(M-(L+R)/2)
  | .skew, t, L, _, R => (t:ℂ)*(R-L)/2

def WavePart.form : WavePart → ℝ → ℂ → ℂ → ℂ → ℂ
  | .mid, _, Y, H, _ => Y*H
  | .curv, t, Y, H, J => -(t:ℂ)^2/2*((Y-1)^2*H+(Y^2-1)*J)
  | .skew, t, Y, H, J => (t:ℂ)/2*((Y^2-1)*H+(Y^2+1)*J)

theorem WavePart.factor (w : WavePart) (t : ℝ) (U Y H J : ℂ) :
    w.blend t (U*(H-J)) (U*Y*H) (U*Y^2*(H+J)) =
      U*w.form t Y H J := by
  cases w <;> simp only [blend,form] <;> ring

def WavePart.combine (w : WavePart) (c : Center) (a t : ℝ) (f : ℕ → ℂ) :=
  w.blend t ((a:ℂ)*f (c.k-1)) (f c.k) (f (c.k+1)/(a:ℂ))

theorem WavePart.linear (w : WavePart) (c : Center) (a t : ℝ)
    {f g l : ℕ → ℂ} (he : ∀ i, D*f i = g i-l i) :
    D*w.combine c a t f = w.combine c a t g-w.combine c a t l := by
  have hl := he (c.k-1)
  have hm := he c.k
  have hr := he (c.k+1)
  cases w <;> simp only [combine,blend,sub_eq_iff_eq_add.mp hl.symm,
    sub_eq_iff_eq_add.mp hm.symm,sub_eq_iff_eq_add.mp hr.symm] <;> ring

end Patterns.Weighted.AxisFlow
