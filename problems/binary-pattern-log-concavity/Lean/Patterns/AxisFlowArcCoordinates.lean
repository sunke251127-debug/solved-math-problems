import Patterns.AxisFlowArcSlope

/-!
# Stable coordinates for neighboring scores

Use a central value and two scaled differences.
The symmetric bilinear form contains neither a
subtraction of two nearly unit products nor a
positive power of the scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

structure ArcTriple where
  mid : ℝ
  curv : ℝ
  skew : ℝ

def arcTriple (k : ℕ) (x : ℝ) (f : ℕ → ℝ) : ArcTriple :=
  ⟨f k,x^2*(f k-(f (k-1)+f (k+1))/2),x*(f (k+1)-f (k-1))/2⟩

def ArcTriple.pair (u v : ArcTriple) (x : ℝ) :=
  u.curv*v.mid + v.curv*u.mid - u.curv*v.curv/x^2 + u.skew*v.skew

def arcBilinear (k : ℕ) (x : ℝ) (f g : ℕ → ℝ) :=
  (arcTriple k x f).pair (arcTriple k x g) x

theorem arc_bilinear (hx : 0 < x) (k : ℕ) (f g : ℕ → ℝ) :
    arcBilinear k x f g =
      x^2*(f k*g k-(f (k-1)*g (k+1)+g (k-1)*f (k+1))/2) := by
  simp only [arcBilinear,ArcTriple.pair,arcTriple]
  field_simp
  <;> ring

theorem arc_diagonal (hx : 0 < x) (k : ℕ) (f : ℕ → ℝ) :
    arcBilinear k x f f = x^2*(f k^2-f (k-1)*f (k+1)) := by
  rw [arc_bilinear hx]
  ring

theorem arc_linear_pair (hx : 0 < x) (hf : f k=1) (g : ℕ → ℝ) :
    x^2*arcLinear k f g =
      2*(g k*arcBilinear k x f f-arcBilinear k x f g) := by
  rw [arc_diagonal hx,arc_bilinear hx,hf,arcLinear]
  ring

theorem arc_remainder_pair (hx : 0 < x) (hf : f k=1) (g : ℕ → ℝ) :
    x^2*arcRemainder k f g =
      arcBilinear k x g g-g k^2*arcBilinear k x f f := by
  rw [arc_diagonal hx,arc_diagonal hx,hf,arcRemainder]
  ring

end Patterns.Weighted.AxisFlow
