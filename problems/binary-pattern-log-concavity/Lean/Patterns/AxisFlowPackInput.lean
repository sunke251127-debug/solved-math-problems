import Patterns.AxisFlowPackCertified

/-!
# Homogeneous form of the compact determinant

The two linear forms U and Y give the geometric mean Y / U.
D, H and I stand for (U + Y)^p, Y^p and Y^(p-2). The
integer 4751200 is four times the upper bound 1187800.
Both coefficient subtractions below are natural subtractions
of one from a strictly positive integer.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

def build {T : Type} [Add T] [Sub T] [Mul T] (f : ℕ → T) (p : ℕ)
    (U Y D H I : T) : Cubic T :=
  let W := D-H
  let K := f 4751200*I*(U*U)*D
  let E := (f (512*(p+2)^2-1)*U+f (2048*(p+1)-1)*Y)*U
  let G := f (2*p)*U*D-(f (p+2)*U+f 2*Y)*W
  let N := f (2048*p*p)*(U*U)*D
  cubic (f 2) W K (E*(W*W)+f 512*(G*G)) (E*K) (N*(W*W)) (N*K)

def chart (p a b c d : ℕ) : Cubic Pair :=
  build num p (affine b d 1) (affine a c 1)
    (affine (a+b) (c+d) p) (affine a c p) (affine a c (p-2))

def form (p : ℕ) (u y : ℝ) : Cubic ℝ :=
  build (fun j => (j:ℝ)) p u y ((u+y)^p) (y^p) (y^(p-2))

def test (p a b c d w : ℕ) : Bool :=
  certify w (6*p+5) (chart p a b c d)

end Packed
end Patterns.Weighted.AxisFlow
