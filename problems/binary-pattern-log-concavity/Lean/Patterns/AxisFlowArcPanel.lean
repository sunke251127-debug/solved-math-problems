import Patterns.AxisFlowArcShift

/-!
# Three observables with one common denominator

Keep a geometric scale along the score axis.
The displacement and the derivative can be
centered before the circle integrals are taken.
All parameters are real.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

structure ArcPanel where
  dir : ArcSide
  radius : ℝ
  scale : ℝ
  amplify : ℝ
  lengthMark : ℝ
  offsetMark : ℝ
  scoreMark : ℝ
  adjust : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < 1
  scale_pos : 0 < scale
  amplify_pos : 0 < amplify

variable (A : ArcPanel)

def ArcPanel.reading (c : Center) (z : ℝ) (i : ℕ) (F : ℂ → ℂ) :=
  (A.scale^c.k/A.scale^i) *
    (arcScan A.radius c.n F / arcScan A.radius c.n (arcWords c c.k z)).re

def ArcPanel.val (c : Center) (z : ℝ) (i : ℕ) :=
  (A.scale^c.k/A.scale^i) * (c.row z i / c.row z c.k)

def ArcPanel.delta (c : Center) (z : ℝ) (i : ℕ) :=
  A.amplify*(A.dir.factor A.radius*lengthRatio c (A.dir.index c.n) i z-1)

def ArcPanel.change (c : Center) (z : ℝ) (i : ℕ) :=
  A.val c z i*A.delta c z i

def ArcPanel.response (c : Center) (z : ℝ) (i : ℕ) :=
  A.val c z i*(mean c i z-A.offsetMark-A.scoreMark*i+A.adjust*A.delta c z i)

def ArcPanel.diffWave (c : Center) (z : ℝ) (i : ℕ) (X : ℂ) :=
  (A.amplify:ℂ)*(arcMove A.dir A.radius c i z X-arcWords c i z X)

def ArcPanel.rateWave (c : Center) (z : ℝ) (i : ℕ) (X : ℂ) :=
  arcWordsMark c i z A.lengthMark X -
    (↑(A.lengthMark*c.n+A.offsetMark+A.scoreMark*i):ℂ)*arcWords c i z X +
    (A.adjust:ℂ)*A.diffWave c z i X

theorem ArcPanel.center (hi : 0 < c.row z c.k) : A.val c z c.k = 1 := by
  rw [ArcPanel.val,div_self (pow_pos A.scale_pos _).ne',div_self hi.ne',one_mul]

theorem ArcPanel.product (c : Center) (z : ℝ) :
    A.val c z (c.k-1)*A.val c z (c.k+1) =
      c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 := by
  have hk := c.hk
  have hh : (A.scale^c.k/A.scale^(c.k-1))*(A.scale^c.k/A.scale^(c.k+1)) = 1 := by
    rw [div_mul_div_comm,← pow_add,← pow_add,show c.k-1+(c.k+1)=c.k+c.k by omega,
      div_self (pow_pos A.scale_pos _).ne']
  rw [ArcPanel.val,ArcPanel.val,mul_mul_mul_comm,hh,one_mul,div_mul_div_comm,← sq]

end Patterns.Weighted.AxisFlow
