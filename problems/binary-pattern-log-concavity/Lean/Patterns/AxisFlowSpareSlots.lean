import Patterns.AxisFlowSpareResidual

/-!
# The improved separated determinant

The extra ten choices for each retained position contribute an additional five in the linear factor of the center row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem slots (hp : 4 ≤ p) (ha : ApartRows m p) (hb : m.boundary ≤ 1)
    (hk : 4 ≤ k) (hw : k ≤ i+1) (c n : ℕ) :
    -(5*m.z^3*tiles m p c (i+1) n^2) ≤
      56*((k:ℝ)+1)*(m.z+5)^2*det m p c i n := by
  let j := i%2
  let b := i/2
  have hj : j ≤ 1 := by unfold j; omega
  have he : j+2*b=i := by unfold j b; omega
  have hv : j+1+2*b=i+1 := by omega
  have h₁ := ha.descend_many (by omega) c b j n
  have h₂ := residual (b:=b) ha hp hb hj hk (by omega) (c+2*b) (n-b*p)
  have h₃ := center m hp (by omega : 1 ≤ b) c j n
  rw [he] at h₁
  rw [hv] at h₃
  have hz := m.hz
  have ht := ordinary_nn m p (c+2*b) j (n-b*p)
  have hu := pow_le_pow_left₀ (by positivity) h₃ 2
  linarith only [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 56*((k:ℝ)+1)*(m.z+5)^2 by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (m.z^b*(m.z+5))),
    mul_le_mul_of_nonneg_left hu hz]

theorem words (w : Family Z) (hp : 4 ≤ w.a+w.b) (ha : ApartRows w.model (w.a+w.b))
    (hk : 4 ≤ k) (hn : 1 ≤ n) :
    -(5*w.z^3*w.words n k^2) ≤ 56*((k:ℝ)+1)*(w.z+5)^2*
      (w.words n k^2-w.words n (k-1)*w.words n (k+1)) := by
  have hb : w.model.boundary ≤ 1 := by
    cases hx : w.base <;> cases hy : w.start <;> simp [Family.model,hx,hy]
  rw [Dimer.words w n k hn,Dimer.words w n (k-1) hn,Dimer.words w n (k+1) hn]
  have hi := slots (i:=k-1+w.model.rowShift) hp ha hb hk (by omega)
    (legs w) (n-w.offset+1)
  rw [det,show k-1+w.model.rowShift+1=k+w.model.rowShift by omega,
    show k-1+w.model.rowShift+2=k+1+w.model.rowShift by omega] at hi
  exact hi

end Spare

end Patterns.Weighted.AxisFlow
