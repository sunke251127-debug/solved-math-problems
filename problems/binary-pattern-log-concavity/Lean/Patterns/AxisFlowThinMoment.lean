import Patterns.AxisFlowThinPair

/-!
# The second moment of the reflected range

Keep the centre fixed while summing. After the
last step the range omits only the final power,
which is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_sum (p n : ℕ) (x : ℝ) :
    ∑ j ∈ range n, thinTerm p x j = thinCenter p x*((n:ℝ)+
      (n:ℝ)*(((n:ℝ)+1)*(2*(n:ℝ)+1)/6-(p:ℝ)*((n:ℝ)+1)/2+(p:ℝ)^2/4)*(Real.log x)^2/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,thinTerm]
    push_cast
    ring

theorem thin_mass (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) :
    thinCenter p x*((p:ℝ)-1+(p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)*(Real.log x)^2/24) ≤
      Density.words p x := by
  have hh : ∑ j ∈ range (p-1), thinTerm p x j ≤ ∑ j ∈ range (p-1), x^(j+1) := by
    apply reflection_le
    intro i hi
    have he := mem_range.mp hi
    exact thin_pair hx (by omega)
  have ht : (∑ j ∈ range (p-1), x^(j+1))+x^((p-1)+1)=Density.words p x := by
    rw [← sum_range_succ (f:=fun j => x^(j+1)),Nat.sub_add_cancel hp]
    simpa only [zero_add,pow_zero,one_mul] using words_sum hx hu p 0
  rw [thin_sum,Nat.cast_sub hp,Nat.cast_one] at hh
  linarith only [hh,ht,pow_pos hx ((p-1)+1)]

theorem thin_center_sq (hx : 0 < x) (p : ℕ) : thinCenter p x^2=x^p := by
  rw [thinCenter,sq,← Real.exp_add,show (p:ℝ)/2*Real.log x+(p:ℝ)/2*Real.log x =
    (p:ℝ)*Real.log x by ring,Real.exp_nat_mul,Real.exp_log hx]

end Patterns.Weighted.AxisFlow
