import Patterns.ConvSum

/-! Calculus of coefficient rows indexed by positive length. The moment
operator multiplies the coefficient of length n by n. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

abbrev Coeffs := ℕ → ℝ

def moment (f : Coeffs) (i : ℕ) := (i:ℝ) * f i

theorem comm (f g : Coeffs) : f ⊛ g = g ⊛ f := by
  funext n
  unfold convolve
  rw [← sum_range_reflect (fun i => f i * g (n-i))]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega,show n-(n-i)=i by omega,mul_comm]

private theorem width (f : ℕ → ℝ) (n a : ℕ) (h : a ≤ n) :
    (∑ j ∈ range (n-a+1), f j) =
      ∑ j ∈ range (n+1), if a+j ≤ n then f j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

theorem assoc (f g h : Coeffs) : (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) := by
  rw [comm (f ⊛ g) h, comm g h]
  funext n
  simp only [convolve,mul_sum]
  have split (a b c : Coeffs) :
      (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), a i * (b j * c (n-i-j))) =
        ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
          if i+j ≤ n then a i * (b j * c (n-i-j)) else 0 := by
    refine sum_congr rfl fun i hi => width _ n i (by have := mem_range.mp hi; omega)
  rw [split,split,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.sub_sub,Nat.sub_sub,add_comm j i]
  split <;> ring

theorem swap (f g h : Coeffs) : f ⊛ g ⊛ h = g ⊛ f ⊛ h := by
  rw [← assoc,comm f g,assoc]

theorem moment_product (f g : Coeffs) :
    moment (f ⊛ g) = moment f ⊛ g + f ⊛ moment g := by
  funext n
  simp only [moment,convolve,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.cast_sub (by have := mem_range.mp hi; omega : i ≤ n)]
  ring

theorem add_left (f g h : Coeffs) :
    (f+g) ⊛ h = f ⊛ h + g ⊛ h := by
  funext n
  simp [convolve,add_mul,sum_add_distrib]

theorem add_right (f g h : Coeffs) :
    f ⊛ (g+h) = f ⊛ g + f ⊛ h := by
  rw [comm,add_left,comm g f,comm h f]

end Patterns.Length
