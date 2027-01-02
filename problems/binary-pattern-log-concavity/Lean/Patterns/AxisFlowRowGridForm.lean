import Patterns.GridPass

/-!
# Integer form of the two-length test

At indices i+1 and j+1 the two delayed moments need
just the entries at i and j. Symmetrize in the two
corners to keep every mixed product of a convolution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

def curve (p h s : ℕ) (u v : Corner) (i j : ℕ) : ℤ :=
  let f := Grid.value h h u p
  let g := Grid.value h h v p
  let x := Grid.value h (h+1) u p
  let y := Grid.value h (h+1) v p
  2*(s:ℤ)*((f (i+1)*y (j+1)+g (i+1)*x (j+1))-
    (f (j+1)*y (i+1)+g (j+1)*x (i+1)))-
    ((j:ℤ)-i-1)*(f (i+1)*g j+g (i+1)*f j)-
    ((j:ℤ)-i+1)*(f i*g (j+1)+g i*f (j+1))

def cut (p h : ℕ) := h*p+1

theorem curve_symm (p h s : ℕ) (u v : Corner) (i j : ℕ) :
    curve p h s u v i j=curve p h s v u i j := by unfold curve; ring

theorem constant_line (p h i : ℕ) : Line h (fun _ => p) (fun _ => i) := by
  refine ⟨⟨0,i,by simp⟩,?_⟩
  intro k _ d _
  by_cases hh : i+d ≤ k*p
  · exact Or.inl (fun _ => hh)
  exact Or.inr ⟨0,i+d-(k*p+1),fun _ => by simp only [zero_mul,zero_add]; omega⟩

theorem final_line {f : ℕ → ℕ} (ha : Affine f) (hl : ∀ n, cut p h ≤ f n) :
    Line h (fun _ => p) f := by
  refine ⟨ha,?_⟩
  obtain ⟨a,b,he⟩ := ha
  have hh := hl 0
  rw [cut,he,mul_zero,zero_add] at hh
  intro k hk d _
  have hu := Nat.mul_le_mul_right p hk
  refine Or.inr ⟨a,b+d-(k*p+1),?_⟩
  intro n
  rw [he]
  change a*n+b+d=k*p+1+(a*n+(b+d-(k*p+1)))
  omega

end RowGrid

end Patterns.Weighted.AxisFlow
