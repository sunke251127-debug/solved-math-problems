import Patterns.GridPass

/-!
# Checking a chart only from width five

On a two-variable strip the surplus width is the sum
of the two coordinates. Shift the first by two and
handle its two exceptional values with lines.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

def strip (h d : ℕ) (F : ℕ → ℕ → ℤ) (q s : ℕ) :=
  let f := fun x y => F (width h q s x y) (time h q s x y)
  if s=0 then
    if h=q then signs d d (fun a b => f a (2+b))
    else signs d d (fun a b => f (2+a) b) &&
      line d (sample (fun b => f 0 (2+b)) (d+1)) &&
      line d (sample (fun b => f 1 (1+b)) (d+1))
  else line d (sample (fun a => f (2+a) 0) (d+1))

theorem diagonal_region {f : ℕ → ℕ → ℤ}
    (hd : ∀ {x y : ℕ → ℕ}, Affine x → Affine y → Degree d (fun n => f (x n) (y n)))
    (hh : signs d d (fun a b => f (2+a) b)=true)
    (ha : line d (sample (fun b => f 0 (2+b)) (d+1))=true)
    (hb : line d (sample (fun b => f 1 (1+b)) (d+1))=true)
    (hl : 2 ≤ i+j) : 0 ≤ f i j := by
  have C (k : ℕ) : Affine (fun _ => k) := ⟨0,k,by simp⟩
  have A (k : ℕ) : Affine (fun n => k+n) := ⟨1,k,fun n => by ring⟩
  rcases le_or_gt 2 i with hi|hi
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    have he : Degree₂ d d (fun a b => f (2+a) b) :=
      ⟨fun b => hd (A 2) (C b),fun a => hd (C (2+a)) ⟨1,0,by simp⟩⟩
    exact signs_nonneg he hh a j
  rcases (show i=0 ∨ i=1 by omega) with h|h <;> subst i
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    exact line_nonneg (hd (C 0) (A 2)) ha b
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
  exact line_nonneg (hd (C 1) (A 1)) hb b

end LagGrid

end Patterns.Weighted.AxisFlow
