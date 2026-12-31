import HearthMatch

/-! Invert a single triple. The two possibilities are disjoint, and the 22-residue part cannot be exchanged with a positive multiple of 35. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five.Hearth
open World Delta
variable {D E : World} {k h x y z n m u v w a b q : ℕ} {X Y : Multiset ℕ}

theorem short_inj (l : x+y<n) (r : u+v<n) :
    short (cells n) x y=short (cells n) u v ↔ x=u ∧ y=v := by
  constructor
  · intro e
    have s : 22+35*(x+y) ∈ short (cells n) u v := by rw [← e];simp [short]
    have p : cells n-(22+35*x) ∈ short (cells n) u v := by rw [← e];simp [short]
    simp [short,cells] at s p
    omega
  rintro ⟨rfl,rfl⟩
  rfl

theorem short_disjoint (r : u+v<n) :
    short (cells n) x y≠face (cells n) u v := by
  intro e
  have s : 22+35*(x+y) ∈ face (cells n) u v := by rw [← e];simp [short]
  simp [face,cells] at s
  omega

theorem face_inj (l : x+y<n) (r : u+v<n) :
    face (cells n) x y=face (cells n) u v ↔
      (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  constructor
  · intro e
    have s : 35*(x+y) ∈ face (cells n) u v := by rw [← e];simp [face]
    have p : cells n-35*x ∈ face (cells n) u v := by rw [← e];simp [face]
    simp [face,cells] at s p
    omega
  rintro (⟨a,b⟩|⟨a,b⟩)
  · rw [a,b]
  subst u v
  rw [face,face,Nat.add_comm x y]
  exact congrArg (Multiset.cons _) (Multiset.pair_comm _ _)

theorem ordered_face (p : x≤y) (r : u≤v) (l : x+y<n) (f : u+v<n) :
    face (cells n) x y=face (cells n) u v ↔ x=u ∧ y=v := by
  rw [face_inj l f]
  omega

theorem count_few (p : Few n x y u v) (g : x+y=u) :
    1≤u ∧ 2*u+2≤n ∧ x<u ∧ y=u-x ∧ v=n-1-2*u := by
  unfold Few at p
  omega

theorem place_few (e : x<u) (l : 2*u+2≤n) :
    Few n x (u-x) u (n-1-2*u) ∧ x+(u-x)=u := by
  unfold Few
  omega

end Shores.Five.Hearth
end Hex.Honey
