import TwigMenu
import TwigAwning

/-! Straight or bent reservations can meet every prescribed order through three, including both possibilities at order three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

theorem Permit.retell {R T : Multiset ℕ} (a : Permit g X n R)
    (e : R=T) : Permit g X n T := e ▸ a

theorem Offers.next {d : Bay} (h : Offers d n)
    (p : ∀ L ∈ menu (n+1), Permit d.port d.cells (n+1) ((n+1) ::ₘ ↑L)) :
    Offers d (n+1) := by
  intro i l
  by_cases e : i=n+1
  · subst i
    exact p
  exact h i (by omega)

theorem offers_head (g : Pose) {X : Finset Pt} (d : head g ⊆ X) :
    Offers ⟨g,X⟩ 1 := by
  intro i s L m
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl|rfl
  · simp [menu] at m
  simp [menu] at m
  subst L
  exact Permit.one g d

theorem offers1 (g : Pose) : Offers ⟨g,awning g 0 0 0⟩ 1 :=
  offers_head _ first_part

theorem offers2 (g : Pose) (a b c : ℕ) (h : 1≤a) :
    Offers ⟨g,awning g a b c⟩ 2 := by
  apply (offers_head g first_part).next
  intro L m
  simp [menu] at m
  subst L
  exact awning_permit (a:=a) (b:=b) (c:=c) g h (Nat.zero_le _) (Nat.zero_le _)

theorem offers3 (g : Pose) (b c : ℕ) (h : 1≤b+c) :
    Offers ⟨g,awning g 2 b c⟩ 3 := by
  apply (offers2 g 2 b c (by decide)).next
  intro L m
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · by_cases i : 1≤b
    · exact awning_permit (a:=2) (c:=c) g (show 1≤2 by decide) i (Nat.zero_le _)
    exact awning_permit (a:=2) (b:=b) g (show 1≤2 by decide) (Nat.zero_le _) (show 1≤c by omega)
  exact (awning_permit g (le_refl 2) (Nat.zero_le b) (Nat.zero_le c)).retell
    (by decide +kernel)

end Radial
end Hex.Honey
