import TwigGrow

/-! Reserve an upper envelope at a socket. Extend it by compatible child envelopes and retain the exact subtree histogram. -/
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

def Permit (g : Pose) (X : Finset Pt) (i : ℕ) (R : Multiset ℕ) :=
  ∃ e : Limb, Grown e ∧ e.port=g ∧ e.cells ⊆ X ∧ e.nodes=i ∧ e.sizes=R

theorem Permit.nil (g : Pose) (X : Finset Pt) : Permit g X 0 0 :=
  ⟨leafSlot g,vacant_slot g,rfl,empty_subset _,rfl,rfl⟩

theorem Permit.step {R S T : Multiset ℕ} (s : Space g X Y Z)
    (v : Permit (attach g g0) X a R)
    (u : Permit (attach g g1) Y b S)
    (t : Permit (attach g g2) Z c T) :
    Permit g (packCells (head g) X Y Z) (1+a+b+c)
      ((1+a+b+c) ::ₘ (R+(S+T))) := by
  obtain ⟨e,he,r,d,rfl,rfl⟩ := v
  obtain ⟨f,hf,p,i,rfl,rfl⟩ := u
  obtain ⟨w,hw,q,j,rfl,rfl⟩ := t
  have h : Crown g e f w := ⟨r,p,q,s.smaller d i j⟩
  exact ⟨_,h.grow he hf hw,rfl,
    union_subset_union (union_subset_union (union_subset_union (Subset.refl _) d) i) j,rfl,rfl⟩

theorem Permit.one (g : Pose) {X : Finset Pt} (h : head g ⊆ X) :
    Permit g X 1 {1} := by
  have w : Space g ∅ ∅ ∅ := by
    constructor <;> intro _ _ y m <;> exact False.elim (notMem_empty y m)
  have v := Permit.step w (Permit.nil _ _) (Permit.nil _ _) (Permit.nil _ _)
  simp only [packCells,union_empty,add_zero] at v
  obtain ⟨e,u,p,d,l,f⟩ := v
  exact ⟨e,u,p,d.trans h,l,f⟩

theorem Permit.enlarge {R : Multiset ℕ} (v : Permit g X a R) (d : X ⊆ Y) :
    Permit g Y a R := by
  obtain ⟨e,u,p,m,l,f⟩ := v
  exact ⟨e,u,p,m.trans d,l,f⟩

end Radial
end Hex.Honey
