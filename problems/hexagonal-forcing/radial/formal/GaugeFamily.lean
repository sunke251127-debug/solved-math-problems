import GaugeStep

/-! Construct a common family of tables indexed by a single omitted proper size. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}

def reserve (x y z : ℕ) := fixedPaths x y z+(pathSizes (x+z-1)+{1})

def omission (x y z i : ℕ) := (reserve x y z).erase i

def caseTable (n x y z i : ℕ) := sheet (cells n) x y z (omission x y z i)

theorem omission_of (e : R+{i}=reserve x y z) : omission x y z i=R := by
  rw [omission,← e,add_comm,← cons_plus,Multiset.erase_cons_head]

theorem has_omission (p : Shores.Five.Valid x y z) (t : n=total x y z)
    (b : 1≤i) (q : i<x+z) :
    ∃ R : Multiset ℕ, R+{i}=reserve x y z ∧
      AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z) (sheet (cells n) x y z R) := by
  by_cases e : i=x+z-1
  · subst i
    have s := p
    unfold Shores.Five.Valid at s
    have v : 1≤n := by rw [t];unfold total;omega
    refine ⟨fixedPaths x y z+(pathSizes (x+z-1-1)+{1}),?_,?_⟩
    · rw [reserve,path_last (x+z-1) b]
      ac_rfl
    rw [← two_ends]
    exact choice_present p (by omega) (congrArg degree t) (Shores.Five.area v).symm
  obtain ⟨R,l,h⟩ := drop_size b (show i<x+z-1 by omega)
  refine ⟨fixedPaths x y z+R,?_,?_⟩
  · rw [reserve,add_assoc,h]
  have z := common_combs p t (Train.straight _ _) (Train.straight _ _)
    (Train.straight _ _) (Train.straight _ _) l
  unfold fixedPaths
  simp only [add_assoc]
  exact z

theorem omission_pool (p : Shores.Five.Valid x y z) (b : 1≤i) (q : i<x+z) :
    omission x y z i+{i}=reserve x y z := by
  obtain ⟨R,e,_⟩ := has_omission p rfl b q
  rw [omission_of e,e]

theorem omitted (p : Shores.Five.Valid x y z) (t : n=total x y z)
    (b : 1≤i) (q : i<x+z) :
    caseTable n x y z i ∈ fiber n (Shores.Five.trace (cells n) x y z) := by
  obtain ⟨R,e,v⟩ := has_omission p t b q
  rw [caseTable,omission_of e]
  exact fiber_in.mpr v

end Forests
end Hex.Honey
