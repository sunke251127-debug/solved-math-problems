import TwigAdd

/-! Induction principle for embedded trees with any number of 35-cell pieces, straight or branched. -/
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

theorem Crown.grow (h : Crown g e f w) (x : Grown e) (y : Grown f) (z : Grown w) :
    Grown (bud g e f w) := by
  refine ⟨h.pipe x.pipe y.pipe z.pipe,?_,?_⟩
  · simp only [bud,Multiset.card_cons,Multiset.card_add,x.number,y.number,z.number]
    omega
  intro A k p M l t lt
  change Inlay A k g (bud g e f w).cells at p
  change OnBoard (A \ (outlet g).area) M at l
  have step := p.step first_part
  have r : ∀ o ∈ [e,f,w], Grown o := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨x,y,z⟩
  have q := (h.field p).evaluate (by have := p.low;omega) (h.all p) r (h.off p l) t lt
  have u := h.balance p l t lt
  have y' : (A ∪ head g).card+35*sizeOfArms [e,f,w]+loadSize M=
      A.card+35*(bud g e f w).nodes+loadSize M := by
    rw [step.size]
    simp only [sizeOfArms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bud]
    omega
  have m : multisetOf [e,f,w]=e.sizes+(f.sizes+w.sizes) := by
    simp only [multisetOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have a : arrange (A ∪ head g) [e,f,w]=A ∪ (bud g e f w).cells := by
    simp only [arrange,bud,packCells,union_assoc]
  have c : (bud g e f w).sizes=(bud g e f w).nodes ::ₘ (e.sizes+(f.sizes+w.sizes)) := rfl
  rw [y',m,a,show [e,f,w].length=3 from rfl] at q
  rw [c,ink_cons]
  change value (A ∪ (bud g e f w).cells) M t + t {2+35*(bud g e f w).nodes} = value A ((tip g,35*(bud g e f w).nodes)::M) t + t {2} + _
  omega

end Radial
end Hex.Honey
