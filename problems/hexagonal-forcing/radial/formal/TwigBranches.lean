import TwigSite

/-! The admission test for every prefix is preserved by recursion into each child, including all choices of empty children. -/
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

theorem first_part : A ⊆ packCells A X Y Z :=
  fun _ m => mem_union_left _ (mem_union_left _ (mem_union_left _ m))

theorem Crown.pipe (h : Crown g e f w)
    (x : Pipe e.port e.cells e.nodes) (y : Pipe f.port f.cells f.nodes)
    (z : Pipe w.port w.cells w.nodes) : Pipe g (bud g e f w).cells (bud g e f w).nodes := by
  rw [h.first] at x
  rw [h.second] at y
  rw [h.third] at z
  exact h.space.credit x y z

theorem Crown.all (h : Crown g e f w) (p : Inlay A k g (bud g e f w).cells) :
    All (A ∪ head g) (k+4*1) [e,f,w] := by
  intro X a i x Y b j y Z c l z
  rw [h.first] at x
  rw [h.second] at y
  rw [h.third] at z
  have d : packCells (head g) X Y Z ⊆ (bud g e f w).cells :=
    union_subset_union (union_subset_union (union_subset_union (Subset.refl _) a) b) c
  have r := p.accepts _ d _ ((h.space.smaller a b c).credit x y z)
  change Optimal _ _
  rw [packCells,← union_assoc,← union_assoc,← union_assoc] at r
  rw [show k+4*1+4*i+4*j+4*l=k+4*(1+i+j+l) by omega]
  exact r

theorem Crown.field (h : Crown g e f w) (p : Inlay A k g (bud g e f w).cells) :
    Field (A ∪ head g) [e,f,w] := by
  have v : freeAt A g (packCells (head g) e.cells f.cells w.cells) := p.vacant
  have s := h.space
  have z : List.Pairwise (fun a b => Apart (outlet a).area (outlet b).area) [g0,g1,g2] :=
    Twig.ports
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
    List.Pairwise.nil,IsEmpty.forall_iff,implies_true,and_true] at z
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    rw [h.first,h.second,h.third]
    exact ⟨head_placed v first_part (by simp [arms]),head_placed v first_part (by simp [arms]),
      head_placed v first_part (by simp [arms])⟩
  · intro r m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · rw [h.first]
      exact gap_join v s.slot0 (fun _ i => mem_union_left _ (mem_union_left _ (mem_union_right _ i)))
    · rw [h.second]
      exact gap_join v s.slot1 (fun _ i => mem_union_left _ (mem_union_right _ i))
    rw [h.third]
    exact gap_join v s.slot2 subset_union_right
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,List.Pairwise.nil,
    IsEmpty.forall_iff,implies_true,and_true,remote,h.first,h.second,h.third]
  exact ⟨⟨⟨apart_ports _ z.1.1,s.xy⟩,apart_ports _ z.1.2,s.xz⟩,apart_ports _ z.2,s.yz⟩

theorem Crown.off (h : Crown g e f w) (p : Inlay A k g (bud g e f w).cells)
    (l : OnBoard (A \ (outlet g).area) M) : Off (A ∪ head g) [e,f,w] M := by
  have left : OnBoard (A ∪ head g) M := fun _ t => mem_union_left _ (mem_sdiff.mp (l _ t)).1
  refine ⟨left,?_⟩
  intro r m b v
  have u : (outlet r.port).area ⊆ head g := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · rw [h.first];exact (arm_placement _ (by simp [arms])).1.1
    · rw [h.second];exact (arm_placement _ (by simp [arms])).1.1
    rw [h.third];exact (arm_placement _ (by simp [arms])).1.1
  exact mem_sdiff.mpr ⟨left _ v,fun t => p.vacant _ (l _ v) _ (first_part (u t)) (Or.inl rfl)⟩

end Radial
end Hex.Honey
