import SurfStart

/-! The geometric gluing argument only depends on the terminal contact and the lexicographic bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem Origin.unique (a : Origin A k) (w : Suffix S) (m : x ∈ A) (n : y ∈ S)
    (j : Adj x y) : x=0 := by
  obtain ⟨i,d⟩ := j
  exact (cut a.bound w.line m n i d.symm).1

theorem Origin.join (a : Origin A k) (w : Suffix S) (g : Good (A ∪ insert 0 S)) :
    Dock A (insert 0 S) 0 := by
  have e : ∀ p ∈ A, p ∈ insert (0 : Pt) S → p=0 := by
    intro p m n
    rcases mem_insert.mp n with r|r
    · exact r
    have := (a.bound.2 p m).1
    have := (w.line.2 p r).1
    omega
  have s : ∀ p ∈ A, ∀ q ∈ insert (0 : Pt) S, Adj p q → p=0 ∨ q=0 := by
    intro p m q n d
    rcases mem_insert.mp n with r|r
    · exact .inr r
    exact .inl (a.unique w m r d)
  exact ⟨a.bound.1,mem_insert_self ..,e,s,a.good.meets,
    induced g.meets (mem_insert_self ..) s e⟩

theorem origin_rim (a : Origin A k) (h : Mouth A cap 0 before) (w : Suffix S) :
    joint ∩ A=cap ∧ joint ⊆ A ∪ insert 0 S := by
  have d : cap ⊆ joint := by decide +kernel
  have e : joint ⊆ cap ∪ slab := by decide +kernel
  constructor
  · ext p
    rw [mem_inter]
    constructor
    · rintro ⟨m,n⟩
      refine (mem_union.mp (e m)).resolve_right ?_
      intro s
      have := (front_bound.2 p s).1
      have := (a.bound.2 p n).1
      omega
    exact fun u => ⟨d u,inside h.window u⟩
  exact e.trans (union_subset_union (inside h.window) (w.cover.trans (subset_insert ..)))

theorem origin_spots (a : Origin A k) (h : Mouth A cap 0 before) :
    spots A joint={before} := by
  have r : ∀ p ∈ halo joint, p.1≤0 → p ∈ halo cap := by decide +kernel
  ext p
  rw [spots,mem_inter,mem_singleton]
  constructor
  · rintro ⟨m,n⟩
    have v : p ∈ spots A cap := mem_inter.mpr ⟨m,r p n (a.bound.2 p m).1⟩
    rwa [h.halo,mem_singleton] at v
  rintro rfl
  exact ⟨h.step.1,by decide +kernel⟩

theorem Origin.bridge (a : Origin A k) (h : Mouth A cap 0 before) (w : Suffix S)
    (g : Good (A ∪ insert 0 S)) : Bridge A (insert 0 S) cap joint 0 before {after} := by
  have v : spots (A ∪ insert 0 S) joint={before,after} := by
    rw [spots,union_inter_distrib_right]
    change spots A joint ∪ spots (insert 0 S) joint=_
    rw [origin_spots a h,w.spots_join]
    decide +kernel
  obtain ⟨d,e⟩ := origin_rim a h w
  exact ⟨a.join w g,g,joint_window e v,by decide +kernel,v,d,
    singleton_subset_iff.mpr (mem_insert_of_mem (w.cover (by decide +kernel))),by decide +kernel⟩

end Harbors

end Hex.Honey
