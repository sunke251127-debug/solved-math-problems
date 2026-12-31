import HarborCount

/-! Every connected window missing the attachment point lies entirely on one bank, with exactly the old occupied halo. -/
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

theorem Dock.close (b : Dock A B o) (h : X ⊆ A) (e : o ∉ X) :
    spots (A ∪ B) X=spots A X := by
  ext p
  rw [spots,spots,mem_inter,mem_inter,mem_union]
  refine ⟨fun v => ⟨?_,v.2⟩,fun v => ⟨.inl v.1,v.2⟩⟩
  rcases v.1 with t|t
  · exact t
  obtain ⟨⟨x,m,y⟩,_⟩ := in_halo.mp v.2
  have z := (b.edge x (h m) p t y).resolve_left (fun r => e (r ▸ m))
  exact z.symm ▸ b.left

theorem Dock.bank (b : Dock A B o) (h : X ⊆ A) (e : o ∉ X) :
    X ∈ windows (A ∪ B) ↔ X ∈ windows A := by
  simp only [win,WindowAt,b.close h e]
  constructor
  · exact fun ⟨u,g,_,r⟩ => ⟨u,g,h,r⟩
  exact fun ⟨u,g,_,r⟩ => ⟨u,g,h.trans subset_union_left,r⟩

theorem Dock.up (b : Dock A B o) (h : X ∈ away A o) :
    X ∈ away (A ∪ B) o := by
  obtain ⟨v,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(b.bank (inside v) e).mpr v,e⟩

theorem Dock.from_point (b : Dock A B o) (h : X ⊆ A ∪ B) (g : Meets X)
    (e : o ∉ X) (m : x ∈ X) (v : x ∈ A) : X ⊆ A := by
  refine fun y w => g (· ∈ A) ?_ x m v y w
  intro p l q r d t
  rcases mem_union.mp (h r) with f|f
  · exact f
  rcases b.edge p t q f d with j|j
  · exact (e (j ▸ l)).elim
  exact j.symm ▸ b.left

theorem Dock.split (b : Dock A B o) (a : Good (A ∪ B)) :
    away (A ∪ B) o=away A o ∪ away B o ∧ Disjoint (away A o) (away B o) := by
  constructor
  · ext X
    rw [mem_union]
    constructor
    · intro s
      obtain ⟨w,g⟩ := mem_filter.mp s
      obtain ⟨⟨x,m⟩,l⟩ := a.connected w
      rcases mem_union.mp (inside w m) with h|h
      · have r := b.from_point (inside w) l g m h
        exact .inl (mem_filter.mpr ⟨(b.bank r g).mp w,g⟩)
      rw [union_comm] at w
      have r := b.swap.from_point (inside w) l g m h
      exact .inr (mem_filter.mpr ⟨(b.swap.bank r g).mp w,g⟩)
    rintro (u|v)
    · exact b.up u
    rw [union_comm]
    exact b.swap.up v
  apply disjoint_left.mpr
  intro X h u
  obtain ⟨x,m⟩ := (a.connected (mem_filter.mp (b.up h)).1).1
  have e := b.overlap x (inside (mem_filter.mp h).1 m) (inside (mem_filter.mp u).1 m)
  exact (mem_filter.mp h).2 (e ▸ m)

end Harbors

end Hex.Honey
