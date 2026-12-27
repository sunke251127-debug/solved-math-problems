import PinForest
import SingleSeat

/-! Conditional forcing in a subgraph. Prescribe one colour on the
interface and count only the additional pins. This can be used with
any ambient graph for which the exterior can be pinned. -/
namespace Hex.Honey
open Finset
variable {A J : Finset Pt} {C X Y S : Finset V} {c : Bool} {n : ℕ}

def Solid (C X : Finset V) (c : Bool) := ∀ v ∈ C, v ∈ X ↔ v.1=c

def Anchored (J : Finset Pt) (C : Finset V) (c : Bool) (n : ℕ) :=
  ∃ X S, Maximum (· ∈ J) X ∧ Solid C X c ∧ S ⊆ X ∧ S.card ≤ n ∧
    ∀ Y, Maximum (· ∈ J) Y → Solid C Y c → S ⊆ Y → Y=X

def outsidePart (A J : Finset Pt) (C : Finset V) := (verts A \ verts J) ∪ C

theorem Anchored.transform (h : Anchored J C c n) {b} (F : Chart b) :
    Anchored (J.image F.f) (C.image F.point) (if c then !b else b) n := by
  obtain ⟨X,S,x,d,a,m,f⟩ := h
  have eq (v : V) : (F.point v).1=(if c then !b else b) ↔ v.1=c := by
    rw [F.point_tint]
    cases v.1 <;> cases c <;> cases b <;> decide
  refine ⟨_,_,F.maximum x,?_,image_mono _ a,card_image_le.trans m,?_⟩
  · intro w y
    obtain ⟨v,u,rfl⟩ := mem_image.mp y
    rw [eq,← d _ u]
    constructor
    · intro z
      obtain ⟨r,y,e⟩ := mem_image.mp z
      exact (F.point_inj e) ▸ y
    exact mem_image_of_mem _
  intro Y y z q
  have l := F.inverse.maximum y
  rw [F.unimage] at l
  have w : Solid C (Y.image F.inverse.point) c := by
    intro v u
    have s : v ∈ Y.image F.inverse.point ↔ F.point v ∈ Y := by
      constructor
      · intro a
        obtain ⟨t,m,rfl⟩ := mem_image.mp a
        rwa [F.repoint]
      intro a
      exact mem_image.mpr ⟨_,a,F.unpoint v⟩
    exact s.trans ((z _ (mem_image_of_mem _ u)).trans (eq _))
  have d := f _ l w (fun v hv => mem_image.mpr ⟨_,q (mem_image_of_mem _ hv),F.unpoint _⟩)
  rw [← d,image_image]
  simp [Function.comp_def,F.repoint]

theorem independent_colour (J : Finset Pt) (c) :
    Independent (· ∈ J) (colour (verts J) c) := by
  refine ⟨fun _ m => (live_repr ..).mp (in_colour.mp m).1,fun _ _ _ m n => ?_⟩
  have r : true=c := (in_colour.mp m).2
  have s : false=c := (in_colour.mp n).2
  exact Bool.noConfusion (r.trans s.symm)

theorem World.max_colour (D : World) (c : Bool) :
    Maximum (· ∈ D.A) (colour (verts D.A) c) := by
  obtain ⟨X,h,t⟩ := D.max_write (f:=fun _ => c) (by intro _ _ _;exact id)
  have v : X=colour (verts D.A) c := by
    ext v
    rw [in_colour]
    constructor
    · intro a
      have m := D.live_iff.mp (h.1.1 v a)
      exact ⟨m,((t _ m).mp a).symm⟩
    exact fun ⟨m,w⟩ => (t _ m).mpr w.symm
  exact v ▸ h

theorem exterior_union {A J : Finset Pt} (x : X ⊆ verts J) (s : J ⊆ A)
    (g : Independent (· ∈ J) X) (d : Solid C X c)
    (e : ∀ v ∈ verts J, v ∈ verts (A \ J) → v ∈ C) :
    Independent (· ∈ A) (X ∪ colour (verts A \ verts J) c) := by
  let W := colour (verts A \ verts J) c
  have inside (v) (a : v ∈ verts J) (m : v ∈ X ∪ W) : v ∈ X :=
    (mem_union.mp m).resolve_right fun w => (mem_sdiff.mp (in_colour.mp w).1).2 a
  have other (v) (a : v ∈ verts (A \ J)) (m : v ∈ X ∪ W) : v.1=c := by
    rcases mem_union.mp m with h|h
    · exact (d _ (e _ (x h) a)).mp h
    exact (in_colour.mp h).2
  refine ⟨?_,?_⟩
  · intro v m
    apply (live_repr ..).mp
    exact (mem_union.mp m).elim (fun w => verts_mono s (x w))
      fun w => (mem_sdiff.mp (in_colour.mp w).1).1
  rintro p q ⟨t,m,j,r⟩ b u
  by_cases z : t ∈ J
  · have edge : Edge (· ∈ J) p q := ⟨t,z,j,r⟩
    exact g.2 _ _ edge (inside _ ((live_repr ..).mpr (black edge)) b)
      (inside _ ((live_repr ..).mpr (white edge)) u)
  have edge : Edge (· ∈ A \ J) p q := ⟨t,mem_sdiff.mpr ⟨m,z⟩,j,r⟩
  have a : true=c := other _ ((live_repr ..).mpr (black edge)) b
  have y : false=c := other _ ((live_repr ..).mpr (white edge)) u
  exact Bool.noConfusion (a.trans y.symm)

end Hex.Honey
