import DominoRows

/-! The equations on a clipped region do not depend on where any
incident terminal was continued outside the region. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate}
variable {v u : V} {b : D.Block} {X : Finset V} {f : State}

theorem in_eye (m : v ∈ verts (D.clip i)) (e : D.lab v=t.val) :
    v ∈ verts ((D.sector i).sight t) := by
  have x : D.lab v ∈ D.tops := e.symm ▸ t.property
  rw [clip,verts_union] at m
  have y := (mem_union.mp m).elim (fun w => D.eye_at w x) id
  obtain ⟨p,w,d⟩ := mem_verts.mp y
  obtain ⟨s,_,z⟩ := (D.sector i).in_visible.mp w
  obtain rfl : s=t := Subtype.ext ((D.room_label (t:=s) (mem_filter.mp z).1 d).symm.trans e)
  exact mem_verts.mpr ⟨p,z,d⟩

theorem here_eye (a : t ∈ D.split.neighbors i) :
    verts ((D.sector i).sight t) ⊆ verts (D.clip i) :=
  verts_mono (fun _ m => mem_union_right _ ((D.sector i).in_visible.mpr ⟨t,a,m⟩))

theorem eye_value (a : v ∈ verts ((D.sector i).sight t)) : D.lab v=t.val := by
  obtain ⟨p,m,g⟩ := mem_verts.mp a
  exact D.room_label (mem_filter.mp m).1 g

structure Smooth (i : D.Area) (f : State) : Prop where
  edge : ∀ p q, Edge (· ∈ D.clip i) p q → f (B p)=true → f (W q)=true
  bulk : ∀ p q, D.M p q → B p ∈ D.bulk i → f (B p)=f (W q)
  eye : ∀ t ∈ D.split.neighbors i, ∀ u ∈ verts ((D.sector i).sight t),
    ∀ v ∈ verts ((D.sector i).sight t), f u=f v

theorem smooth_clip (h : (D.sector i).Compact) (x : Maximum (· ∈ D.clip i) X) :
    D.Smooth i (truth X) := by
  let Q := D.sector i
  choose N l using fun t : Q.near => Q.sight_perfect h t.property
  have e : Perfect ⟨(· ∈ D.eyes i),fun p q => ∃ t, N t p q⟩ := by
    change Perfect ⟨(· ∈ Q.visible),_⟩
    rw [← Q.clipped_all h]
    exact (Q.clipped h).combine N l
  have r := finite_read (D.clip_join h e) x
  refine ⟨r.1,fun p q y z => r.2 _ _ (.inr ⟨y,z⟩),?_⟩
  intro t a u s v w
  have b : Q.sight t ⊆ D.clip i := fun _ m =>
    mem_union_right _ (Q.in_visible.mpr ⟨t,a,m⟩)
  have d : Legal ⟨(· ∈ Q.sight t),N ⟨t,a⟩⟩ (truth X) := by
    refine ⟨fun p q g => r.1 p q
      ((edge_repr ..).mp (edges_mono b ((edge_repr ..).mpr g))),?_⟩
    exact fun p q g => r.2 p q (.inl ⟨⟨t,a⟩,g⟩)
  obtain ⟨Y,y,z⟩ := finite_write (l ⟨t,a⟩) d
  exact (z _ s).symm.trans ((Q.sight_constant h a y _ s _ w).trans (z _ w))

theorem write_clip (h : (D.sector i).Compact) {s : D.Block → Bool} (g : OrderStates D.le s) :
    ∃ X, Maximum (· ∈ D.clip i) X ∧ ∀ v ∈ verts (D.clip i), truth X v=s (D.lab v) := by
  obtain ⟨M,l⟩ : HasPerfect (D.eyes i) := (D.sector i).visible_match h
  have d := D.write g
  refine finite_write (f:=s ∘ D.lab) (D.clip_join h l) ⟨?_,?_⟩
  · exact fun p q y => d.1 p q ((edge_repr ..).mp (edges_mono (D.clip_card h).1
      ((edge_repr ..).mpr y)))
  rintro p q (m|⟨m,_⟩)
  · obtain ⟨x,r,b⟩ := mem_edges.mp ((edge_repr (A:=D.eyes i) ..).mpr (l.adjacent p q m))
    obtain ⟨t,_,w⟩ := (D.sector i).in_visible.mp r
    have y := (mem_filter.mp w).1
    exact congrArg s ((D.room_label (t:=t) y (sides_ends b).1).trans
      (D.room_label (t:=t) y (sides_ends b).2).symm)
  exact d.2 p q m

end Hex.Honey.World
