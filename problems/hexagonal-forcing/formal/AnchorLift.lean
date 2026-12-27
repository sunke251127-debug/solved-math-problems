import Anchors

/-! Combining pins outside and inside a chosen subgraph. -/
namespace Hex.Honey
open Finset
variable {A J : Finset Pt} {C X Y S : Finset V} {c : Bool} {n : ℕ}

theorem slice_independent (s : J ⊆ A) (a : Independent (· ∈ A) X) :
    Independent (· ∈ J) (X ∩ verts J) :=
  ⟨fun _ h => (live_repr ..).mp (mem_inter.mp h).2,fun p q e m u =>
    a.2 p q ((edge_repr ..).mp (edges_mono s ((edge_repr ..).mpr e)))
      (mem_inter.mp m).1 (mem_inter.mp u).1⟩

theorem form_union (u : X ⊆ verts A)
    (h : Solid (outsidePart A J C) X c) : X=(X ∩ verts J) ∪ colour (verts A \ verts J) c := by
  ext v
  rw [mem_union,mem_inter,in_colour,mem_sdiff]
  constructor
  · intro m
    by_cases a : v ∈ verts J
    · exact .inl ⟨m,a⟩
    exact .inr ⟨⟨u m,a⟩,(h v (mem_union_left _ (mem_sdiff.mpr ⟨u m,a⟩))).mp m⟩
  rintro (a|⟨⟨m,l⟩,b⟩)
  · exact a.1
  exact (h _ (mem_union_left _ (mem_sdiff.mpr ⟨m,l⟩))).mpr b

theorem plus_colour (s : X ⊆ verts J) :
    (X ∪ colour (verts A \ verts J) c).card=X.card+(colour (verts A \ verts J) c).card :=
  card_union_of_disjoint (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (in_colour.mp b).1).2 (s a))

theorem World.lift_anchor (D : World) (s : J ⊆ D.A) (w : C ⊆ verts J)
    (e : ∀ v ∈ verts J, v ∈ verts (D.A \ J) → v ∈ C)
    (a : Anchored J C c n) (r : S ⊆ colour (outsidePart D.A J C) c)
    (fix : ∀ Y, Maximum (· ∈ D.A) Y → S ⊆ Y → Solid (outsidePart D.A J C) Y c) :
    forcing D.A ≤ n+S.card := by
  obtain ⟨X,P,m,l,p,k,f⟩ := a
  have v := (independent_touch.mp m.1).1
  let O := colour (verts D.A \ verts J) c
  have y := exterior_union v s m.1 l e
  have z : Maximum (· ∈ D.A) (X ∪ O) := by
    refine ⟨y,fun U j => le_trans ((D.max_colour c).2 _ j) ?_⟩
    have q : colour (verts D.A) c=colour (verts J) c ∪ O := by
      unfold O colour
      rw [← filter_union,union_comm,sdiff_union_of_subset (verts_mono s)]
    rw [q]
    exact card_union_le .. |>.trans ((Nat.add_le_add_right (m.2 _ (independent_colour J c)) _).trans
      (plus_colour v).ge)
  apply (witness_iff ..).mp
  refine ⟨_,P ∪ S,z,union_subset (p.trans subset_union_left) ?_,
    (card_union_le ..).trans (Nat.add_le_add_right k _),?_⟩
  · intro u h
    obtain ⟨b,d⟩ := in_colour.mp (r h)
    rcases mem_union.mp b with t|t
    · exact mem_union_right _ (in_colour.mpr ⟨t,d⟩)
    exact mem_union_left _ ((l _ t).mpr d)
  intro Y b t
  have d := fix _ b (subset_union_right.trans t)
  have o := form_union (independent_touch.mp b.1).1 d
  have i : Maximum (· ∈ J) (Y ∩ verts J) := by
    refine ⟨slice_independent s b.1,fun U j => (m.2 _ j).trans ?_⟩
    have b' := (b.2 _ z.1).trans (congrArg Finset.card o).le
    unfold O at b'
    rw [plus_colour v,plus_colour inter_subset_right] at b'
    exact Nat.le_of_add_le_add_right b'
  have l' : Solid C (Y ∩ verts J) c := by
    intro u g
    rw [mem_inter,and_iff_left (w g),d _ (mem_union_right _ g)]
  have h := f _ i l' (fun u g => mem_inter.mpr ⟨t (mem_union_left _ g),v (p g)⟩)
  exact o.trans (congrArg (· ∪ O) h)

end Hex.Honey
