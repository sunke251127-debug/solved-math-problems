import Long

/-! Equality in the expansion estimate. The first layer is triangle-free.
There are no unoccupied convex corners in the enlarged patch. -/
namespace Hex.Honey
open Finset
variable {B U P Vv : Finset Pt} {q : ℕ} {p x y : Pt}

theorem Flat.surround (h : Flat B) (g : ∀ x, Adj p x → x ∈ B) : p ∈ B := by
  by_contra n
  have a : p ∈ coat B ∅ := in_coat.mpr ⟨⟨_,g _ ⟨0,rfl⟩,(show Adj p _ from ⟨0,rfl⟩).symm⟩,n,
    notMem_empty _⟩
  obtain ⟨v,t⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (h.charge a))
  obtain ⟨c,m⟩ := mem_inter.mp t
  obtain ⟨i,rfl⟩ := mem_corners.mp c
  have b := in_apex.mp m
  rw [star_out n,if_pos (g _ ⟨i,rfl⟩),if_pos (g _ ⟨i+1,rfl⟩)] at b
  contradiction

theorem tri_corner (a : Adj p x) (b : Adj p y) (d : Adj x y) :
    ∃ i, x=p+dir i ∧ y=p+dir (i+1) ∨ y=p+dir i ∧ x=p+dir (i+1) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rcases (adjacent_dir ..).mp d with rfl|rfl
  · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,.inr ⟨rfl,rfl⟩⟩

theorem clear_triangle (e : (buried B).card=0) (m : p ∈ B) (u : x ∈ B) (v : y ∈ B)
    (a : Adj p x) (b : Adj p y) (d : Adj x y) : False := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := tri_corner a b d
  · exact (Nat.ne_of_lt (card_pos.mpr ⟨_,in_buried.mpr ((star_full m i).mpr ⟨u,v⟩)⟩)) e.symm
  · exact (Nat.ne_of_lt (card_pos.mpr ⟨_,in_buried.mpr ((star_full m i).mpr ⟨v,u⟩)⟩)) e.symm

theorem bright_corner (dis : Disjoint P Vv) (g : apex P ⊆ verts Vv) (m : p ∈ P)
    (u : x ∉ P ∪ Vv) (v : y ∉ P ∪ Vv) (a : Adj p x) (b : Adj p y) (d : Adj x y) : False := by
  obtain ⟨i,z⟩ := tri_corner a b d
  have f : p+dir i ∉ P ∪ Vv ∧ p+dir (i+1) ∉ P ∪ Vv := by
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,v⟩
    · exact ⟨v,u⟩
  have o : p+dir i ∉ P := fun b => f.1 (mem_union_left _ b)
  have l : p+dir (i+1) ∉ P := fun b => f.2 (mem_union_left _ b)
  have y : p ∉ Vv → False := by
    intro n
    have t := g ((apex_at m i).mpr (by simp [freeAt,ringBits,o,l]))
    exact ((corner_verts ..).mp t).elim n (fun w => w.elim
      (fun z => f.1 (mem_union_right _ z)) (fun z => f.2 (mem_union_right _ z)))
  exact y (disjoint_left.mp dis m)

abbrev halo (B : Finset Pt) := coat B ∅
abbrev swell (B : Finset Pt) := B ∪ halo B

theorem in_halo : p ∈ halo B ↔ (∃ x ∈ B, Adj x p) ∧ p ∉ B := by simp [halo,in_coat]
theorem in_swell : p ∈ swell B ↔ p ∈ B ∨ ∃ x ∈ B, Adj x p := by
  rw [swell,mem_union,in_halo];tauto
theorem neighbour_swell (m : x ∈ B) (a : Adj x p) : p ∈ swell B :=
  in_swell.mpr (.inr ⟨x,m,a⟩)

structure FullHull (B Vv : Finset Pt) (q : ℕ) : Prop where
  tree : (buried B).card=0
  ring : (buried (halo B)).card=0
  length : (halo B).card=2*B.card+4
  arc : spanE (halo B)=(halo B).card
  disk : Flat (swell B)
  whole : Flat (swell B ∪ Vv)
  bright : apex (swell B) ⊆ verts Vv
  size : (apex (swell B)).card=3*q
  pairs : twice (swell B) Vv=q

set_option maxHeartbeats 800000 in
theorem filled_hull (f : Flat B) (d : Disjoint (swell B) Vv)
    (m : Meets (swell B ∪ Vv)) (n : chi Vv=q)
    (a : q ≤ twice (swell B) Vv) (z : 2*B.card+10=3*q) :
    FullHull B Vv q := by
  have e : Disjoint B ∅ := by simp
  have j : joinN B ∅=0 := no_join e (by simp [segs,edges])
  have b : (halo B).card ≤ (apex B).card := by
    have t := f.charge_bound e
    unfold halo
    omega
  have g : (halo B).card ≤ spanE (halo B) := by simpa [j] using f.coat_span e
  have k : Meets (swell B) := f.linked.coated ∅
  have l : segs B (halo B)=2*per B := by simpa [show segs B ∅=0 by simp [segs,edges]] using coat_segs e
  have y : per (swell B)+segs B (halo B)=per B+per (halo B) := join_per (coat_left ..)
  have v : chi (swell B)+↑(joinN B ∅)=chi B+chi (halo B) := by
    rw [← coat_join e];exact join_chi (coat_left ..)
  have j1 := join_chi d
  have h : along (swell B) Vv ≤ (apex (swell B)).card := card_le_card inter_subset_left
  have := along_formula d
  have := apex_per (swell B)
  have := m.upper
  have := k.upper
  have := f.chi_eq
  have := f.shell
  have := chi_span (halo B)
  have := chi_span B
  have := per_all B
  have := per_all (halo B)
  have w : (swell B).Nonempty := f.non.mono subset_union_left
  refine ⟨by omega,by omega,by omega,by omega,(flat_iff w k).mpr (by omega),
    (flat_iff (w.mono subset_union_left) m).mpr (by omega),?_,by omega,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
    (show (apex (swell B)).card ≤ along (swell B) Vv by omega))

end Hex.Honey
