import Room
import FreeSide
import CapBound
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {L : Finset Pt} {u v : V}

noncomputable def hue (b : D.Block) : Bool := decide (First D.le b)
theorem hue_true (b : D.Block) : D.hue b=true ↔ First D.le b := decide_eq_true_iff
theorem hue_false (t : D.Ends b) (h : D.hue b=false) : First (Rev D.le) b :=
  t.resolve_left (fun g => Bool.false_ne_true (h.symm.trans ((D.hue_true _).mpr g)))

theorem end_balanced (t : D.Ends b) : Balanced (D.room b) := by
  rw [Balanced,half,half,D.end_verts t]
  exact D.balanced b

theorem lock (t : D.Ends b) (m : v ∈ b.val) (c : v.1 ≠ D.hue b) (e)
    (h : e ∈ D.E) (i : net.hit v e) : e ∈ D.inside b := by
  rw [D.inInside]
  rcases i with rfl|rfl
  · have x : D.hue b=false := Bool.eq_false_iff.mpr (Ne.symm c)
    exact ⟨h,(D.labelled.mp m).2,(D.labelled.mp (D.lockL (D.hue_false t x) h m)).2⟩
  · have x : D.hue b=true := Bool.eq_true_of_not_eq_false (Ne.symm c)
    exact ⟨h,(D.labelled.mp (D.lockR ((D.hue_true _).mp x) h m)).2,(D.labelled.mp m).2⟩

theorem guarded (t : D.Ends b) (s : L ⊆ D.A) (d : Disjoint (D.room b) L) :
    Guard (D.room b) L (D.hue b) := by
  intro v m n
  by_contra c
  have l := (mem_filter.mp m).1
  have r := D.room_verts b l
  have sub : D.E.filter (net.hit v) ⊆ (edges (D.room b)).filter (net.hit v) := by
    rw [D.end_edges t]
    intro e he
    obtain ⟨a,i⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨D.lock t r c _ a i,i⟩
  have a : 2 ≤ starV D.A v := by
    have u := card_le_card (filter_subset_filter (fun p => v ∈ corners p)
      (union_subset (D.room_sub b) s))
    change starV (D.room b ∪ L) v ≤ starV D.A v at u
    rw [star_union d,in_apex.mp m] at u
    have := star_pos.mpr n
    omega
  have h : net.degree D.E v ≤ net.degree (edges (D.room b)) v := card_le_card sub
  rw [vertex_degree (D.block_sub _ r),vertex_degree l,in_apex.mp m,
    if_neg (show starV D.A v ≠ 1 by omega),if_pos rfl] at h
  exact (show ¬(3:ℕ) ≤ 2 by decide) h

theorem free (t : D.Ends b) (s : L ⊆ D.A) (d : Disjoint (D.room b) L) :
    ∃ v ∈ apex (D.room b), v ∉ verts L := by
  have a := ((D.end_balanced t).counts (D.end_flat t) (!D.hue b)).2.2.2.1
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < cap (D.room b) (!D.hue b) by omega)
  obtain ⟨l,r⟩ := in_colour.mp m
  exact ⟨v,l,fun z => (Bool.not_eq_self _).mp (r.symm.trans (D.guarded t s d v l z))⟩

theorem joined (t : D.Ends b) (s : L ⊆ D.A) (d : Disjoint (D.room b) L)
    (pos : 0 < segs (D.room b) L) : 0 < joinN (D.room b) L :=
  let g := D.free t s d
  (D.end_flat t).join_positive d pos g.choose_spec.1 g.choose_spec.2

theorem end_bound (t : D.Ends b) (s : L ⊆ D.A) (d : Disjoint (D.room b) L) :
    along (D.room b) L ≤ (D.room b).card :=
  ((D.guarded t s d).bound d (D.end_flat t) (D.end_balanced t)).1
end Hex.Honey.World
