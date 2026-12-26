import LayerLine

/-! The slack in the expansion inequality bounds the number of enclosed
cells of a residual region. This is an unconditional sector calculation. -/
namespace Hex.Honey.Sector
open Finset
open scoped Classical
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p : Pt}

theorem lies_inside (m : p ∈ Q.dark) : p ∈ Q.core := by
  obtain ⟨b,w⟩ := in_enclosed.mp m
  refine Q.kept.mpr ⟨b,fun i t => ?_⟩
  have h : p ∈ Q.darkLine i := in_enclosed.mpr ⟨Q.tag_eq.mpr ⟨b,t⟩,w⟩
  exact Nat.le_trans (by decide) (Q.three_contacts h)

theorem into_core (m : p ∈ Q.dark) (a : ¬(Q.tags p).Nonempty) :
    p ∈ enclosed Q.core Q.core := by
  have w := (in_enclosed.mp m).2
  have localA (i : I) : p+dir i ∈ Q.A := by
    refine (mem_union.mp (w i)).resolve_right ?_
    intro v
    obtain ⟨u,b⟩ := Q.T.at_all.mp v
    exact a ⟨u,Q.tag.mpr (degree_pos.mpr ⟨_,b,i,rfl⟩)⟩
  refine in_enclosed.mpr ⟨Q.lies_inside m,fun i => ?_⟩
  by_contra n
  have h := Q.slim _ (localA i) n
  have x := h _ (localA (i-1)) _ (localA (i+1))
    ((adjacent_dir ..).mpr (.inr ((show ∀ t : I, t-1+1=t by decide +kernel) _))) (next_adj ..)
  have z := x.imp (fun e => dir_inj (add_left_cancel e)) (adjacent_dir ..).mp
  exact (show ∀ i : I, ¬ (i-1=i+1 ∨ i-1+1=i+1 ∨ i+1+1=i-1) by decide +kernel) i z

theorem dark_cover :
    Q.dark.card ≤ (enclosed Q.core Q.core).card + ∑ i ∈ Q.near,(Q.darkLine i).card := by
  have s : Q.dark ⊆ enclosed Q.core Q.core ∪ Q.near.biUnion Q.darkLine := by
    intro p m
    by_cases a : (Q.tags p).Nonempty
    · obtain ⟨i,u⟩ := a
      obtain ⟨v,w⟩ := in_enclosed.mp m
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,Q.incident v u,
        in_enclosed.mpr ⟨Q.tag_eq.mpr ⟨v,u⟩,w⟩⟩)
    exact mem_union_left _ (Q.into_core m a)
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem expansion_gap (a : Q.y=0) (n : Q.core.Nonempty) :
    (buried Q.core).card + 3*Q.extent ≤ Q.data.D+4*Q.lines := by
  have l := (Q.core_flat n).linked
  have b := convex_capacity Q.hull_dis (l.coated Q.band) (Q.hull_connected n) Q.band_flat
  have c := (Q.convex_contacts a).trans (twice_mono (Q.hull_includes n))
  have m := (Q.core_flat n).charge_bound Q.core_dis
  have t := (Q.core_flat n).coat_span Q.core_dis
  rw [Q.core_join a] at m t
  have j := join_per (coat_left Q.core Q.band)
  have e := coat_segs Q.core_dis
  have p := per_all (coat Q.core Q.band)
  have k := (Q.core_flat n).shell
  have u := Q.extent_eq a
  have f := Q.core_size a
  have z : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  have h := Q.sides
  have v := chi_span Q.core
  rw [(Q.core_flat n).chi_eq] at v
  have r := per_all Q.core
  unfold hull at b c
  omega

theorem dark_cost (n : Q.dark.Nonempty) : 2*Q.dark.card+1 ≤ Q.data.D := by
  have c := Q.dark_cover
  have b := card_le_card (enclosed_sub Q.body Q.A)
  have size := Q.area
  have pos : 0 < Q.dark.card := card_pos.mpr n
  by_cases a : Q.y=0
  · have l := Q.line_budget a
    have t := Q.expansion_gap a (n.mono fun _ m => Q.lies_inside m)
    have d := enclosed_le Q.core
    by_cases h : (enclosed Q.core Q.core).Nonempty
    · have := enclosed_strict h
      omega
    have g : (enclosed Q.core Q.core).card=0 := card_eq_zero.mpr
      (not_nonempty_iff_eq_empty.mp h)
    by_cases j : Q.lines=0
    · have := Q.zero_extent a j
      omega
    omega
  have e := Q.double_case a
  have h : 3 ≤ Q.A.card := by
    obtain ⟨p,m⟩ := n
    obtain ⟨w,y⟩ := in_enclosed.mp m
    have l : (Q.tags p).Nonempty := by
      by_contra g
      have k := (Q.at_layer (n:=0)).mpr ⟨w,card_eq_zero.mpr
        (not_nonempty_iff_eq_empty.mp g)⟩
      exact notMem_empty _ (card_eq_zero.mp e.2.1 ▸ k)
    obtain ⟨i,u⟩ := l
    have r : p ∈ Q.darkLine i := in_enclosed.mpr ⟨Q.tag_eq.mpr ⟨w,u⟩,y⟩
    exact (Q.three_contacts r).trans (card_le_card (filter_subset ..))
  have z : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  change Q.dark.card ≤ Q.A.card at b
  omega

theorem dark_positive (n : Q.dark.Nonempty) :
    8*Q.dark.card+6 ≤ Q.data.q+4*Q.data.D := by
  have h := Q.dark_cost n
  have b : Q.dark.card ≤ Q.A.card := card_le_card (enclosed_sub ..)
  have size := Q.area
  have z : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  change _ ≤ Q.qnum+4*Q.data.D
  omega

end Hex.Honey.Sector
