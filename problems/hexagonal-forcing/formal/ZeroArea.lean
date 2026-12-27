import Sight

namespace Hex.Honey.Sector
open Finset
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p x : Pt} {i : Y}

theorem core_far (h : Q.Compact) (m : p ∈ Q.core) (n : x ∈ Q.T.set i) :
    ¬Adj p x := by
  intro g
  have w := (Q.kept.mp m).2 i (Q.tag.mpr (degree_pos.mpr ⟨_,n,g⟩))
  have := Q.all_short h.small i
  omega

theorem visible_far (h : Q.Compact) : Disjoint (swell Q.core) Q.visible := by
  apply disjoint_left.mpr
  intro a m v
  obtain ⟨j,_,t⟩ := Q.in_visible.mp v
  have y := (mem_filter.mp t).1
  rcases in_swell.mp m with n|⟨b,n,l⟩
  · exact disjoint_left.mp (Q.apart j) (Q.csub n) y
  · exact Q.core_far h n y l

theorem over_core (u : Q.core.Nonempty) : Q.A ⊆ swell Q.core := by
  intro a m
  by_cases t : a ∈ Q.core
  · exact mem_union_left _ t
  obtain ⟨q,n,l⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub u Q.slim m t)
  exact neighbour_swell n l.symm

theorem short_core (h : Q.Compact) (m : p ∈ Q.A) :
    p ∈ Q.core ↔ (Q.tags p).card=0 := by
  rw [Q.kept,and_iff_right m,card_eq_zero]
  refine ⟨fun t => ?_,fun z => by simp [z]⟩
  exact not_nonempty_iff_eq_empty.mp (fun ⟨i,a⟩ =>
    (Nat.not_le_of_lt (Nat.lt_succ_of_le (Q.all_short h.small i))) (t i a))

theorem bare_card (h : Q.Compact) : Q.core.card=Q.z := by
  refine congrArg Finset.card ?_
  ext p
  rw [Q.at_layer]
  exact ⟨fun m => ⟨Q.csub m,(Q.short_core h (Q.csub m)).mp m⟩,
    fun m => (Q.short_core h m.1).mpr m.2⟩

theorem visible_connected (h : Q.Compact) (u : Q.core.Nonempty) :
    Meets (swell Q.core ∪ Q.visible) := by
  rw [← Q.clipped_all h]
  refine (Q.clipped h).stays ((Q.core_flat u).linked.coated ∅) ?_
  intro i _
  obtain ⟨p,a,b⟩ := Q.chosen i.property
  obtain ⟨q,m,t⟩ := degree_pos.mp (Q.tag.mp b)
  exact ⟨_,Q.over_core u a,q,in_contact.mpr ⟨m,p,a,t.symm⟩,t⟩

theorem visible_bends (h : Q.Compact) (u : Q.core.Nonempty) :
    Q.qnum ≤ twice (swell Q.core) Q.visible := by
  have d := Q.visible_far h
  rw [← Q.clipped_all h] at d ⊢
  rw [(Q.clipped h).repeats d]
  have f (i : Q.near) (_ : i ∈ univ) : 1 ≤ twice (swell Q.core) ((Q.clipped h).set i) := by
    obtain ⟨p,a,b⟩ := Q.chosen i.property
    obtain ⟨j,e,_⟩ := Q.sight_dir h a b
    have t : corner p j ∈ bends (swell Q.core) (Q.sight i.val) := by
      rw [in_bends,and_iff_right (has_vertex (Q.over_core u a) _),
        star_out (D:=Q.sight i.val) (fun s => disjoint_left.mp (Q.apart i.val) a (mem_filter.mp s).1),e]
      simp
    exact card_pos.mpr (show (bends (swell Q.core) _).Nonempty from ⟨_,t⟩)
  simpa [qnum] using sum_le_sum f

theorem neutral (h : Q.Compact) (d : Q.data.D=0) :
    Q.y=0 ∧ Q.core.Nonempty ∧ 2*Q.core.card+10=3*Q.qnum := by
  have e : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  have m : Q.y=0 := by
    by_contra t
    obtain ⟨a,b,c,v⟩ := Q.double_case t
    omega
  have f := Q.contact_total h.small
  have z := Q.bare_card h
  exact ⟨m,card_pos.mp (by omega),by omega⟩

theorem saturated (h : Q.Compact) (d : Q.data.D=0) :
    FullHull Q.core Q.visible Q.qnum := by
  obtain ⟨_,u,e⟩ := Q.neutral h d
  exact filled_hull (Q.core_flat u) (Q.visible_far h) (Q.visible_connected h u)
    (Q.visible_count h).2 (Q.visible_bends h u) e

end Hex.Honey.Sector
