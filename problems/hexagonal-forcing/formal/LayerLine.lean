import DeepCells

/-! An enclosed contact lies strictly between two other contacts. On
every nonempty interface at least one cell remains outside this count. -/
namespace Hex.Honey
open Finset
open scoped Classical

def rimGap (m : Mask) (i : I) := !m i && (m (i-1) || m (i+1))

set_option maxHeartbeats 10000000 in
theorem rimGaps (m : Mask) (c : Bool) (r : runs m c) (h : 0 < six m) :
    ∃ i j, i ≠ j ∧ rimGap m i=true ∧ rimGap m j=true := by
  revert c h
  refine cases6 (P:=fun n => ∀ c, runs n c → 0 < six n →
    ∃ i j, i ≠ j ∧ rimGap n i=true ∧ rimGap n j=true) ?_ m
  decide +kernel

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p : Pt} {i : Y}

abbrev body := Q.A ∪ Q.T.all
abbrev dark := enclosed Q.body Q.A
abbrev darkLine (i : Y) := enclosed Q.body (contact Q.A (Q.T.set i))

theorem touches_gap (w : Wrapped Q.body p) (j : I)
    (h : rimGap (ringBits (Q.T.set i) p) j=true) :
    p+dir j ∈ contact Q.A (Q.T.set i) := by
  simp only [rimGap,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,true_bits] at h
  have z : ∃ q ∈ Q.T.set i, Adj (p+dir j) q := by
    rcases h.2 with l|l
    · exact ⟨_,l,(adjacent_dir ..).mpr (.inr
        ((show ∀ a : I, a-1+1=a by decide +kernel) _))⟩
    · exact ⟨_,l,next_adj ..⟩
  refine in_contact.mpr ⟨(mem_union.mp (w j)).resolve_right ?_,z⟩
  intro n
  obtain ⟨y,b⟩ := Q.T.at_all.mp n
  obtain ⟨u,t,a⟩ := z
  have e := Q.T.unique_adj b t a
  subst y
  exact Bool.false_ne_true (h.1.symm.trans ((true_bits ..).mpr b))

theorem three_contacts (m : p ∈ Q.darkLine i) : 3 ≤ Q.len i := by
  obtain ⟨a,w⟩ := in_enclosed.mp m
  obtain ⟨b,d⟩ := mem_filter.mp a
  rw [degree_six] at d
  obtain ⟨s,t,u,g,h⟩ := rimGaps _ _ ((Q.regular i).pattern p b) d
  have c : ({p,p+dir s,p+dir t} : Finset Pt) ⊆ contact Q.A (Q.T.set i) := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨a,Q.touches_gap w s g,Q.touches_gap w t h⟩
  have ne (j : I) : p≠p+dir j := Adj.ne ⟨j,rfl⟩
  have diff : p+dir s ≠ p+dir t := fun e => u (dir_inj (add_left_cancel e))
  simpa [ne,diff] using card_le_card c

theorem outside_line (a : Q.y=0) (n : i ∈ Q.near) :
    (Q.darkLine i).card < Q.len i := by
  have v := mixed_twice (Q.apart i)
  rw [Q.one i (Q.near_iff.mp n)] at v
  obtain ⟨z,x⟩ := card_pos.mp (show 0 < (apex Q.A ∩ apex (Q.T.set i)).card by
    change 0 < mix Q.A (Q.T.set i)
    omega)
  obtain ⟨b,d⟩ := mem_inter.mp x
  have c : z ∈ verts (Q.T.set i) := (mem_filter.mp d).1
  obtain ⟨p,h,m⟩ := mem_verts.mp (mem_filter.mp b).1
  obtain ⟨j,rfl⟩ := mem_corners.mp m
  have k := hit_adj (disjoint_left.mp (Q.apart i) h) j c
  have ti := Q.tag.mpr k
  have s : p ∈ contact Q.A (Q.T.set i) := mem_filter.mpr ⟨h,k⟩
  apply card_lt_card
  refine ⟨enclosed_sub ..,fun r => ?_⟩
  have l := (in_enclosed.mp (r s)).2
  have y : Wrapped (Q.A ∪ Q.T.set i) p := by
    intro u
    rcases mem_union.mp (l u) with g|g
    · exact mem_union_left _ g
    obtain ⟨t,ht⟩ := Q.T.at_all.mp g
    have et := Q.tag.mpr (degree_pos.mpr ⟨_,ht,show Adj p (p+dir u) from ⟨u,rfl⟩⟩)
    have := card_le_one.mp (Q.none_double a h) _ et _ ti
    subst t
    exact mem_union_right _ ht
  have bad := in_buried.mp (y.at_corner (mem_union_left _ h) j)
  rw [star_union (Q.apart i),in_apex.mp b,in_apex.mp d] at bad
  contradiction

theorem one_line_budget (a : Q.y=0) (n : i ∈ Q.near) :
    2*(Q.darkLine i).card+5*(if 2 ≤ Q.len i then 1 else 0) ≤
      3*lengthT Q.core (Q.T.set i) := by
  have b := Q.outside_line a n
  rw [Q.length_core a]
  have c : (Q.darkLine i).card=0 ∨ 3 ≤ Q.len i := by
    rcases (Q.darkLine i).eq_empty_or_nonempty with t|⟨p,m⟩
    · exact .inl (card_eq_zero.mpr t)
    · exact .inr (Q.three_contacts m)
  split <;> omega

theorem line_budget (a : Q.y=0) :
    2*(∑ i ∈ Q.near, (Q.darkLine i).card)+5*Q.lines ≤ 3*Q.extent := by
  have t := sum_le_sum (s:=Q.near) (fun i m => Q.one_line_budget a m)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← count_sum,← mul_sum] at t
  exact t

end Sector
end Hex.Honey
