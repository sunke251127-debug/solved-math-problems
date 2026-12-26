import Fringe
import LayerArea

namespace Hex.Honey
open Finset
variable {A S : Finset Pt}

/-- The triangle count around a nonempty set of enclosed cells.
The fringe contributes at least twelve additional incidences. -/
theorem buried_fringe (s : S ⊆ enclosed A A) (n : S.Nonempty) :
    2*S.card+4 ≤ (buried A).card ∧
      ((buried A).card ≤ 2*S.card+4 → S.card=1) := by
  have inside : S ⊆ A := s.trans (enclosed_sub ..)
  have cover : fringe S ⊆ A := by
    intro q m
    obtain ⟨⟨p,k,u⟩,_⟩ := in_coat.mp m
    exact (in_enclosed.mp (s k)).2.side u
  let f (p : Pt) := (corners p ∩ buried A).card
  have six0 (p) (m : p ∈ S) : f p=6 := by
    have c : corners p ⊆ buried A := by
      intro v h
      obtain ⟨i,rfl⟩ := mem_corners.mp h
      exact (in_enclosed.mp (s m)).2.at_corner (inside m) i
    rw [show f p=(corners p ∩ buried A).card from rfl,inter_eq_left.mpr c,corners_card]
  have near0 (q) (m : q ∈ fringe S) : 2 ≤ f q := by
    obtain ⟨⟨p,k,i,rfl⟩,_⟩ := in_coat.mp m
    have a := (in_enclosed.mp (s k)).2.at_corner (inside k)
    have l : corner p i ∈ corners (p+dir i) := (corner_cell ..).mpr (.inr (.inl rfl))
    have r : corner p (i-1) ∈ corners (p+dir i) := by
      rw [corner_cell,(show ∀ j : I, j-1+1=j by decide +kernel)]
      exact .inr (.inr rfl)
    exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨l,a i⟩,_,mem_inter.mpr ⟨r,a (i-1)⟩,
      fun h => (show ∀ j : I, j≠j-1 by decide +kernel) i (corner_inj p h)⟩
  have x := sum_le_sum near0
  have g := sum_le_sum_of_subset_of_nonneg (f:=f) (union_subset inside cover)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_union (coat_left S ∅),sum_congr rfl six0,sum_const,nsmul_eq_mul,Nat.cast_id] at g
  have l : (∑ p ∈ A, f p)=3*(buried A).card := buried_sum A
  rw [l] at g
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at x
  have u := fringe_min n
  unfold fringe at x u
  omega

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y)

/-- If a contact is surrounded then every convex terminal vertex incident
to it has two regional cells. Removing the exposed cells therefore leaves
a set whose terminal convex vertices are all bends of the full interface. -/
theorem terminal_bends {i : Y} (a : Q.y=0) :
    apex (Q.T.set i) ∩ verts (Q.darkLine i) ⊆ bends (Q.T.set i) Q.A := by
  intro v x
  obtain ⟨b,u⟩ := mem_inter.mp x
  obtain ⟨p,m,j⟩ := mem_verts.mp u
  obtain ⟨r,rfl⟩ := mem_corners.mp j
  obtain ⟨l,w⟩ := in_enclosed.mp m
  obtain ⟨h,ti⟩ := Q.tag_eq.mp l
  have y : Wrapped (Q.A ∪ Q.T.set i) p := by
    intro t
    rcases mem_union.mp (w t) with g|g
    · exact mem_union_left _ g
    obtain ⟨z,hz⟩ := Q.T.at_all.mp g
    have et := Q.tag.mpr (degree_pos.mpr ⟨_,hz,show Adj p (p+dir t) from ⟨t,rfl⟩⟩)
    have := card_le_one.mp (Q.none_double a h) _ et _ ti
    subst z
    exact mem_union_right _ hz
  have z := in_buried.mp (y.at_corner (mem_union_left _ h) r)
  rw [star_union (Q.apart i),in_apex.mp b] at z
  exact in_bends.mpr ⟨(mem_filter.mp b).1,by omega⟩

theorem endpoints {i : Y} (a : Q.y=0) (n : 2 ≤ Q.len i) :
    (Q.darkLine i).card+2 ≤ Q.len i := by
  have g : 0 < segs Q.A (Q.T.set i) :=
    (contact_pos (Q.apart _)).mp (Nat.lt_of_lt_of_le (by decide) n)
  have v := mixed_twice (Q.apart i)
  rw [Q.one i g] at v
  obtain ⟨z,x⟩ := card_pos.mp (show 0 < (apex Q.A ∩ apex (Q.T.set i)).card by
    change 0 < mix Q.A (Q.T.set i)
    omega)
  obtain ⟨b,d⟩ := mem_inter.mp x
  have f : z ∉ verts (Q.darkLine i) := by
    intro m
    have := (in_bends.mp (Q.terminal_bends a (mem_inter.mpr ⟨d,m⟩))).2
    rw [in_apex.mp b] at this
    contradiction
  have s : Q.darkLine i ⊆ Q.A := (enclosed_sub ..).trans (filter_subset ..)
  have e : lengthT (Q.darkLine i) (Q.T.set i)=(Q.darkLine i).card :=
    congrArg card (filter_true_of_mem fun _ m => (mem_filter.mp (in_enclosed.mp m).1).2)
  by_cases w : (Q.darkLine i).Nonempty
  · have p : 0 < segs (Q.T.set i) (Q.darkLine i) := by
      rw [segs_symm,← contact_pos ((Q.apart i).mono_left s),e]
      exact card_pos.mpr w
    have h := (Q.solid i).join_positive ((Q.apart i).mono_left s).symm p d f
    rw [join_symm] at h
    have h₁ := ((Q.regular i).restrict s).count.2.2
    rw [e] at h₁
    have h₂ := (Q.regular i).count.2.2
    rw [Q.one i g] at h₂
    have h₃ := along_formula (Q.apart i).symm
    rw [join_symm,Q.one i g] at h₃
    have h₄ : along (Q.T.set i) (Q.darkLine i) ≤ twice (Q.T.set i) Q.A :=
      card_le_card (Q.terminal_bends a)
    unfold len at *
    omega
  rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp w)]
  exact n

theorem dark_zero_gap (a : Q.y=0) (n : Q.dark.Nonempty) :
    2*Q.dark.card+3 ≤ Q.data.D := by
  have c := Q.dark_cover
  have l := Q.line_budget a
  have t := Q.expansion_gap a (n.mono fun _ m => Q.lies_inside m)
  by_cases h : (enclosed Q.core Q.core).Nonempty
  · have := (buried_fringe (Subset.refl _) h).1
    omega
  have z : (enclosed Q.core Q.core).card=0 :=
    card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨p,m⟩ := n
  have d : (Q.tags p).Nonempty := by
    by_contra v
    exact h ⟨_,Q.into_core m v⟩
  obtain ⟨i,u⟩ := d
  obtain ⟨b,w⟩ := in_enclosed.mp m
  have j : p ∈ Q.darkLine i := in_enclosed.mpr ⟨Q.tag_eq.mpr ⟨b,u⟩,w⟩
  have strong (v) (e : v ∈ Q.near) :
      2*(Q.darkLine v).card+4*(if 2 ≤ Q.len v then 1 else 0)+
        3*(if 3 ≤ Q.len v then 1 else 0) ≤ 3*lengthT Q.core (Q.T.set v) := by
    have u0 := Q.one_line_budget a e
    have g0 : 2 ≤ Q.len v → (Q.darkLine v).card+2 ≤ Q.len v := Q.endpoints a
    rw [Q.length_core a] at u0 ⊢
    split_ifs at * <;> omega
  have z0 := sum_le_sum strong
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      ← mul_sum,← count_sum,← count_sum] at z0
  have pos : 0 < (Q.near.filter (fun v => 3 ≤ Q.len v)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨Q.incident b u,Q.three_contacts j⟩⟩
  change _+4*Q.lines+_ ≤ 3*Q.extent at z0
  omega

theorem dark_gap (n : Q.dark.Nonempty) : 2*Q.dark.card+3 ≤ Q.data.D := by
  by_cases a : Q.y=0
  · exact Q.dark_zero_gap a n
  have e := Q.double_case a
  have h := Q.dark_cost n
  have b : Q.dark.card ≤ Q.A.card := card_le_card (enclosed_sub ..)
  have s := Q.area
  have r : 0<Q.dark.card := card_pos.mpr n
  have z : Q.data.D+7*Q.qnum=4*Q.x+6*Q.y+2*Q.z+10 := Q.data.budget_eq
  omega
end Sector
end Hex.Honey
