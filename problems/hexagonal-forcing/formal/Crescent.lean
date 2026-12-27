import ZeroArea
/-! The new cells obtained by adding a neighbour to a core. -/
namespace Hex.Honey
open Finset
variable {A U : Finset Pt} {p x u v : Pt}

def front (x p : Pt) := nbr p \ wheel x

theorem front_eq (p : Pt) (i : I) :
    front (p+dir i) p={p+dir (i+2),p+dir (i+3),p+dir (i+4)} := by
  ext u
  simp only [front,mem_sdiff,mem_nbr,wheel,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    simp only [adjacent_dir,add_right_inj,dir_inj.eq_iff] at h ⊢
    exact (show ∀ i j : I, ¬(j=i ∨ i+1=j ∨ j+1=i) → j=i+2 ∨ j=i+3 ∨ j=i+4
      by decide +kernel) i j h
  · rintro (rfl|rfl|rfl) <;> refine ⟨⟨_,rfl⟩,?_⟩ <;>
      simp only [adjacent_dir,add_right_inj,dir_inj.eq_iff] <;>
      revert i <;> decide +kernel

theorem front_size (a : Adj x p) : (front x p).card=3 := by
  obtain ⟨i,rfl⟩ := a.symm
  obtain ⟨e,h,g⟩ := (show ∀ i : I, i+2 ≠ i+3 ∧ i+2 ≠ i+4 ∧ i+3 ≠ i+4 by decide +kernel) i
  simp [front_eq,dir_inj.eq_iff,e,h,g]

theorem span_line {a b c : Pt} (x : a ≠ b) (y : a ≠ c) (z : b ≠ c) (n : ¬ Adj a c) :
    spanE {a,b,c} ≤ 2 := by
  let S : Finset Pt := {a,b,c}
  have sub (v) : nbr v ∩ S ⊆ S.erase v := fun t m =>
    mem_erase.mpr ⟨(mem_nbr.mp (mem_inter.mp m).1).ne.symm,(mem_inter.mp m).2⟩
  have f : degreeA S b ≤ 2 := by
    rw [degree_nbr]
    exact (card_le_card (sub b)).trans (by simp [S,x,y,z])
  have g (u v : Pt) (e : S={u,b,v}) (t : ¬Adj u v) : degreeA S u ≤ 1 := by
    rw [degree_nbr]
    have r : nbr u ∩ S ⊆ {b} := by
      intro w m
      obtain ⟨a,d⟩ := mem_inter.mp m
      have q := mem_nbr.mp a
      rw [e,mem_insert,mem_insert,mem_singleton] at d
      rcases d with rfl|rfl|rfl
      · exact (q.ne rfl).elim
      · exact mem_singleton_self _
      · exact (t q).elim
    exact (card_le_card r).trans_eq (card_singleton _)
  have l := g a c rfl n
  have r := g c a (by ext w;simp [S,or_comm,or_left_comm]) (fun h => n h.symm)
  have m : (∑ p ∈ ({a,b,c} : Finset Pt), degreeA S p)=2*spanE {a,b,c} := degree_internal S
  rw [sum_insert (by simp [x,y]),sum_pair z] at m
  omega

theorem front_span (a : Adj x p) : spanE (front x p) ≤ 2 := by
  obtain ⟨i,rfl⟩ := a.symm
  clear a
  rw [front_eq]
  apply span_line <;> simp only [ne_eq,add_right_inj,dir_inj.eq_iff,adjacent_dir] <;>
    revert i <;> decide +kernel

theorem in_wheel : u ∈ wheel x ↔ u=x ∨ Adj x u := by simp [wheel]
theorem wheel_swell (m : x ∈ A) : wheel x ⊆ swell A := by
  intro u h
  rcases in_wheel.mp h with rfl|g
  · exact mem_union_left _ m
  · exact neighbour_swell m g

theorem swell_step (m : x ∈ A) (a : Adj x p) :
    swell (insert p A)=front x p ∪ swell A := by
  ext u
  rw [in_swell,mem_union,front,mem_sdiff,mem_nbr,in_swell]
  simp only [mem_insert]
  constructor
  · rintro ((rfl|h)|⟨q,rfl|h,b⟩)
    · exact .inr (.inr ⟨x,m,a⟩)
    · exact .inr (.inl h)
    · by_cases h : u ∈ wheel x
      · exact .inr (in_swell.mp (wheel_swell m h))
      exact .inl ⟨b,h⟩
    · exact .inr (.inr ⟨_,h,b⟩)
  rintro (⟨b,_⟩|h|⟨q,h,b⟩)
  · exact .inr ⟨p,.inl rfl,b⟩
  · exact .inl (.inr h)
  · exact .inr ⟨q,.inr h,b⟩

theorem span_sum (d : Disjoint U A) :
    spanE (U ∪ A)+spanE U=spanE A+∑ x ∈ U, degreeA (U ∪ A) x := by
  have t (x) : degreeA (U ∪ A) x=degreeA U x+degreeA A x := by
    rw [degree_nbr,degree_nbr,degree_nbr,inter_union_distrib_left,
      card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)]
  simp only [t,sum_add_distrib,degree_internal,degree_cross d]
  have := per_all A
  have := per_all U
  have u := per_all (U ∪ A)
  rw [card_union_of_disjoint d] at u
  have := join_per d
  omega

end Hex.Honey
