import NinthBalance

/-! With no positive defect, the nine has three regions. Sort the two
leaves by arity. There are exactly four possible ordered profiles. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

def NineWidths (a b c : ℕ) :=
  (a=4 ∧ b=10 ∧ c=6) ∨ (a=4 ∧ b=8 ∧ c=8) ∨
  (a=6 ∧ b=8 ∧ c=6) ∨ (a=8 ∧ b=6 ∧ c=6)

def NineFlat (j i r : D.Area) (t u : D.Gate) :=
  D.JoinAt j i t ∧ D.JoinAt j r u ∧ t≠u ∧ t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j ∧
    (D.figures j).D=0 ∧ (D.figures i).D=0 ∧ (D.figures r).D=0 ∧
    2*D.gap j+4=(D.figures j).q ∧ 2*D.gap i+6=(D.figures i).q ∧
    2*D.gap r+6=(D.figures r).q ∧ NineWidths (D.figures j).q (D.figures i).q (D.figures r).q

theorem two_joint_centre (hk : 3≤k) (a : Optimal D.A k) (c : 2<Fintype.card D.Area)
    (d : D.forks 3=∅) : ∃ j, 1<(D.joint j).card := by
  by_contra! e
  have h := sum_congr (s₁:=univ) rfl fun i _ => D.local_surplus hk a (by omega) i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at h
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  have b := sum_le_sum (s:=univ) fun i _ => e i
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at b
  have v := D.total_surplus hk a (by omega)
  rw [d,card_empty] at v
  omega

theorem flat_frame_order (a : Optimal D.A 9) (b : D.Binary) (d : ∀ i, (D.figures i).D=0)
    (p : D.JoinAt j i t) (q : D.JoinAt j r u) (ne : t≠u) (m : i≠r)
    (w : ({i,r,j} : Finset D.Area)=univ) (s : (D.figures r).q≤(D.figures i).q) :
    D.NineFlat j i r t u := by
  have hk : 3≤9 := by decide
  obtain ⟨l,x⟩ := D.binary_leaf_flat hk a b p.own (d i)
  obtain ⟨v,y⟩ := D.binary_leaf_flat hk a b q.own (d r)
  have lt := D.joint_sum_two hk a b (by simp [p.own]) p.joint p.sep
  have ru := D.joint_sum_two hk a b (by simp [q.own]) q.joint q.sep
  have o : D.joint j={t,u} := by
    have c : Fintype.card D.Area=3 := D.area_count_flat hk a d
    have z := (D.centre_charge (by decide)
      (show Lower (OrderStates D.le) 9 from a.2.2.1 ▸ D.firm (witness_iff D.A))
      (D.clean_min a.2.2.1 a.2.2.2).2.1).2.2
    rw [c,← w,sum_insert (by simp [m,p.sep]),sum_insert (by simp [q.sep]),sum_singleton,
      p.own,q.own,card_singleton,card_singleton] at z
    symm
    exact eq_of_subset_of_card_le (insert_subset p.joint (singleton_subset_iff.mpr q.joint))
      (by rw [card_insert_of_notMem (by simp [ne]),card_singleton];omega)
  have z := D.joint_cost_two hk a o ne
  rw [demand,d j] at z
  have ends := D.nine_ends a
  rw [D.area_count_flat hk a d,← w,sum_insert (by simp [m,p.sep]),
    sum_insert (by simp [q.sep]),sum_singleton] at ends
  have := D.fee_cast hk a i
  have := D.fee_cast hk a r
  have := D.fee_cast hk a j
  refine ⟨p,q,ne,mem_filter.mpr ⟨p.joint,by omega⟩,mem_filter.mpr ⟨q.joint,by omega⟩,
    d j,d i,d r,by omega,by omega,by omega,?_⟩
  unfold NineWidths
  omega

theorem ninth_flat (a : Optimal D.A 9) (x : D.forks 3=∅) (d : ∀ i, (D.figures i).D=0) :
    ∃ j i r t u, D.NineFlat j i r t u := by
  have c : Fintype.card D.Area=3 := D.area_count_flat (by decide) a d
  have b := D.binary_of_no_triples (by decide) a x
  obtain ⟨j,m⟩ := D.two_joint_centre (by decide) a (by omega) x
  obtain ⟨t,v,u,z,ne⟩ := one_lt_card.mp m
  obtain ⟨i,r,p,q,n,w⟩ := D.join_two (by decide) a c v z ne
  rcases le_total (D.figures r).q (D.figures i).q with e|e
  · exact ⟨_,_,_,_,_,D.flat_frame_order a b d p q ne n w e⟩
  exact ⟨_,_,_,_,_,D.flat_frame_order a b d q p ne.symm n.symm (by rwa [insert_comm]) e⟩

end Hex.Honey.World
