import SplitFilled

/-! A transversal omitting an indexed pair at the limiting budget
is unique. This applies to arbitrary transversals of the chosen fan. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

def proposal (X : Finset α) (P : Finset α → Finset α) (e : Finset α) :=
  (X \ e) ∪ P e

theorem miss_pair (h : Meets (fan X T P) S)
    (p : e ∈ eligible X T) (d : Disjoint e S) : P e ⊆ S := by
  intro y yp
  obtain ⟨u,m,uS⟩ := h _ (mem_fan.mpr ⟨e,p,y,yp,rfl⟩)
  rcases mem_insert.mp m with rfl|u'
  · exact uS
  · exact (disjoint_left.mp d u' uS).elim

theorem spoke_ne (yx : y ≠ x) (yz : y ≠ z) : ({x,y} : Finset α) ≠ {x,z} := by
  intro a
  have b : y ∈ ({x,z} : Finset α) := by rw [← a];simp
  simp [yx,yz] at b

theorem missed_points (a : Groups X T P m) (h : Meets (fan X T P) S)
    (xt : x ∈ T) (xn : x ∉ S) :
    ((X \ S).card-1)*m ≤ (S \ X).card := by
  let W := (X \ S).erase x
  let Q : α → Finset α := fun y => P {x,y}
  have pair (y : α) (p : y ∈ W) : ({x,y} : Finset α) ∈ eligible X T := by
    obtain ⟨n,q⟩ := mem_erase.mp p
    exact eligible_mk a.sub xt (mem_sdiff.mp q).1 (Ne.symm n)
  have sub : W.biUnion Q ⊆ S \ X := by
    intro v m'
    obtain ⟨y,p,u⟩ := mem_biUnion.mp m'
    have ny := (mem_sdiff.mp (mem_erase.mp p).2).2
    have d : Disjoint ({x,y} : Finset α) S := by
      refine disjoint_left.mpr fun w m b => ?_
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl <;> contradiction
    exact mem_sdiff.mpr ⟨miss_pair h (pair y p) d u,
        fun vX => disjoint_left.mp (a.away _ (pair y p)) vX u⟩
  have sep : (W : Set α).PairwiseDisjoint Q :=
    fun y p z q ne => a.diff _ (pair y p) _ (pair z q) (spoke_ne (mem_erase.mp p).1 ne)
  have sz (y : α) (p : y ∈ W) : (Q y).card=m := a.size _ (pair y p)
  have r := card_le_card sub
  rw [card_biUnion sep,sum_congr rfl sz,sum_const,Nat.nsmul_eq_mul] at r
  unfold W at r
  rwa [card_erase_of_mem (mem_sdiff.mpr ⟨a.sub xt,xn⟩)] at r

theorem proposed_size (a : Groups X T P m) (p : e ∈ eligible X T)
    (cost : X.card+m=K+2) : (proposal X P e).card=K := by
  obtain ⟨u,w,_⟩ := mem_eligible.mp p
  have q := card_le_card u
  unfold proposal
  rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset (a.away _ p)),
      card_sdiff_of_subset u,a.size e p]
  omega

theorem forced_proposal (a : Groups X T P m) (cost : X.card+m=K+2) (mp : 2 ≤ m)
    (p : e ∈ eligible X T) (h : Meets (fan X T P) S) (d : Disjoint e S) (k : S.card ≤ K) :
    S=proposal X P e := by
  obtain ⟨u,w,x,xe,xt⟩ := mem_eligible.mp p
  have n := missed_points a h xt (disjoint_left.mp d xe)
  have q : e ⊆ X \ S := fun y ym =>
    mem_sdiff.mpr ⟨u ym,disjoint_left.mp d ym⟩
  have low := card_le_card q
  have sx := card_sdiff_add_card_inter S X
  have xs := card_sdiff_add_card_inter X S
  rw [inter_comm] at xs
  have l : (X \ S).card ≤ 2 := by
    by_contra! l'
    have f := Nat.mul_le_mul_left ((X \ S).card-2) mp
    have mul : ((X \ S).card-1)*m = ((X \ S).card-2)*m+m := by
      rw [show (X \ S).card-1=(X \ S).card-2+1 by omega,add_mul,one_mul]
    omega
  have eq := eq_of_subset_of_card_le q (l.trans w.ge)
  have sub : X \ e ⊆ S := by
    intro y ym
    obtain ⟨yx,yn⟩ := mem_sdiff.mp ym
    by_contra bad
    exact yn (eq.symm ▸ mem_sdiff.mpr ⟨yx,bad⟩)
  symm
  apply eq_of_subset_of_card_le (union_subset sub (miss_pair h p d))
  exact k.trans (proposed_size a p cost).ge

end Screening.Split.Recovery
