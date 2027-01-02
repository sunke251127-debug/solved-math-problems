import SplitNeighbors

/-! Comparison of missing cover incidences with the cost used in
SplitSum. Minimum covers make every cover row nonempty. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}

theorem missing_in (c : PairCover E T) (xt : x ∈ T) :
    (absent E T x).card + (nbr E x ∩ T).card + 1 = T.card := by
  have n : x ∉ nbr E x := fun z => distinct c (adjacent.mp z) rfl
  have e : T.erase x ∩ nbr E x = nbr E x ∩ T := by
    ext y
    simp only [mem_inter,mem_erase]
    by_cases a : y=x
    · subst y; simp [n]
    · simp [a,and_comm]
  have h := card_sdiff_add_card_inter (T.erase x) (nbr E x)
  rw [e] at h
  rw [absent,h,card_erase_add_one xt]

theorem missing_out (c : PairCover E T) (xt : x ∉ T) :
    (absent E T x).card + (nbr E x).card = T.card := by
  have a : nbr E x ⊆ T := fun _ m => other_side c (adjacent.mp m) xt
  rw [absent,erase_eq_of_notMem xt,card_sdiff_add_card_eq_card a]

theorem inside_charge (c : PairCover E T) (xt : x ∈ T) :
    need E T x = ((absent E T x).card:ℚ)/(nbr E x).card := by
  have a : (∑ e ∈ incident E x, charge T e x) = ((nbr E x ∩ T).card:ℚ) := by
    rw [by_nbr c]
    have f : (nbr E x).filter (· ∈ T) = nbr E x ∩ T := by ext; simp
    calc
      _ = ∑ y ∈ nbr E x, if y ∈ T then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro y _
        have z : ({x,y} : Finset α) ⊆ T ↔ y ∈ T := by
          exact ⟨fun h => h (by simp),fun m => insert_subset xt (singleton_subset_iff.mpr m)⟩
        simp [charge,xt,z]
      _ = _ := by rw [← sum_filter,f,sum_const,nsmul_eq_mul,mul_one]
  have h : ((absent E T x).card:ℚ)+(nbr E x ∩ T).card+1=T.card := by
    exact_mod_cast missing_in c xt
  rw [need,a,degree c,allot,if_pos xt]
  congr 1
  linarith

theorem outside_charge (c : PairCover E T) (xt : x ∉ T) :
    need E T x = 2*(((absent E T x).card:ℚ)/(nbr E x).card) := by
  have h : ((absent E T x).card:ℚ)+(nbr E x).card=T.card := by exact_mod_cast missing_out c xt
  unfold need allot
  rw [if_neg xt,by_nbr c,degree c]
  simp only [charge,if_neg xt,sum_const,nsmul_eq_mul]
  rw [← h]
  ring

theorem fresh (c : PairCover E T) (u : Minimum E T) (xt : x ∈ T) :
    ∃ y ∈ nbr E x, y ∉ T := by
  by_contra! h
  have z : Meets E (T.erase x) := by
    intro g m
    obtain ⟨a,b,v⟩ := (c g m).2
    by_cases ax : a=x
    · subst a
      obtain ⟨y,p,rfl⟩ := pair_at c m v
      exact ⟨y,p,mem_erase.mpr ⟨(distinct c m).symm,h y (adjacent.mpr m)⟩⟩
    · exact ⟨a,v,mem_erase.mpr ⟨ax,b⟩⟩
  exact (card_erase_lt_of_mem xt).not_ge (u.2 _ z)

theorem cost_data (c : PairCover E T) (u : Minimum E T) (m : e ∈ E) (xe : x ∈ e) :
    (absent E T x).card < T.card ∧
    T.card ≤ (nbr E x).card + (absent E T x).card := by
  by_cases h : x ∈ T
  · have z := missing_in c h
    obtain ⟨y,ym,n⟩ := fresh c u h
    have a : 0 < (nbr E x \ T).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨ym,n⟩⟩
    have b := card_sdiff_add_card_inter (nbr E x) T
    omega
  · have z := missing_out c h
    obtain ⟨y,_,rfl⟩ := pair_at c m xe
    have a : 0 < (nbr E x).card := card_pos.mpr ⟨y,adjacent.mpr m⟩
    omega

end Screening.Split.Ordering
