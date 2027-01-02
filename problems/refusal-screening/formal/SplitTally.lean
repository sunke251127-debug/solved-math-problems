import SplitTicket

/-! Counting weights twice and evaluating the total charge. -/
namespace Screening.Split.Wide
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

def tally (E : Fam α) (T : Finset α) (m : Finset α → ℕ) (i : α) : ℚ :=
  2*(∑ y ∈ row E T i, (m {i,y}:ℚ)) + (∑ k ∈ inside E T i, (m {i,k}:ℚ))

def bill (T : Finset α) (m : Finset α → ℕ) (e : Finset α) : ℚ :=
  if e ⊆ T then (m e:ℚ) else 2*m e

theorem by_row (c : PairCover E T) (it : i ∈ T) (m : Finset α → ℕ) :
    tally E T m i = ∑ e ∈ incident E i, bill T m e := by
  have sub (j : α) : ({i,j} : Finset α) ⊆ T ↔ j ∈ T :=
    ⟨fun h => h (by simp),fun jt => insert_subset it (singleton_subset_iff.mpr jt)⟩
  rw [by_nbr c]
  have z : (nbr E i).filter (fun x => x ∈ T) = inside E T i := by ext; simp [inside]
  have v : (nbr E i).filter (fun x => x ∉ T) = row E T i := by ext; simp [row]
  rw [← sum_filter_add_sum_filter_not (nbr E i) (· ∈ T),z,v,add_comm,tally,mul_sum]
  congr 1
  · exact sum_congr rfl fun y ym => by simp [bill,sub,(mem_sdiff.mp ym).2]
  · exact sum_congr rfl fun y ym => by simp [bill,sub,(mem_inter.mp ym).2]

theorem twice (c : PairCover E T) (m : Finset α → ℕ) :
    (∑ i ∈ T, tally E T m i) = 2*∑ e ∈ E, (m e:ℚ) := by
  calc
    _ = ∑ i ∈ T, ∑ e ∈ incident E i, bill T m e :=
      sum_congr rfl fun _ it => by_row c it m
    _ = _ := by
      simp_rw [incident, sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun e em => ?_
      have eq : T.filter (fun i => i ∈ e) = e ∩ T := by ext; simp [and_comm]
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
      obtain ⟨z,i,it,ie⟩ := c e em
      obtain ⟨j,_,rfl⟩ := pair_at c em ie
      have ne := distinct c em
      have sub : ({i,j} : Finset α) ⊆ T ↔ j ∈ T :=
        ⟨fun h => h (by simp),fun jt => insert_subset it (singleton_subset_iff.mpr jt)⟩
      by_cases a : j ∈ T
      · rw [inter_eq_left.mpr (sub.mpr a),z,bill,if_pos (sub.mpr a)]
        norm_num
      · have v : ({i,j} : Finset α) ∩ T = {i} := by
          ext x
          simp only [mem_inter,mem_insert,mem_singleton]
          by_cases b : x=i
          · simp [b,it]
          · by_cases d : x=j
            · simp [d,a,ne.symm]
            · simp [d,b]
        rw [v,card_singleton,bill,if_neg (mt sub.mp a)]
        norm_num

theorem all_adj (c : PairCover E T) (i : α) (s : ℕ) :
    (∑ j ∈ T.erase i, adj E T s i j) =
    2*(∑ j ∈ T.erase i, diff E T j i)/T.card +
      (∑ j ∈ inside E T i, -diff E T j i) +
      ∑ j ∈ absent E T i, (2*benefit E T i j + crossings E T i j - (s+2-width E T i)) := by
  unfold adj
  simp_rw [div_eq_mul_inv]
  rw [sum_add_distrib,← sum_mul,← mul_sum,add_assoc]
  congr 1
  have dis : Disjoint (inside E T i) (absent E T i) :=
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).1)
  rw [partition c i,sum_union dis]
  congr 1
  · exact sum_congr rfl fun j jm => if_pos (mem_inter.mp jm).1
  · exact sum_congr rfl fun j jm => if_neg (mem_sdiff.mp jm).2

theorem one_row (c : PairCover E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (it : i ∈ T) :
    tally E T m i + 2*((supp E \ T).card:ℚ)/T.card ≤
    2*curve T.card (s+2) (width E T i) + ∑ j ∈ T.erase i, adj E T s i j := by
  have a := outer c w bud i
  have b := inner c w bud i
  have z := div_le_div_of_nonneg_right (support_sum c i)
    (show 0 ≤ (T.card:ℚ) by positivity)
  have n : ((absent E T i).card:ℚ)+(inside E T i).card+1 = T.card := by
    unfold inside; exact_mod_cast missing_in c it
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  rw [tally,all_adj c i,curve,sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_add_distrib,← mul_sum]
  linear_combination 2*a + b + 2*z + (s+2-width E T i)*n

theorem one_ticket (c : PairCover E T) (w : Tests E C) (ht : 4 ≤ T.card)
    (bud : ∀ e ∈ E, (C e).card + m e ≤ T.card + s) (it : i ∈ T) :
    tally E T m i + 2*((supp E \ T).card:ℚ)/T.card ≤
    2*curve T.card (s+2) (best T.card s) + ∑ j ∈ T.erase i, ticket E T s i j := by
  have tq : (4:ℚ) ≤ T.card := by exact_mod_cast ht
  have ph : 0 < (T.card:ℚ)-1 := by linarith
  have p : ((T.erase i).card:ℚ)+1 = T.card := by exact_mod_cast card_erase_add_one it
  unfold ticket debit
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show ((T.erase i).card:ℚ)=T.card-1 by linarith,
    mul_div_cancel₀ _ ph.ne']
  linarith only [one_row c w bud it]

theorem total_ticket (h : Covered E T m (T.card+s)) (ht : 4 ≤ T.card) (hs : 1 ≤ s) :
    2*((Score E T m:ℚ)-target T.card s) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, ticket E T s i j := by
  obtain ⟨C,w,bud⟩ := choose_tests h
  have z := sum_le_sum (s:=T) fun i it => one_ticket h.shape w ht bud it
  rw [sum_add_distrib,twice h.shape,sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,
    nsmul_eq_mul] at z
  have nq : 0 < (T.card:ℚ) := by exact_mod_cast (by omega : 0 < T.card)
  rw [mul_div_cancel₀ _ nq.ne'] at z
  unfold Score
  push_cast
  linarith only [z,total_max (show 3 ≤ T.card by omega) hs]

end Screening.Split.Wide
