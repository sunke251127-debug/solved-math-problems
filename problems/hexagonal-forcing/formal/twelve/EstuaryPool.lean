import EstuaryNumber

/-! All rolls consistent with total area, number of ports, total defect and total fee cover the genuine optima. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

theorem number_options (hk : 3≤k) (a : Optimal D.A k) :
    ∃ d ∈ [0,1,2], Fintype.card D.Area=2*((k-3)/4)+1+d := by
  by_cases h : ∀ i, (D.figures i).D=0
  · exact ⟨0,by simp,D.area_count_flat hk a h⟩
  push Not at h
  obtain ⟨i,g⟩ := h
  refine ⟨(D.figures i).D,?_,D.trine_populations hk a (Nat.pos_of_ne_zero g)⟩
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem assigned (hk : 3≤k) (a : Optimal D.A k) :
    ∃ p ∈ possible k, ∃ P : Numbering D (widths p), Assigned P := by
  have inc : ∀ x ∈ pool D, x ∈ labelsFor ((k-3)%4) := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    refine List.mem_flatMap.mpr ⟨_,(labels D hk a i).1,List.mem_map.mpr
      ⟨D.fee i,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,decide_eq_true (tariff D hk a i)⟩,rfl⟩⟩
    have := D.fee_rest hk a i
    omega
  obtain ⟨l,_,e⟩ := collect inc
  have s : l ⊆ labelsFor ((k-3)%4) := by
    intro i m
    exact inc _ (by rw [← e];exact Multiset.mem_coe.mpr m)
  have b : (l.map Prod.snd).sum=(k-3)%4 := by
    rw [← Multiset.sum_coe,← Multiset.map_coe,e,pool,Multiset.map_map]
    exact D.sum_fee hk a
  obtain ⟨d,t,z⟩ := number_options hk a
  obtain ⟨p,r,w⟩ := distribute ((lengths e).trans z) s b
  have g := (Multiset.coe_eq_coe.mpr w).trans e
  exact ⟨p,List.mem_flatMap.mpr ⟨d,t,List.mem_filter.mpr ⟨r,decide_eq_true (size_test hk a g)⟩⟩,
    arranged g⟩

end Estuary

end Hex.Honey.Books
