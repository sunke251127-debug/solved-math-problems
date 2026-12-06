import Ascent.FiberBound
import Ascent.RunPartition

namespace Ascent

open Classical in
noncomputable def chosenCode (w : List Nat) : List Layout.Mark :=
  if h : Nonempty (RunPartition w) then (Classical.choice h).code else []

/-- Uniform finite upper bound. All factors here count codes of real words. -/
theorem upper_count (n : Nat) (hn : 0 < n) :
    ∃ t ≤ n, A n ≤ 2^(6*n) * binBound n t := by
  classical
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (Finset.range (n+1)) (binBound n) ⟨0,by simp⟩
  have t_le : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hmax (u : Nat) (hu : u ≤ n) : binBound n u ≤ binBound n t :=
    hm u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))
  have hpos : 1 ≤ binBound n t := by simpa [binBound] using hmax n (le_refl _)
  let S := (words n).filter (fun w => Nonempty (RunPartition w))
  let R := words n \ S
  have hbin (w : List Nat) (hw : w ∈ R) : ∀ x ∈ w, x ≤ 1 := by
    obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_,h₁,h₂⟩ := mem_words_iff.mp ha
    intro x hx
    by_contra! hh
    exact hs (Finset.mem_filter.mpr ⟨ha,nonbinary_partition h₁ h₂ ⟨x,hx,hh⟩⟩)
  have hr : R.card ≤ (Layout.layouts n).card := by
    apply Finset.card_le_card_of_injOn (fun w => Layout.encode w [] [])
    · intro w hw
      apply Layout.mem_universe
      simpa [Layout.encode] using (mem_words_iff.mp (Finset.mem_sdiff.mp hw).1).1
    · intro u hu v hv he
      have h := congrArg Layout.head he
      simpa only [Layout.head_encode _ _ _ (hbin u hu),Layout.head_encode _ _ _ (hbin v hv)] using h
  let F := fun c => S.filter (fun w => chosenCode w = c)
  have hmap (w : List Nat) (hw : w ∈ S) : chosenCode w ∈ Layout.layouts n := by
    obtain ⟨hwn,hd⟩ := Finset.mem_filter.mp hw
    rw [chosenCode,dif_pos hd]
    exact Layout.mem_universe _ _ ((Classical.choice hd).code_length.trans (mem_words_iff.mp hwn).1)
  have cover : S ⊆ (Layout.layouts n).biUnion F := by
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨_,hmap w hw,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  have hfiber (c) : (F c).card ≤ binBound n t := by
    by_cases h : (F c).Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨hvS, hc⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvW, hvd⟩ := Finset.mem_filter.mp hvS
      let d := Classical.choice hvd
      have hvn := (mem_words_iff.mp hvW).1
      have H := same_code_bound d (F c) (by
        intro w hw
        obtain ⟨hwS,hcw⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwW,hwd⟩ := Finset.mem_filter.mp hwS
        obtain ⟨hwlen,ha,hf⟩ := mem_words_iff.mp hwW
        refine ⟨hwlen.trans hvn.symm,ha,hf,Classical.choice hwd,?_⟩
        have hsig := hcw.trans hc.symm
        simpa only [chosenCode,dif_pos hwd,dif_pos hvd] using hsig)
      rw [hvn] at H
      exact H.trans (hmax _ (Nat.sub_le _ _))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs : S.card ≤ (Layout.layouts n).card * binBound n t := calc
    _ ≤ _ := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Layout.layouts n, binBound n t := Finset.sum_le_sum fun c _ => hfiber c
    _ = _ := by simp
  have htotal : R.card + S.card = A n :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  refine ⟨t,t_le,?_⟩
  have hs' := hs.trans (Nat.mul_le_mul_right _ (Layout.universe_card n))
  have hr' := hr.trans (Layout.universe_card n)
  calc
    A n = _ := htotal.symm
    _ ≤ 2^(4*n) * binBound n t + 2^(4*n) * binBound n t :=
      Nat.add_le_add (hr'.trans (Nat.le_mul_of_pos_right _ hpos)) hs'
    _ = 2^(4*n+1) * binBound n t := by rw [pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Ascent
