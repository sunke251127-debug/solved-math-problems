import Ascent.StructureTransition
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Union

namespace Ascent

open Classical in
noncomputable def lowBlocks (b L : Nat) : Finset (List Nat) :=
  ((Finset.univ : Finset (Fin L → Fin (b+1))).image
    (fun f => List.ofFn (fun i => (f i).val))).filter (fun w => AvoidsABA (b::w))

theorem mem_lowBlocks {b L : Nat} {w : List Nat} :
    w ∈ lowBlocks b L ↔ w.length = L ∧ (∀ x ∈ w, x ≤ b) ∧ AvoidsABA (b::w) := by
  classical
  constructor
  · intro h
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨List.length_ofFn,?_,ha⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Nat.le_of_lt_succ (f i).isLt
  · rintro ⟨rfl,hw,ha⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(fun i => ⟨w.get i, Nat.lt_succ_of_le
      (hw _ (List.get_mem _ _))⟩),Finset.mem_univ _,?_⟩,ha⟩
    exact List.ofFn_get w

private theorem within_low {p u : Nat} {w : List Nat} (h : ∀ x ∈ w, x ≤ u) :
    WithinBound p u w := by
  induction w generalizing p u with
  | nil => trivial
  | cons x s ih =>
    exact ⟨h x (by simp), ih (fun y hy => (h y (by simp [hy])).trans (Nat.le_add_right _ _))⟩

private theorem split_at_record (b : Nat) (w : List Nat) :
    (∀ x ∈ w, x ≤ b) ∨ ∃ u j s, (∀ x ∈ u, x ≤ b) ∧ w = u ++ (b+(j+1))::s := by
  induction w with
  | nil => simp
  | cons x t ih =>
    by_cases hx : x ≤ b
    · rcases ih with h | ⟨u,j,s,h,he⟩
      · exact Or.inl (by simpa [hx] using h)
      · exact Or.inr ⟨x::u,j,s,by simpa [hx] using h,by simp [he]⟩
    · exact Or.inr ⟨[],x-b-1,t,by simp,by simp; omega⟩

/-- Descend only at the first new record. b and e are the entire boundary
    state. Each child has strictly fewer unread positions. -/
noncomputable def recordWords (L b e : Nat) : Finset (List Nat) :=
  lowBlocks b L ∪ (Finset.range L).attach.biUnion (fun i =>
    (lowBlocks b i.val).biUnion (fun u =>
      (Finset.range (e+ascents (b::u))).biUnion (fun j =>
        let S := nextAlphabet b (j+1) u
        (recordWords (L-(i.val+1)) S.card (e+ascents (b::u)+1-(j+1))).image
          (fun v => u ++ (b+(j+1)) :: v.map (recordLabel S (b+(j+1)))))))
termination_by L
decreasing_by have := Finset.mem_range.mp i.property; omega

theorem mem_recordWords (L b e : Nat) (w : List Nat) :
    w ∈ recordWords L b e ↔ w.length = L ∧ CanonicalSuffix b e w := by
  classical
  induction L using Nat.strong_induction_on generalizing b e w with
  | h L ih =>
    rw [recordWords,Finset.mem_union]
    constructor
    · rintro (low | high)
      · obtain ⟨hl,hm,ha⟩ := mem_lowBlocks.mp low
        exact ⟨hl,ha,within_low (fun x hx => (hm x hx).trans (Nat.le_add_right _ _))⟩
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp high
        obtain ⟨u,hu,hj⟩ := Finset.mem_biUnion.mp hi
        obtain ⟨j,hjump,hmapped⟩ := Finset.mem_biUnion.mp hj
        dsimp only at hmapped
        obtain ⟨v,htail,rfl⟩ := Finset.mem_image.mp hmapped
        obtain ⟨hlu,hmu,hau⟩ := mem_lowBlocks.mp hu
        have hii := Finset.mem_range.mp i.property
        obtain ⟨hlv,hcv⟩ := (ih (L-(i.val+1)) (by omega) _ _ v).mp htail
        have hsmall : ∀ x ∈ nextAlphabet b (j+1) u, x < b+(j+1) :=
          fun _ h => Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
        refine ⟨by simp [hlu,hlv]; omega, (canonical_block_step_iff (Nat.zero_lt_succ j) hmu).mpr ?_⟩
        refine ⟨hau,Finset.mem_range.mp hjump, v,⟨hcv,rfl⟩,?_⟩
        intro t ht
        exact List.map_injective_iff.mpr (recordLabel_strictMono hsmall).injective ht.2
    · rintro ⟨hl,h⟩
      rcases split_at_record b w with hlow | ⟨u,j,s,hmu,rfl⟩
      · exact Or.inl (mem_lowBlocks.mpr ⟨hl,hlow,h.1⟩)
      · have hi : u.length < L := by
          have hn := hl
          simp only [List.length_append,List.length_cons] at hn
          omega
        obtain ⟨hau,hj,v,⟨hv,he⟩,_⟩ := (canonical_block_step_iff (Nat.zero_lt_succ j) hmu).mp h
        let i : {i // i ∈ Finset.range L} := ⟨u.length, Finset.mem_range.mpr hi⟩
        apply Or.inr
        apply Finset.mem_biUnion.mpr
        refine ⟨i,Finset.mem_attach _ _,Finset.mem_biUnion.mpr ⟨u,
          mem_lowBlocks.mpr ⟨rfl,hmu,hau⟩,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩⟩⟩
        apply Finset.mem_image.mpr
        refine ⟨v,(ih _ (by dsimp [i]; omega) _ _ _).mpr ⟨?_,hv⟩,by rw [he]⟩
        have hvs := congrArg List.length he
        simp only [List.length_map] at hvs
        simp only [List.length_append,List.length_cons] at hl
        dsimp [i]; omega

end Ascent
