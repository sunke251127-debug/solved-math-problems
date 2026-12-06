import Ascent.RecordDP
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.SetTheory.Cardinal.Finite

namespace Ascent

private abbrev Jump := Σ _ : Nat, Σ _ : List Nat, Σ _ : Nat, List Nat

private noncomputable def jumps (L b e : Nat) : Finset Jump :=
  (Finset.range L).sigma (fun i => (lowBlocks b i).sigma (fun u =>
    (Finset.range (e+ascents (b::u))).sigma (fun j =>
      recordWords (L-(i+1)) (nextAlphabet b (j+1) u).card (e+ascents (b::u)+1-(j+1)))))

private noncomputable def render (b : Nat) : List Nat ⊕ Jump → List Nat
  | .inl u => u
  | .inr ⟨_,u,j,v⟩ => u ++ (b+(j+1)) :: v.map (recordLabel (nextAlphabet b (j+1) u) (b+(j+1)))

private theorem take_low_record (u : List Nat) (b j : Nat) (s : List Nat)
    (h : ∀ x ∈ u, x ≤ b) :
    (u ++ (b+(j+1))::s).takeWhile (fun x => decide (x ≤ b)) = u := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem render_injective (L b e : Nat) :
    Set.InjOn (render b) ↑((lowBlocks b L).disjSum (jumps L b e)) := by
  intro a ha a' ha' he
  cases a with
  | inl u =>
    have hu := (mem_lowBlocks.mp (Finset.inl_mem_disjSum.mp ha)).2.1
    cases a' with
    | inl v => exact congrArg Sum.inl he
    | inr v =>
      obtain ⟨i,v,j,s⟩ := v
      change u = v ++ (b+(j+1)) :: _ at he
      have := hu (b+(j+1)) (by rw [he]; simp)
      omega
  | inr a =>
    obtain ⟨i,u,j,s⟩ := a
    have hu := Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ha)).2
    obtain ⟨hli,hmu,_⟩ := mem_lowBlocks.mp hu.1
    cases a' with
    | inl v =>
      have hv := (mem_lowBlocks.mp (Finset.inl_mem_disjSum.mp ha')).2.1
      change u ++ (b+(j+1)) :: _ = v at he
      have := hv (b+(j+1)) (by rw [← he]; simp)
      omega
    | inr a' =>
      obtain ⟨i',v,j',s'⟩ := a'
      have hv := Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ha')).2
      obtain ⟨hlv,hmv,_⟩ := mem_lowBlocks.mp hv.1
      simp only [render] at he
      have h := congrArg (List.takeWhile (fun x : Nat => decide (x ≤ b))) he
      rw [take_low_record _ _ _ _ hmu,take_low_record _ _ _ _ hmv] at h
      change u = v at h
      change u.length = i at hli
      change v.length = i' at hlv
      subst v
      simp only [List.append_cancel_left_eq,List.cons.injEq,Nat.add_left_cancel_iff,
        Nat.add_right_cancel_iff] at he
      obtain ⟨rfl,hs⟩ := he
      have hsmall : ∀ x ∈ nextAlphabet b (j+1) u, x < b+(j+1) :=
        fun _ h => Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
      have hss := List.map_injective_iff.mpr (recordLabel_strictMono hsmall).injective hs
      subst_vars
      rfl

private theorem recordWords_image (L b e : Nat) :
    recordWords L b e = ((lowBlocks b L).disjSum (jumps L b e)).image (render b) := by
  ext w
  rw [recordWords]
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_image,Finset.mem_attach,true_and]
  constructor
  · rintro (h | ⟨i,u,hu,j,hj,v,hv,rfl⟩)
    · exact ⟨.inl w,Finset.inl_mem_disjSum.mpr h,rfl⟩
    · exact ⟨.inr ⟨i.val,u,j,v⟩,Finset.inr_mem_disjSum.mpr
        (Finset.mem_sigma.mpr ⟨i.property,Finset.mem_sigma.mpr ⟨hu,Finset.mem_sigma.mpr ⟨hj,hv⟩⟩⟩),rfl⟩
  · rintro ⟨v,h,rfl⟩
    cases v with
    | inl w => exact Or.inl (Finset.inl_mem_disjSum.mp h)
    | inr t =>
      obtain ⟨i,u,j,v⟩ := t
      obtain ⟨hi,h⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp h)
      obtain ⟨hu,h⟩ := Finset.mem_sigma.mp h
      obtain ⟨hj,hv⟩ := Finset.mem_sigma.mp h
      exact Or.inr ⟨⟨i,hi⟩,u,hu,j,hj,v,hv,rfl⟩

/-- Numerical recurrence on the two record statistics. The sum is over
    admissible first blocks, with a separate term for stopping at the block. -/
theorem record_card_step (L b e : Nat) :
    (recordWords L b e).card = (lowBlocks b L).card +
      ∑ i ∈ Finset.range L, ∑ u ∈ lowBlocks b i, ∑ j ∈ Finset.range (e+ascents (b::u)),
        (recordWords (L-(i+1)) (nextAlphabet b (j+1) u).card (e+ascents (b::u)+1-(j+1))).card := by
  conv_lhs => rw [recordWords_image,Finset.card_image_iff.mpr (render_injective L b e)]
  simp only [Finset.card_disjSum,jumps,Finset.card_sigma]

theorem record_sum_step (L b e : Nat) (f : List Nat → Nat) :
    (∑ w ∈ recordWords L b e, f w) = (∑ u ∈ lowBlocks b L, f u) +
      ∑ i ∈ Finset.range L, ∑ u ∈ lowBlocks b i, ∑ j ∈ Finset.range (e+ascents (b::u)),
        ∑ v ∈ recordWords (L-(i+1)) (nextAlphabet b (j+1) u).card (e+ascents (b::u)+1-(j+1)),
          f (u ++ (b+(j+1)) :: v.map (recordLabel (nextAlphabet b (j+1) u) (b+(j+1)))) := by
  conv_lhs => rw [recordWords_image, Finset.sum_image (render_injective L b e)]
  rw [Finset.sum_disjSum]
  simp only [jumps,Finset.sum_sigma,render]

/-- At a real record, the cardinal on the left refers directly to the original
    ascent bound and both four-term subsequence prohibitions. -/
theorem actual_record_count {p : List Nat} {M e : Nat} (h1 : 1 ∈ p)
    (hM : ∀ x ∈ 0::p, x < M) (hp : Avoids (0::p))
    (hW : AscentWord ((0::p) ++ [M])) (hcap : cap ((0::p) ++ [M]) = M+e)
    (L : Nat) :
    Nat.card {s : List Nat // (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s))
      ∧ s.length = L} = (recordWords L (smallerAvailable M (0::p).toFinset).card e).card := by
  let b := (smallerAvailable M (0::p).toFinset).card
  let E : {v : List Nat // CanonicalSuffix b e v ∧ v.length = L} ≃ ↥(recordWords L b e) :=
    Equiv.subtypeEquivRight (fun v => by rw [mem_recordWords]; tauto)
  exact (Nat.card_congr ((recordSuffixEquiv h1 hM hp hW hcap L).symm.trans E)).trans
    (by simp [b])

end Ascent
