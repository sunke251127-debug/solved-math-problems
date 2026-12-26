import Patterns.FiniteAxisSlots

/-!
# Monotonicity of the count

Increasing the test length N can move a return to the right or
merge it with another, but cannot increase the number of gaps marked
by the same shorter witnesses. Increasing M or the weight horizon
can only add marks.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

variable {P K M N L : ℕ} {U V : ℝ}

theorem older (hp : 1 ≤ P) (hk : 1 ≤ K) (hm : M ≤ L) (hn : L ≤ N) :
    ∀ t ∈ marks P K M N U, ∃ s ∈ marks P K M L U, s ≤ t ∧
      ∀ u ∈ marks P K M N U, s ≤ u → t ≤ u := by
  rintro t ⟨ht,he,x,hx,hxt,hf,hh⟩
  obtain ⟨s,hs,hxs,hst,_⟩ := next_mark hp hk hm hx hxt ht hf (mt (extend_failure hn) he)
  refine ⟨s,hs,hst,?_⟩
  intro u hu hsu
  exact le_of_not_gt fun hut => hu.2.1 (hh u ⟨hxs.trans_le hsu,hut⟩)

theorem fewer (hp : 1 ≤ P) (hk : 1 ≤ K) (hm : M ≤ L) (hn : L ≤ N) (U : ℝ) :
    (marks P K M N U).ncard ≤ (marks P K M L U).ncard := by
  classical
  choose! g hg using older (U:=U) hp hk hm hn
  apply ncard_le_ncard_of_injOn g (fun _ ht => (hg _ ht).1) _ (marks_finite hp hk hm U)
  intro t ht u hu he
  exact le_antisymm ((hg t ht).2.2 u hu (he.le.trans (hg u hu).2.1))
    ((hg u hu).2.2 t ht (he.ge.trans (hg t ht).2.1))

theorem more (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ L) (hn : L ≤ N) (hu : U ≤ V) :
    (marks P K M N U).ncard ≤ (marks P K L N V).ncard := by
  refine ncard_le_ncard ?_ (marks_finite hp hk hn V)
  rintro t ⟨ht,he,x,hx,hxt,hf,hh⟩
  exact ⟨ht.trans hu,he,x,hx,hxt,extend_failure hl hf,hh⟩

theorem stable_count (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (U : ℝ) :
    ∃ L ≥ M, ∀ N ≥ L, (marks P K M N U).ncard = (marks P K M L U).ncard := by
  let A (n : ℕ) := (marks P K M n U).ncard
  let S := A '' Ici M
  have hs : S.Nonempty := ⟨A M,mem_image_of_mem A (mem_Ici.mpr le_rfl)⟩
  obtain ⟨L,hl,he⟩ := Nat.sInf_mem hs
  refine ⟨L,hl,?_⟩
  intro N hn
  refine (fewer hp hk hl hn U).antisymm ?_
  exact he.le.trans (Nat.sInf_le (mem_image_of_mem A (show N ∈ Ici M from le_trans hl hn)))

end Patterns.Weighted.FiniteAxis
