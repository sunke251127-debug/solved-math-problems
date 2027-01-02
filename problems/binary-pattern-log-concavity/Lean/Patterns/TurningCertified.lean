import Patterns.TurningLadder
import Mathlib.Data.List.Chain

/-!
# Counting the certified parameter pairs

The integer moment calculation treats each odd score j once. Here
we enumerate the original cutoffs K, so j-1 and j give separate
pairs. The final theorem includes existence of the critical weight
and applies to every split at that weight.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Axis Second

def certifiedPairs : List (ℕ × ℕ) :=
  ((List.range 30).flatMap fun i =>
    let b := if i ≤ 7 then 1 else 2
    (List.range (firstOddAtLeast (i+2) - b)).map fun p => (p+b,i+2)) ++
  (List.range 26).map (fun i => (2,i+32)) ++ [(3,688),(3,689)]

theorem certified_iff (P K : ℕ) : (P,K) ∈ certifiedPairs ↔ positiveCases P K := by
  simp only [certifiedPairs,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,
    Prod.mk.injEq,List.mem_cons,List.not_mem_nil,or_false,positiveCases]
  have ho := firstOddAtLeast_odd K
  have hu := odd_le_succ K
  have hl := le_firstOddAtLeast K
  constructor
  · rintro ((⟨i,hi,p,hp,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩)|h)
    · split_ifs at * <;> omega
    · omega
    · omega
  intro hc
  by_cases h : K ≤ 31
  · have hk : 2 ≤ K := by omega
    left
    left
    refine ⟨K-2,by omega,if K ≤ 9 then P-1 else P-2,?_⟩
    rw [Nat.sub_add_cancel hk]
    split_ifs <;> omega
  rcases hc with h'|⟨hp,_,hk⟩|h'
  · omega
  · exact .inl (.inr ⟨K-32,by omega,hp.symm,by omega⟩)
  · right
    omega

private def key (p : ℕ × ℕ) := 32*p.2 + p.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem certified_count : certifiedPairs.Nodup ∧ certifiedPairs.length = 486 := by
  have h : (certifiedPairs.map key).IsChain (· < ·) := by decide +kernel
  have hi : (certifiedPairs.map key).Nodup :=
    (List.isChain_iff_pairwise.mp h).imp (fun hh => ne_of_lt hh)
  exact ⟨hi.of_map _,by decide +kernel⟩

theorem certified_switches {P K : ℕ} (h : (P,K) ∈ certifiedPairs) :
    ∃! t : ℝ, 0 < t ∧ firstCoeff P (firstOddAtLeast K) t = 0 ∧
      (∃ c, Target P K c) ∧ ∀ c, Target P K c → ∃ a d N v w, Ladder P K c t a d N v w := by
  have hc := (certified_iff P K).mp h
  have hp : 1 ≤ P := by unfold positiveCases at hc; omega
  have hl := le_firstOddAtLeast K
  have ho := firstOddAtLeast_odd K
  have hj : P < firstOddAtLeast K := by unfold positiveCases at hc; omega
  obtain ⟨t,⟨ht,he⟩,hu⟩ := (root_iff (j:=firstOddAtLeast K) hp (by omega)).mpr hj
  refine ⟨t,⟨ht,he,?_,fun _ h' => h'.certified_ladder ht he hc⟩,
    fun _ hx => hu _ ⟨hx.1,hx.2.1⟩⟩
  exact ⟨⟨true,true,0,P,1,firstOddAtLeast K,by omega,le_rfl,by omega⟩,
    rfl,rfl,Nat.zero_add _,rfl⟩

end Patterns.Weighted.Turning
