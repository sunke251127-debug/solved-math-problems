import Ascent.RunDecode
import Ascent.RunCode
import Ascent.PartitionData

namespace Ascent

def plans (base : Nat) (allBits : List (Bool × Bool)) :
    List (Bool × Bool) → List Nat → List RunCode.Plan
  | _, [] => []
  | bits, L::ls =>
    ⟨L,(bits.take L).countP Prod.fst,fun p => recoverRun allBits L (p.drop base)⟩ ::
    plans base allBits (bits.drop L) ls

theorem plan_lengths (base : Nat) (allBits bits : List (Bool × Bool)) (ls : List Nat) :
    (plans base allBits bits ls).map RunCode.Plan.len = ls := by
  induction ls generalizing bits <;> simp_all [plans]

theorem plan_fresh (base : Nat) (allBits bits : List (Bool × Bool)) (ls : List Nat)
    (hl : ls.sum = bits.length) :
    ((plans base allBits bits ls).map RunCode.Plan.newCount).sum = bits.countP Prod.fst := by
  induction ls generalizing bits with
  | nil => have : bits = [] := by simpa using hl.symm
           simp [plans,this]
  | cons L ls ih =>
    have hs : ls.sum = (bits.drop L).length := by simp at hl ⊢; omega
    simp only [plans,List.map_cons,List.sum_cons,ih _ hs]
    rw [← List.countP_append,List.take_append_drop]

theorem word_of_append {p s : List Nat} (h : AscentWord (p++s)) : AscentWord p := by
  induction s using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton s x ih =>
    rw [← List.append_assoc] at h
    exact ih ((ascentWord_snoc_iff _ _).mp h).1

/-- Each position's two visit flags and the run lengths determine all
    decoders. At each run the only remaining choice is its new-label set. -/
theorem fits_runs (p past : List Nat) (qs : List (List Nat)) (B : Nat)
    (hp : ∀ x ∈ p, x ≤ 1) (hq : ∀ x ∈ qs.flatten, 2 ≤ x)
    (hs : ∀ q ∈ qs, q.Pairwise (· < ·)) (hv : AvoidsABA (past ++ qs.flatten))
    (ha : AscentWord ((p++past)++qs.flatten)) (hf : Avoids ((p++past)++qs.flatten))
    (hw : ∀ u : List Nat, u.IsPrefix qs.flatten → (choices ((p++past)++u)).card ≤ B) :
    RunCode.Fits B (plans p.length (flags ∅ (past++qs.flatten))
      (flags past.toFinset qs.flatten) (qs.map List.length)) (p++past) ((p++past)++qs.flatten) := by
  induction qs generalizing past with
  | nil => simpa [plans] using RunCode.Fits.nil (B := B) (p++past)
  | cons q qs ih =>
    let s := qs.flatten
    have hl : ∀ x ∈ q, 2 ≤ x := fun x hx => hq x (by simp [hx])
    have hqs : ∀ x ∈ qs.flatten, 2 ≤ x := fun x hx => hq x (by simp [hx])
    have hset : RunCode.newLabels (p++past) q = q.toFinset \ past.toFinset := by
      ext x
      simp only [RunCode.newLabels,Finset.mem_sdiff,List.mem_toFinset,List.mem_append]
      constructor
      · tauto
      · rintro ⟨hx,hpast⟩
        refine ⟨hx,?_⟩
        rintro (hh|hh)
        · have := hp x hh; have := hl x hx; omega
        · exact hpast hh
    have Hwa : AscentWord (((p++past)++q)++s) := by simpa [s] using ha
    have Hfa : Avoids (((p++past)++q)++s) := by simpa [s] using hf
    have Hwidth : ∀ u : List Nat, u.IsPrefix s → (choices ((p++(past++q))++u)).card ≤ B := by
      rintro u ⟨t,ht⟩
      have hsub : (q++u).IsPrefix (q::qs).flatten := ⟨t,by simp_all [s,List.append_assoc]⟩
      simpa [List.append_assoc] using hw (q++u) hsub
    have rest := ih (past++q) hqs (fun q' h => hs q' (by simp [h]))
      (by simpa using hv) (by simpa using Hwa) (by simpa using Hfa) Hwidth
    apply RunCode.Fits.step
    · simpa using hw [] (by simp)
    · rfl
    · exact word_of_append Hwa
    · exact Hfa.sublist (List.sublist_append_left _ _)
    · rw [hset]; exact (flag_count_prefix past.toFinset q s).symm
    · rw [hset]
      simpa [plans] using recoverRun_eq (p := past) (q := q) (s := s) hv (hs q (by simp))
    · simpa [plans,flags_drop,List.append_assoc,List.toFinset_append] using rest

end Ascent
