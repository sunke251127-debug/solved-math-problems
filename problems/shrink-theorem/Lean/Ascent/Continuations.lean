import Ascent.Automaton
import Mathlib.SetTheory.Cardinal.Finite

namespace Ascent

def suffixes : Nat → List Nat → Finset (List Nat)
  | 0, _ => {[]}
  | k+1,p => (choices p).biUnion (fun x => (suffixes k (p++[x])).image (List.cons x))

private theorem ascent_prefix {t z : List Nat} (hh : AscentWord (t++z)) : AscentWord t := by
  induction z using List.reverseRecOn with
  | nil => simpa using hh
  | append_singleton u a iu =>
    rw [← List.append_assoc] at hh
    exact iu ((ascentWord_snoc_iff _ _).mp hh).1

theorem mem_suffixes (k : Nat) (p w : List Nat) (ha : AscentWord p) (hf : Avoids p) :
    w ∈ suffixes k p ↔ w.length = k ∧ AscentWord (p++w) ∧ Avoids (p++w) := by
  induction k generalizing p w with
  | zero =>
    cases w <;> simp [suffixes,ha,hf]
  | succ k ih =>
    cases w with
    | nil => simp [suffixes]
    | cons x w =>
      simp only [suffixes,Finset.mem_biUnion,Finset.mem_image,List.cons.injEq,
        List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨a,hc,v,hv,rfl,rfl⟩
        obtain ⟨hb,hf'⟩ := (mem_choices_iff hf).mp hc
        obtain ⟨hl,h₁,h₂⟩ := (ih _ _ (.snoc ha hb) hf').mp hv
        exact ⟨hl,by simpa using h₁,by simpa using h₂⟩
      · rintro ⟨hl,h₁,h₂⟩
        have ha' : AscentWord (p++[x]) :=
          ascent_prefix (z := w) (by simpa using h₁)
        have hf' : Avoids (p++[x]) := by
          apply (show Avoids ((p++[x])++w) by simpa using h₂).sublist
          exact List.sublist_append_left _ _
        exact ⟨x,(mem_choices_iff hf).mpr ⟨((ascentWord_snoc_iff _ _).mp ha').2,hf'⟩,
          w,(ih _ _ ha' hf').mpr ⟨hl,by simpa using h₁,by simpa using h₂⟩,rfl,rfl⟩

theorem card_suffixes (k : Nat) (p : List Nat) : (suffixes k p).card = continuations k (encode p) := by
  induction k generalizing p with
  | zero => simp [suffixes,continuations]
  | succ k ih =>
    rw [suffixes, Finset.card_biUnion]
    · simp only [continuations,encode_choices]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.card_image_of_injective _ (show Function.Injective (List.cons x) from
        fun _ _ h => (List.cons.inj h).2),ih,encode_snoc]
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro w h₁ h₂
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨v,_,he⟩ := Finset.mem_image.mp h₂
      exact hab (List.cons.inj he).1.symm

theorem continuations_card (k : Nat) (p : List Nat) (ha : AscentWord p) (hf : Avoids p) :
    continuations k (encode p) =
      Nat.card {s : List Nat // (AscentWord (p++s) ∧ Avoids (p++s)) ∧ s.length = k} := by
  let E : {s : List Nat // (AscentWord (p++s) ∧ Avoids (p++s)) ∧ s.length = k} ≃ ↥(suffixes k p) :=
    Equiv.subtypeEquivRight (fun s => by rw [mem_suffixes _ _ _ ha hf]; tauto)
  rw [← card_suffixes,Nat.card_congr E]
  simp

end Ascent
