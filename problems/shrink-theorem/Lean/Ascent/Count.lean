import Ascent.Words
import Ascent.Structure
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace Ascent

def endpoints : List Nat → Finset Nat
  | [a,b,c] => if a < b ∧ b < c then {a,b} else ∅
  | _ => ∅

def blocked (w : List Nat) : Finset Nat :=
  (List.sublistsLen 3 w).toFinset.biUnion endpoints

theorem mem_blocked {w : List Nat} {x : Nat} :
    x ∈ blocked w ↔ ∃ a b c : Nat, a < b ∧ b < c ∧ [a,b,c].Sublist w ∧ (x = a ∨ x = b) := by
  constructor
  · intro h
    obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp h
    have hs := List.mem_sublistsLen.mp (List.mem_toFinset.mp hv)
    match v with
    | [a,b,c] =>
      by_cases habc : a < b ∧ b < c
      · exact ⟨a,b,c,habc.1,habc.2,hs.1, by simpa [endpoints, habc] using hx⟩
      · simp [endpoints, habc] at hx
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp [endpoints] at hx
  · rintro ⟨a,b,c,hab,hbc,hsub,hx⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨[a,b,c], List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsub,rfl⟩),
      by simpa [endpoints, hab, hbc] using hx⟩

def choices (w : List Nat) : Finset Nat := Finset.range (cap w + 1) \ blocked w

theorem mem_choices_iff {w : List Nat} {x : Nat} (hw : Avoids w) :
    x ∈ choices w ↔ x ≤ cap w ∧ Avoids (w ++ [x]) := by
  simp only [choices, Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff,
    mem_blocked, avoids_snoc_iff, hw, true_and]
  grind

def extensions (w : List Nat) : Finset (List Nat) :=
  (choices w).image (fun x => w ++ [x])

def words : Nat → Finset (List Nat)
  | 0 => {[]}
  | n+1 => (words n).biUnion extensions

def A (n : Nat) : Nat := (words n).card

theorem mem_words_iff {w : List Nat} {n : Nat} :
    w ∈ words n ↔ w.length = n ∧ AscentWord w ∧ Avoids w := by
  induction n generalizing w with
  | zero =>
    have hempty : Avoids [] := by simp [Avoids]
    simp [words]
    rintro rfl
    exact ⟨AscentWord.nil, hempty⟩
  | succ n ih =>
    constructor
    · intro hw
      obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hlen,ha,hv⟩ := ih.mp hp
      obtain ⟨hc,hs⟩ := (mem_choices_iff hv).mp hx
      exact ⟨by simp [hlen], .snoc ha hc, hs⟩
    · rintro ⟨hlen,ha,hv⟩
      induction w using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton p x _ =>
        obtain ⟨ha',hx⟩ := (ascentWord_snoc_iff p x).mp ha
        have hv' := (avoids_snoc_iff.mp hv).1
        apply Finset.mem_biUnion.mpr
        refine ⟨p, ih.mpr ⟨by simpa using hlen, ha', hv'⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨x,(mem_choices_iff hv').mpr ⟨hx,hv⟩,rfl⟩

end Ascent
