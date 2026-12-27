import MirrorCounts
import TwoVariations

/-! Counting spectra by pairing each reading with its reversal.
The same argument works inside a first-moment fibre. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

open Charge
open scoped Classical

theorem orbit_size {Y : Type} [DecidableEq Y] (S : Finset (List ℕ)) (f : List ℕ → Y)
    (s : ∀ W ∈ S, W.reverse ∈ S)
    (e : ∀ W ∈ S, ∀ L ∈ S, f W=f L ↔ W=L ∨ W=L.reverse) :
    2*(S.image f).card=S.card+(S.filter (fun W => W.reverse=W)).card := by
  let R := S.filter (fun W => W.reverse=W)
  have q : Set.MapsTo f ↑S ↑(S.image f) := fun W h => mem_image_of_mem f h
  have p : Set.MapsTo f (↑R : Set (List ℕ)) ↑(S.image f) :=
    fun W h => q (mem_filter.mp h).1
  have c : 2*(S.image f).card=∑ _ ∈ S.image f, 2 := by simp [mul_comm]
  rw [c,card_eq_sum_card_fiberwise q,card_eq_sum_card_fiberwise p,← sum_add_distrib]
  refine sum_congr rfl fun y h => ?_
  obtain ⟨W,u,rfl⟩ := mem_image.mp h
  have g : (S.filter fun V => f V=f W)={W,W.reverse} := by
    ext V
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨v,w⟩ => (e V v W u).mp w
    intro z
    have v : V ∈ S := by rcases z with rfl|rfl;exact u;exact s _ u
    exact ⟨v,(e V v W u).mpr z⟩
  have t : (R.filter fun V => f V=f W)=({W,W.reverse} : Finset (List ℕ)).filter
      (fun V => V.reverse=V) := by
    rw [← g]
    ext V
    simp only [R,mem_filter]
    tauto
  rw [g,t]
  by_cases b : W.reverse=W
  · rw [b,insert_eq_of_mem (mem_singleton_self W),card_singleton,card_filter,sum_singleton,if_pos b]
  rw [card_insert_of_notMem (by simpa using Ne.symm b),card_singleton,card_filter,
    sum_insert (by simpa using Ne.symm b),sum_singleton]
  simp [b,Ne.symm b]

def spectraCount (n r : ℕ) := ((n+r).choose r+fixedWords (n+1) r)/2

theorem spectrum_count (n k : ℕ) (b : r≤3) :
    ((words (n+1) r).image (readout k)).card=spectraCount n r := by
  have e := orbit_size (words (n+1) r) (readout k) (fun _ => reverse_words) (by
    intro W u L v
    obtain ⟨x,y⟩ := words_iff.mp u
    obtain ⟨z,h⟩ := words_iff.mp v
    exact spectrum_iff k x z (by omega) (by omega))
  have t : ((words (n+1) r).filter fun W => W.reverse=W)=packs Eq (n+1) r := by
    ext W
    rw [packs,mem_filter,mem_filter,palindrome]
  rw [t,fixed_count _ b,words_size] at e
  unfold spectraCount
  omega

end Hex.Honey.Radial