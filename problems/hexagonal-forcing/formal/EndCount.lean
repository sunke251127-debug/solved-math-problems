import Ends

/-! Exact recurrence for palindromes and for sorted mirror pairs.
At each step choose the total charge at the two ends first. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

open scoped Classical
variable {P : ℕ → ℕ → Prop}

noncomputable def packs (P : ℕ → ℕ → Prop) (m r : ℕ) :=
  (words m r).filter (respect P)

theorem mem_packs : W ∈ packs P m r ↔ W.length=m ∧ W.sum=r ∧ respect P W := by
  rw [packs,mem_filter,words_iff,and_assoc]

def choices (P : ℕ → ℕ → Prop) [DecidableRel P] (d : ℕ) :=
  (range (d+1)).filter fun a => P a (d-a)

theorem mem_choices [DecidableRel P] : a ∈ choices P d ↔ a≤d ∧ P a (d-a) := by
  rw [choices,mem_filter,mem_range,Nat.lt_succ_iff]

noncomputable def layer (P : ℕ → ℕ → Prop) [DecidableRel P] (m r d : ℕ) :=
  (choices P d).biUnion fun a => (packs P m (r-d)).image (box a (d-a))

variable [DecidableRel P]

theorem layer_size (P : ℕ → ℕ → Prop) [DecidableRel P] (m r d : ℕ) :
    (layer P m r d).card=(choices P d).card*(packs P m (r-d)).card := by
  rw [layer,card_biUnion]
  · have g (a : ℕ) : ((packs P m (r-d)).image (box a (d-a))).card=
        (packs P m (r-d)).card :=
      card_image_of_injective _ fun _ _ e => (box_inj e).2.2
    simp only [g,sum_const,smul_eq_mul]
  intro i _ j _ t
  refine disjoint_left.mpr ?_
  intro W x y
  obtain ⟨L,_,rfl⟩ := mem_image.mp x
  obtain ⟨V,_,e⟩ := mem_image.mp y
  exact t (box_inj e).1.symm

theorem layer_unique (h : W ∈ layer P m r i) (g : W ∈ layer P m r j) : i=j := by
  obtain ⟨a,p,x⟩ := mem_biUnion.mp h
  obtain ⟨b,q,y⟩ := mem_biUnion.mp g
  obtain ⟨L,_,rfl⟩ := mem_image.mp x
  obtain ⟨V,_,e⟩ := mem_image.mp y
  obtain ⟨v,u,_⟩ := box_inj e
  have := (mem_choices.mp p).1
  have := (mem_choices.mp q).1
  omega

theorem pack_layers (P : ℕ → ℕ → Prop) [DecidableRel P] (m r : ℕ) :
    packs P (m+2) r=(range (r+1)).biUnion (layer P m r) := by
  ext W
  rw [mem_packs,mem_biUnion]
  constructor
  · rintro ⟨l,s,t⟩
    obtain ⟨a,b,V,rfl,h⟩ := has_box l
    rw [box_sum] at s
    rw [box_test] at t
    refine ⟨a+b,mem_range.mpr (by omega),mem_biUnion.mpr ⟨a,mem_choices.mpr ⟨by omega,?_⟩,
      mem_image.mpr ⟨V,mem_packs.mpr ⟨h,by omega,t.2⟩,?_⟩⟩⟩
    · rw [Nat.add_sub_cancel_left];exact t.1
    rw [Nat.add_sub_cancel_left]
  rintro ⟨d,p,q⟩
  obtain ⟨a,h,g⟩ := mem_biUnion.mp q
  obtain ⟨L,u,rfl⟩ := mem_image.mp g
  obtain ⟨l,y,z⟩ := mem_packs.mp u
  obtain ⟨v,x⟩ := mem_choices.mp h
  have := mem_range.mp p
  rw [box_length,box_sum,box_test]
  exact ⟨by omega,by omega,x,z⟩

theorem pack_step (P : ℕ → ℕ → Prop) [DecidableRel P] (m r : ℕ) :
    (packs P (m+2) r).card=∑ d ∈ range (r+1), (choices P d).card*(packs P m (r-d)).card := by
  rw [pack_layers P,card_biUnion]
  · exact sum_congr rfl fun i _ => layer_size P m r i
  intro i _ j _ t
  exact disjoint_left.mpr fun _ h g => t (layer_unique h g)

theorem packs_zero (P : ℕ → ℕ → Prop) (r : ℕ) :
    (packs P 0 r).card=if r=0 then 1 else 0 := by
  have h : respect P [] := fun i j _ y => by simp at y
  rw [packs,card_filter]
  rw [words]
  split
  · rw [sum_singleton,if_pos h]
  rw [sum_empty]

theorem packs_one (P : ℕ → ℕ → Prop) (r : ℕ) : (packs P 1 r).card=1 := by
  have h : respect P [r] := fun i j x y => by rw [List.length_singleton] at y;omega
  rw [packs,card_filter,one_word,sum_singleton,if_pos h]

end Hex.Honey.Radial