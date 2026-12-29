import OrbitMeans

/-! Saturating the bound on the number of unequal pairs. A sorted
word which uses one unit per unequal pair is specified by a subset
of the strict half. The Pascal recurrence proves the exact count. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

open scoped Classical

noncomputable def tight (m r : ℕ) :=
  (packs (·≤·) m r).filter fun W => asym W=r

theorem tight_iff : W ∈ tight m r ↔
    (W.length=m ∧ W.sum=r ∧ respect (·≤·) W) ∧ asym W=r := by
  rw [tight,mem_filter,mem_packs]

theorem tight_step (m r : ℕ) : tight (m+2) (r+1)=
    (tight m (r+1)).image (box 0 0) ∪ (tight m r).image (box 0 1) := by
  ext W
  rw [tight_iff,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨⟨h,s,p⟩,y⟩
    obtain ⟨a,b,L,rfl,u⟩ := has_box h
    rw [box_sum] at s
    rw [box_asym] at y
    obtain ⟨x,t⟩ := (box_test _ _ _).mp p
    have z := asym_sum L
    split at y
    · have : a=0 := by omega
      have : b=0 := by omega
      subst a b
      exact .inl ⟨L,tight_iff.mpr ⟨⟨u,by omega,t⟩,by omega⟩,rfl⟩
    have : a=0 := by omega
    have : b=1 := by omega
    subst a b
    exact .inr ⟨L,tight_iff.mpr ⟨⟨u,by omega,t⟩,by omega⟩,rfl⟩
  rintro (⟨L,g,rfl⟩|⟨L,g,rfl⟩)
  · obtain ⟨⟨p,s,t⟩,v⟩ := tight_iff.mp g
    rw [box_length,box_sum,box_test,box_asym]
    exact ⟨⟨by omega,by omega,le_rfl,t⟩,by rw [if_pos rfl,Nat.add_zero,v]⟩
  obtain ⟨⟨p,s,t⟩,v⟩ := tight_iff.mp g
  rw [box_length,box_sum,box_test,box_asym]
  exact ⟨⟨by omega,by omega,by decide,t⟩,by rw [if_neg (by decide),v]⟩

theorem tight_step_card (m r : ℕ) :
    (tight (m+2) (r+1)).card=(tight m (r+1)).card+(tight m r).card := by
  rw [tight_step,card_union_of_disjoint,
    card_image_of_injective _ (fun _ _ h => (box_inj h).2.2),
    card_image_of_injective _ (fun _ _ h => (box_inj h).2.2)]
  refine disjoint_left.mpr ?_
  intro W p q
  obtain ⟨U,_,rfl⟩ := mem_image.mp p
  obtain ⟨V,_,h⟩ := mem_image.mp q
  exact (by decide : (1:ℕ)≠0) (box_inj h).2.1

theorem tight_zero (m : ℕ) : (tight m 0).card=1 := by
  have h : tight m 0=packs (·≤·) m 0 := by
    ext W
    rw [tight,mem_filter]
    refine ⟨And.left,fun e => ⟨e,?_⟩⟩
    have := (mem_packs.mp e).2.1
    have := asym_sum W
    omega
  rw [h]
  exact (mean_four m).1

theorem tight_short (h : m≤1) (r : ℕ) : (tight m (r+1)).card=0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro W w
  obtain ⟨⟨p,_⟩,v⟩ := tight_iff.mp w
  have := asym_le W
  omega

theorem tight_count (m r : ℕ) : (tight m r).card=(m/2).choose r := by
  induction m using Nat.twoStepInduction generalizing r with
  | zero | one =>
    cases r with
    | zero => rw [tight_zero,Nat.choose_zero_right]
    | succ r => rw [tight_short (by decide),Nat.choose_eq_zero_of_lt (by omega)]
  | more m ih _ =>
    cases r with
    | zero => rw [tight_zero,Nat.choose_zero_right]
    | succ r =>
      rw [tight_step_card,ih,ih,show (m+2)/2=m/2+1 by omega,Nat.choose_succ_succ,add_comm]

end Hex.Honey.Radial