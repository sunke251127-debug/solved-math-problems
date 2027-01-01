import RadialCensus

/-! Sharp orders for two and three distinct actual completions. Four distinct completions never occur at any positive order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

variable {U V : Multiset ℕ} {r : ℕ}

theorem first_box (n h a b c : ℕ) : 0<(box n h a b c).card ↔ h≤n := by
  rw [card_pos]
  constructor
  · rintro ⟨⟨i,j,k⟩,m⟩
    have s := ((box_mem h a b c).mp m).2
    omega
  intro s
  exact ⟨(0,0,0),(box_mem h a b c).mpr (by simp [s])⟩

theorem positive_count (d : 1≤n) (s : 2≤r) :
    (∃ Z, Choices (degree n) r Z) ↔ 0<(observationSet n r).card := by
  rw [card_pos]
  exact exists_congr fun _ => (multiple_records d s).symm

theorem two_exists (d : 1≤n) :
    (∃ Z, Choices (degree n) 2 Z) ↔ 7≤n := by
  rw [positive_count d le_rfl,(exact_counts n).2.1]
  have w : (wall n).card≤(box n 9 5 4 1).card := card_filter_le _ _
  have a := first_box n 7 5 3 2
  have b := first_box n 9 5 4 1
  omega

theorem three_exists (d : 1≤n) :
    (∃ Z, Choices (degree n) 3 Z) ↔ 11≤n := by
  rw [positive_count d (by decide : 2≤3),(exact_counts n).2.2,first_box]

theorem first_order (d : 1≤k) (b : 2≤r) (h : ∃ Z, Choices k r Z) :
    30≤k ∧ k%4=2 := by
  obtain ⟨Z,L,s,t⟩ := h
  obtain ⟨F,i⟩ := card_pos.mp (by omega : 0<L.card)
  have a : (L.erase F).Nonempty := card_pos.mp (by rw [card_erase_of_mem i];omega)
  obtain ⟨G,j⟩ := a
  obtain ⟨m,n⟩ := mem_erase.mp j
  obtain ⟨D,o,p,rfl⟩ := (t _).mp i
  obtain ⟨E,u,v,rfl⟩ := (t _).mp n
  exact two_orders d o u ⟨o.2.2.2.trans u.2.2.2.symm,fun x =>
    (p x).trans (v x).symm⟩ (Ne.symm m)

theorem twice_iff (d : 1≤k) :
    (∃ Z, Choices k 2 Z) ↔ 30≤k ∧ k%4=2 := by
  refine ⟨first_order d le_rfl,?_⟩
  intro a
  rw [show k=degree (k/4) by unfold degree;omega]
  exact (two_exists (by omega : 1≤k/4)).mpr (by omega)

theorem thrice_iff (d : 1≤k) :
    (∃ Z, Choices k 3 Z) ↔ 46≤k ∧ k%4=2 := by
  constructor
  · intro a
    have p := first_order d (by decide : 2≤3) a
    rw [show k=degree (k/4) by unfold degree;omega] at a
    have t := (three_exists (by omega : 1≤k/4)).mp a
    omega
  intro a
  rw [show k=degree (k/4) by unfold degree;omega]
  exact (three_exists (by omega : 1≤k/4)).mpr (by omega)

theorem never_four (d : 1≤k) : ¬∃ Z, Choices k 4 Z := by
  intro a
  have p := first_order d (by decide : 2≤4) a
  rw [show k=degree (k/4) by unfold degree;omega,
    positive_count (by omega : 1≤k/4) (by decide : 2≤4),ceiling,card_empty] at a
  omega

end Radial
end Hex.Honey
