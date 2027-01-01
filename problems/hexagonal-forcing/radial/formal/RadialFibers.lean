import Basics

/-! Two counting identities for finite maps. Count unordered pairs by an involution, and count the savings from identifying outputs with fibers of size at most three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
variable {α β : Type} [DecidableEq β] {S : Finset α} {f : α → β} {x : α} {y : β}

noncomputable def fiber (S : Finset α) (f : α → β) (y : β) := S.filter fun x => f x=y

theorem fiber_mem : x ∈ fiber S f y ↔ x ∈ S ∧ f x=y := by
  rw [fiber,mem_filter]

theorem fiber_nonempty (m : y ∈ S.image f) : (fiber S f y).Nonempty := by
  obtain ⟨x,i,rfl⟩ := mem_image.mp m
  exact ⟨x,fiber_mem.mpr ⟨i,rfl⟩⟩

theorem sum_fibers {C : Finset β} (d : ∀ x ∈ S, f x ∈ C) :
    ∑ y ∈ C, (fiber S f y).card=S.card := by
  have eq (y : β) : (fiber S f y).card=∑ x ∈ S, if f x=y then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    rfl
  rw [sum_congr rfl (fun y _ => eq y),sum_comm]
  have one (x) (i : x∈S) : (∑ y∈C, if f x=y then (1:ℕ) else 0)=1 := by
    rw [sum_eq_single_of_mem (f x) (d x i)]
    · simp
    exact fun _ _ q => if_neg (Ne.symm q)
  rw [sum_congr rfl one]
  simp

theorem mirror_count [DecidableEq α] (r : α → α) (a : ∀ x ∈ S, r x∈S)
    (b : ∀ x ∈ S, ∀ z ∈ S, f z=f x ↔ z=x ∨ z=r x)
    (c : ∀ x ∈ S, r (r x)=x) :
    2*(S.image f).card=S.card+(S.filter (fun x => r x=x)).card := by
  let T := S.filter fun x => r x=x
  have h (y) (m : y∈S.image f) : (fiber S f y).card+(fiber T f y).card=2 := by
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    have e : fiber S f (f x)={x,r x} := by
      ext z
      rw [fiber_mem,mem_insert,mem_singleton]
      by_cases q : z ∈ S
      · rw [and_iff_right q,b x i z q]
      have : z ≠ x ∧ z ≠ r x := ⟨fun t => q (t.symm ▸ i),fun t => q (t.symm ▸ a x i)⟩
      simp [q,this]
    have e' : fiber T f (f x)=({x,r x} : Finset α).filter (fun z => r z=z) := by
      rw [← e]
      ext z
      simp only [T,fiber_mem,mem_filter]
      exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)
    rw [e,e']
    by_cases s : r x=x
    · rw [s,insert_eq_of_mem (mem_singleton_self _)]
      have z : ({x} : Finset α).filter (fun v => r v=v)={x} := by
        ext v
        simp only [mem_filter,mem_singleton]
        exact ⟨And.left,by rintro rfl;exact ⟨rfl,s⟩⟩
      rw [z,card_singleton]
    have u : x≠r x := Ne.symm s
    simp [s,u,c x i]
  have one := sum_fibers (S:=S) (f:=f) (C:=S.image f) (fun _ q => mem_image_of_mem _ q)
  have two := sum_fibers (S:=T) (f:=f) (C:=S.image f)
    (fun _ q => mem_image_of_mem _ (mem_filter.mp q).1)
  have g := sum_congr (s₁:=S.image f) rfl h
  rw [sum_add_distrib,one,two,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at g
  exact g.symm

noncomputable def high (S : Finset α) (f : α → β) (n : ℕ) :=
  (S.image f).filter fun y => n≤(fiber S f y).card

theorem triple_count (d : ∀ y∈S.image f, (fiber S f y).card≤3) :
    S.card=(S.image f).card+(high S f 2).card+(high S f 3).card := by
  have h (y) (m : y∈S.image f) : (fiber S f y).card =
      (1 : ℕ)+(if 2≤(fiber S f y).card then 1 else 0)+
        (if 3≤(fiber S f y).card then 1 else 0) := by
    have l := card_pos.mpr (fiber_nonempty m)
    have u := d y m
    split_ifs <;> omega
  have g := sum_congr (s₁:=S.image f) rfl h
  rw [sum_fibers (fun _ q => mem_image_of_mem f q),sum_add_distrib,sum_add_distrib,
      ← sum_filter,← sum_filter] at g
  simpa only [high,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using g

end Radial
end Hex.Honey
