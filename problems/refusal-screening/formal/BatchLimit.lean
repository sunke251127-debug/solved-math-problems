import BatchUnion
import BatchPolicy

namespace Screening.BatchTwo
open Finset
variable {G : Fam} {n b b' : ℕ}

theorem Two.mono (h : Two G b) (le : b ≤ b') : Two G b' := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun R s t => ?_⟩
  obtain ⟨H,x,y,z⟩ := hp R s t
  exact ⟨H,x,y.trans le,z⟩

theorem arithBig (n k d : ℕ) (hd : d ≤ n) (hk : k ≤ n) (hi : n ≤ 3*k) :
    9*((n-k+d+d)*(n-k+d+d)/4) ≤ n*n+18*d*n := by
  have l : 3*(n-k+d+d) ≤ 2*n+6*d := by omega
  have m := Nat.mul_le_mul l l
  have t := Nat.mul_le_mul_left d hd
  have v := Nat.mul_div_le ((n-k+d+d)*(n-k+d+d)) 4
  nlinarith

theorem arithSmall (n k d u : ℕ) (hk : 3*k ≤ n)
    (v : 2*u ≤ 2*n+k*(n-k+3*d)) :
    9*u ≤ n*n+18*d*n+9*n := by
  have e := Nat.sub_add_cancel (show k ≤ n by omega)
  have l : 2*n*n+9*k*k ≥ 9*k*n := by
    obtain ⟨z,w⟩ := Nat.exists_eq_add_of_le hk
    rw [w]
    nlinarith
  have m := Nat.mul_le_mul_right d (show k ≤ n by omega)
  have y := congrArg (fun x => k*x) e
  dsimp at y
  nlinarith

theorem budget (g : Safe G) (r : Rank G n) (d : ℕ) (hd : d ≤ n) :
    ∃ b, Two G b ∧ 9*b ≤ n*n+18*(L n d*n)+18*d*n+9*n := by
  obtain ⟨C,h,_⟩ := g ∅ (by simp)
  obtain ⟨P,X,a⟩ := compress r ⟨C,h⟩ d
  obtain ⟨Q,B,data⟩ := residualData g r P d
  have base : n ≤ L n d*n := by
    unfold L
    rw [Nat.succ_mul]
    omega
  have charge := a.cost
  rcases le_total n (3*X.card) with hi|lo
  · let s := n-X.card+d
    let b := L n d*n+(s+d)*(s+d)/4
    have hb : n ≤ b := base.trans (Nat.le_add_right _ _)
    have z : Two G (P.card+(∅ : F).card+b) := by
      apply policy r g a.toSelect hb
      intro x _
      obtain ⟨W,u,v⟩ := completeOne g (residual r a x) (data x)
      refine ⟨W,?_,v⟩
      unfold b s
      omega
    refine ⟨_,z,?_⟩
    have m := arithBig n X.card d hd a.size hi
    simp only [card_empty, Nat.add_zero]
    unfold b s
    omega
  let U := X.biUnion B
  have cost : 2*U.card ≤ 2*n+X.card*(n-X.card+3*d) :=
    merge X B (fun y => (data y).size) (joint g r a data)
  have z : Two G (P.card+U.card+L n d*n) := by
    apply policy r g a.toSelect base
    intro x xm
    have v := data x
    refine ⟨Q x,v.cost,subset_union_left,?_,?_⟩
    · obtain ⟨D,t,k⟩ := v.existsC
      exact ⟨D,t,Subset.trans k subset_union_right⟩
    intro y yn
    have m : y ∉ B x := fun p => yn (mem_biUnion.mpr ⟨x,xm,p⟩)
    obtain ⟨D,t,k,l⟩ := v.miss y m
    exact ⟨D,t,Subset.trans k subset_union_right,l⟩
  refine ⟨_,z,?_⟩
  have hU := arithSmall n X.card d U.card lo cost
  omega

/-- Uniform finite bound for every natural rank n. -/
theorem sharpLead (g : Safe G) (r : Rank G n) :
    Two G ((n*n+(36*Nat.sqrt n+27)*n)/9) := by
  obtain ⟨b,h,u⟩ := budget g r n.sqrt (Nat.sqrt_le_self n)
  have z : L n n.sqrt ≤ n.sqrt+1 := by
    have t : n / (n.sqrt+1) < n.sqrt+1 :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n.sqrt)).mpr (Nat.lt_succ_sqrt n)
    unfold L
    omega
  apply h.mono
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
  have m := Nat.mul_le_mul_right n z
  nlinarith
end Screening.BatchTwo
