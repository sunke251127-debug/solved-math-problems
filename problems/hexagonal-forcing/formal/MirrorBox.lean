import Ends

/-! Independent reflections of unequal pairs. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

def twins (W L : List ℕ) := ∀ i j, i+j+1=W.length →
    (feeAt W i=feeAt L i ∧ feeAt W j=feeAt L j) ∨
    (feeAt W i=feeAt L j ∧ feeAt W j=feeAt L i)

theorem twins_iff (h : W.length=n+1) : twins W L ↔ parallel n W L := by
  constructor
  · exact fun e i l => e i (n-i) (by omega)
  intro e i j x
  rw [show j=n-i by omega]
  exact e i (by omega)

theorem twins_self (W : List ℕ) : twins W W := fun _ _ _ => Or.inl ⟨rfl,rfl⟩

theorem twins_back (h : twins W L) (e : W.length=L.length) : twins W L.reverse := by
  intro i j a
  have f (i j : ℕ) (w : i+j+1=L.length) : feeAt L.reverse i=feeAt L j := by
    unfold feeAt
    rw [List.getElem?_reverse (by omega),show L.length-1-i=j by omega]
  rw [f i j (by omega),f j i (by omega)]
  exact (h i j a).symm

theorem box_twins (h : W.length=L.length) :
    twins (box a b W) (box c d L) ↔
    ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∧ twins W L := by
  constructor
  · intro t
    constructor
    · have x := t 0 (W.length+1) (by rw [box_length];omega)
      rw [box_zero,box_last,box_zero,h,box_last] at x
      exact x
    intro i j e
    have x := t (i+1) (j+1) (by rw [box_length];omega)
    simp only [box_mid (by omega : i<W.length),box_mid (by omega : j<W.length),
      box_mid (by omega : i<L.length),box_mid (by omega : j<L.length)] at x
    exact x
  rintro ⟨e,t⟩ i j p
  rw [box_length] at p
  cases i with
  | zero =>
    rw [show j=W.length+1 by omega,box_zero,box_last,box_zero,h,box_last]
    exact e
  | succ i =>
    cases j with
    | zero =>
      rw [show i=W.length by omega,box_last,box_zero,box_zero,h,box_last]
      tauto
    | succ j =>
      simp only [box_mid (by omega : i<W.length),box_mid (by omega : j<W.length),
        box_mid (by omega : i<L.length),box_mid (by omega : j<L.length)]
      exact t i j (by omega)

theorem sorted_rep (W : List ℕ) :
    ∃ L, L.length=W.length ∧ L.sum=W.sum ∧ respect (·≤·) L ∧ twins W L := by
  suffices ∀ m (W : List ℕ), W.length=m →
      ∃ L, L.length=W.length ∧ L.sum=W.sum ∧ respect (·≤·) L ∧ twins W L from this _ W rfl
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    intro W h
    exact ⟨W,rfl,rfl,fun i j x y => by omega,twins_self W⟩
  | one =>
    intro W h
    exact ⟨W,rfl,rfl,fun i j x y => by omega,twins_self W⟩
  | more m ih _ =>
    intro W h
    obtain ⟨a,b,V,rfl,t⟩ := has_box h
    obtain ⟨L,e,s,g,q⟩ := ih V t
    rcases le_total a b with l|l
    · exact ⟨box a b L,by simp [e],by simp [s],(box_test _ _ _).mpr ⟨l,g⟩,
        (box_twins e.symm).mpr ⟨.inl ⟨rfl,rfl⟩,q⟩⟩
    exact ⟨box b a L,by simp [e],by simp [s,add_comm b a],(box_test _ _ _).mpr ⟨l,g⟩,
      (box_twins e.symm).mpr ⟨.inr ⟨rfl,rfl⟩,q⟩⟩

end Hex.Honey.Radial