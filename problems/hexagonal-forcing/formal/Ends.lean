import Compositions
import MirrorWord

/-! Restrict each pair of mirrored entries. Equality gives the
palindromes. Increasing order gives one representative for each
independent choice of reflections. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

variable {P : ℕ → ℕ → Prop}

def box (a b : ℕ) (W : List ℕ) := a::(W++[b])

@[simp] theorem box_length (a b : ℕ) (W : List ℕ) :
    (box a b W).length=W.length+2 := by simp [box]

@[simp] theorem box_sum (a b : ℕ) (W : List ℕ) :
    (box a b W).sum=a+b+W.sum := by simp [box];omega

@[simp] theorem box_back (a b : ℕ) (W : List ℕ) :
    (box a b W).reverse=box b a W.reverse := by simp [box]

theorem box_inj (x : box a b W=box c d L) : a=c ∧ b=d ∧ W=L := by
  have y := congrArg List.reverse x
  rw [box_back,box_back] at y
  obtain ⟨rfl,h⟩ := List.cons.inj x
  obtain ⟨rfl,_⟩ := List.cons.inj y
  exact ⟨rfl,rfl,List.append_cancel_right h⟩

theorem has_box (l : W.length=m+2) : ∃ a b L, W=box a b L ∧ L.length=m := by
  cases W with
  | nil => simp at l
  | cons a W =>
    induction W using List.reverseRecOn with
    | nil => simp at l
    | append_singleton L b _ => exact ⟨a,b,L,rfl,by simpa using l⟩

@[simp] theorem box_zero (a b : ℕ) (W : List ℕ) : feeAt (box a b W) 0=a := rfl

@[simp] theorem box_last (a b : ℕ) (W : List ℕ) : feeAt (box a b W) (W.length+1)=b := by
  simp [box,feeAt]

theorem box_mid (e : i<W.length) (a b : ℕ) : feeAt (box a b W) (i+1)=feeAt W i := by
  rw [box,fee_tail,feeAt,feeAt,List.getElem?_append_left e]

def respect (P : ℕ → ℕ → Prop) (W : List ℕ) :=
  ∀ i j, i<j → i+j+1=W.length → P (feeAt W i) (feeAt W j)

theorem box_test (a b : ℕ) (W : List ℕ) :
    respect P (box a b W) ↔ P a b ∧ respect P W := by
  constructor
  · intro h
    constructor
    · simpa using h 0 (W.length+1) (by omega) (by rw [box_length];omega)
    intro i j x y
    have t := h (i+1) (j+1) (by omega) (by rw [box_length];omega)
    rw [box_mid (by omega),box_mid (by omega)] at t
    exact t
  rintro ⟨u,v⟩ i j x y
  rw [box_length] at y
  cases i with
  | zero =>
    rw [show j=W.length+1 by omega,box_zero,box_last]
    exact u
  | succ i =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [box_mid (by omega),box_mid (by omega)]
    exact v _ _ (by omega) (by omega)

theorem palindrome (W : List ℕ) : respect Eq W ↔ W.reverse=W := by
  suffices ∀ m (L : List ℕ), L.length=m → (respect Eq L ↔ L.reverse=L) from this _ W rfl
  intro m
  induction m using Nat.twoStepInduction with
  | zero => intro L h;rw [List.length_eq_zero_iff.mp h];exact iff_of_true (fun i j x y => by simp at y) rfl
  | one =>
    intro L h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    exact iff_of_true (fun i j x y => by rw [List.length_singleton] at y;omega) rfl
  | more m ih _ =>
    intro L h
    obtain ⟨a,b,V,rfl,t⟩ := has_box h
    rw [box_test,ih V t,box_back]
    exact ⟨fun ⟨e,f⟩ => by rw [e,f],fun q => ⟨(box_inj q).2.1,(box_inj q).2.2⟩⟩

end Hex.Honey.Radial