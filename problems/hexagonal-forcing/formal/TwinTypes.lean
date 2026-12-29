import MirrorBox

/-! The number of independent choices is the number of unequal
pairs. It is bounded by both the half-length and the total charge. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

def unequal (W : List ℕ) (i : ℕ) := feeAt W i≠feeAt W (W.length-1-i)
instance (W : List ℕ) (i : ℕ) : Decidable (unequal W i) := by unfold unequal;infer_instance
def asym (W : List ℕ) := ((range (W.length/2)).filter (unequal W)).card

theorem asym_le (W : List ℕ) : asym W≤W.length/2 :=
  (card_filter_le _ _).trans (card_range _).le

theorem box_asym (a b : ℕ) (W : List ℕ) :
    asym (box a b W)=asym W+if a=b then 0 else 1 := by
  have h : (box a b W).length/2=W.length/2+1 := by rw [box_length];omega
  rw [asym,card_filter,h,sum_range_succ',asym,card_filter]
  congr 1
  · refine sum_congr rfl fun i e => ?_
    have := mem_range.mp e
    simp only [unequal,box_length,show W.length+2-1-(i+1)=W.length-1-i+1 by omega,
      box_mid (by omega : i<W.length),box_mid (by omega : W.length-1-i<W.length)]
  simp only [unequal,box_length,box_zero,Nat.sub_zero,show W.length+2-1=W.length+1 by omega,
    box_last,ite_not]

theorem asym_sum (W : List ℕ) : asym W≤W.sum := by
  suffices ∀ m (L : List ℕ), L.length=m → asym L≤L.sum from this _ W rfl
  intro m
  induction m using Nat.twoStepInduction with
  | zero | one =>
    intro L h
    have := asym_le L
    omega
  | more m ih _ =>
    intro L h
    obtain ⟨a,b,V,rfl,t⟩ := has_box h
    rw [box_asym,box_sum]
    have := ih V t
    split <;> omega

theorem asym_eq_zero (W : List ℕ) : asym W=0 ↔ W.reverse=W := by
  rw [← palindrome]
  have e : asym W=0 ↔ ∀ i ∈ range (W.length/2), ¬ unequal W i := by
    simp [asym,Finset.ext_iff]
  rw [e]
  constructor
  · intro h i j x y
    have := not_not.mp (h i (mem_range.mpr (by omega)))
    rw [show W.length-1-i=j by omega] at this
    exact this
  intro h i y
  have := mem_range.mp y
  exact not_not.mpr (h i (W.length-1-i) (by omega) (by omega))

theorem sorted_unique (e : W.length=L.length) (a : respect (·≤·) W)
    (b : respect (·≤·) L) (g : twins W L) : W=L := by
  apply List.ext_getElem?
  intro i
  by_cases h : i<W.length
  · let j := W.length-1-i
    have x : i+j+1=W.length := by unfold j;omega
    have t : feeAt W i=feeAt L i := by
      rcases g i j x with q|q
      · exact q.1
      rcases lt_trichotomy i j with u|u|u
      · have := a i j u x
        have := b i j u (by omega)
        omega
      · rw [u] at q ⊢
        exact q.1
      have := a j i u (by omega)
      have := b j i u (by omega)
      omega
    unfold feeAt at t
    simp only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega : i<L.length),
      Option.getD_some] at t ⊢
    rw [t]
  rw [List.getElem?_eq_none (by omega : W.length≤i),List.getElem?_eq_none (by omega : L.length≤i)]

end Hex.Honey.Radial