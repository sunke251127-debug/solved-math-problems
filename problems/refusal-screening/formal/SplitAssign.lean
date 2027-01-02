import SplitPrimary

/-! Each edge can claim its primary event or the additional event of
one earlier endpoint. Every outcome contributes to at most one label. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}

def choices (e : Finset α) := insert none (e.image some)

noncomputable def signal (E : Fam α) (C : Finset α → Finset α) (e : Finset α)
    (k : Option α) (j : α) : Reading α := fun o => hit (Claim E C j o e k)

noncomputable def pay (T S : Finset α) (E : Fam α) (C : Finset α → Finset α)
    (e : Finset α) (k : Option α) := rootAvg T S (signal E C e k)

noncomputable def award (T S : Finset α) (E : Fam α) (C : Finset α → Finset α)
    (e : Finset α) := ∑ k ∈ choices e, pay T S E C e k

theorem award_pair (T S : Finset α) (E : Fam α) (C : Finset α → Finset α)
    (xy : x ≠ y) : award T S E C {x,y} = pay T S E C {x,y} none +
      (pay T S E C {x,y} (some x) + pay T S E C {x,y} (some y)) := by
  simp [award,choices,xy]

theorem atom (c : PairCover E T) (w : Tests E C) (j : α) (o : α → ℕ) :
    (∑ e ∈ E, ∑ k ∈ choices e, signal E C e k j o) ≤ 1 := by
  by_cases h : ∃ e ∈ E, ∃ k ∈ choices e, Claim E C j o e k
  · obtain ⟨e,m,k,a,p⟩ := h
    rw [sum_eq_single_of_mem e m]
    · rw [sum_eq_single_of_mem k a]
      · exact hit_le _
      · intro v _ ne
        exact hit_no (fun q => ne (exclusive c w q p).2)
    · intro f _ ne
      exact sum_eq_zero (fun _ _ => hit_no (fun q => ne (exclusive c w q p).1))
  · have a (e : Finset α) (m : e ∈ E) : (∑ k ∈ choices e, signal E C e k j o) = 0 :=
      sum_eq_zero fun k q => hit_no (fun p => h ⟨e,m,k,q,p⟩)
    rw [sum_eq_zero a]
    norm_num

theorem mass (S : Finset α) (c : PairCover E T) (w : Tests E C) :
    ∑ e ∈ E, award T S E C e ≤ (T.card:ℚ) := by
  have k := root_mono T S
    (f:=fun j o => ∑ e ∈ E, ∑ a ∈ choices e, signal E C e a j o)
    (g:=fun _ _ => 1) (fun j _ => atom c w j)
  rw [root_constant,mul_one,root_sum T S E
    (fun e j o => ∑ a ∈ choices e, signal E C e a j o)] at k
  refine le_trans (le_of_eq ?_) k
  exact sum_congr rfl fun e _ => (root_sum T S (choices e) (signal E C e)).symm

theorem paid_primary (sub : T ⊆ S) (xt : x ∈ T) (ys : y ∈ S)
    (es : C {x,y} ⊆ S) (xy : x ≠ y) (m : {x,y} ∈ E) (w : Tests E C) :
    let W := span x y (C {x,y})
    let H := level T W
    let h : ℚ := (C {x,y}).card+2
    let k := gaps T W
    pay T S E C {x,y} none =
      (if y ∈ T then insidePrice h k else outsidePrice h k H) / H := by
  have q : signal E C {x,y} none = fun _ => both x y (C {x,y}) := by
    funext j p
    simp [signal,Claim,m,Primary,both,early]
  have ds := w.avoid _ m
  unfold pay
  rw [q]
  exact primary_formula sub xt ys es xy (disjoint_left.mp ds (by simp))
    (disjoint_left.mp ds (by simp))

end Screening.Split.Ordering
