import SplitHighTickets

/-! Identifying the centre and the unique issue on a given edge.
The argument even allows ties in the auxiliary time function. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


structure Live (E : Fam α) (C : Finset α → Finset α) (o : α → ℕ)
    (a v : α) (k : Option α) : Prop where
  edge : {a,v} ∈ E
  time : o a < o v
  code : ∀ j, k=some j ↔ j ∈ C {a,v} ∧ o j ≤ o v ∧ j ∉ omitSet E a v
  leads : ∀ j ∈ omitSet E a v, j ≠ a → o a < o j
  delay : ∀ j ∈ C {a,v}, o j ≤ o v →
    ∀ x ∈ nbr E j, o x ≤ o v → x=v

variable {k : Option α}

theorem primary_live (c : PairCover E T) (w : Tests E C)
    (p : {a,v} ∈ E) (g : firstTwo a v (patch C {a,v}) (cutDown E C a v) o) :
    Live E C o a v none := by
  have z (j : α) (m : j ∈ C {a,v}) (t : o j ≤ o v) : j ∈ omitSet E a v := by
    have n : j ≠ v := fun h => disjoint_left.mp (w.avoid _ p) (by simp [h]) m
    by_contra q
    exact t.not_gt (g.2 _ (mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨mem_union_right _ m,q⟩⟩))
  refine ⟨p,g.1 v (mem_erase.mpr ⟨(distinct c p).symm,mem_union_left _ (by simp)⟩),
    fun j => ⟨by simp,fun r => (r.2.2 (z j r.1 r.2.1)).elim⟩,?_,?_⟩
  · intro j m n
    exact g.1 j (mem_erase.mpr ⟨n,nearby w p (by simp : v ∈ ({a,v} : Finset α)) (omit_sub p m)⟩)
  · intro j m t
    have u := (omit_leaf (z j m t) (fun h => disjoint_left.mp (w.avoid _ p)
      (by simp [h]) m)).2
    exact fun _ n _ => leaf_unique u n

theorem special_live (c : PairCover E T) (w : Tests E C)
    (p : {a,v} ∈ E) (m : j ∈ C {a,v}) (pos : share E a v j ≠ 0)
    (g : firstThree a j v (room E C a v j) o) : Live E C o a v (some j) := by
  have na : j ≠ a := fun h => disjoint_left.mp (w.avoid _ p) (by simp [h]) m
  have nv : j ≠ v := fun h => disjoint_left.mp (w.avoid _ p) (by simp [h]) m
  have r : v ∈ ((room E C a v j).erase a).erase j :=
    mem_erase.mpr ⟨nv.symm,mem_erase.mpr ⟨(distinct c p).symm,mem_union_left _
      (mem_union_left _ (by simp))⟩⟩
  have an : j ∉ nbr E a := by
    intro h
    simp [share,h] at pos
  have un : j ∉ omitSet E a v := by
    intro h
    obtain ⟨l,h'⟩ := omit_leaf h na
    obtain ⟨vn,jl⟩ := mem_filter.mp h'
    simp [share,l,vn,jl] at pos
  have last (x : α) (xm : x ∈ room E C a v j) (xa : x ≠ a) (xj : x ≠ j)
      (xv : x ≠ v) : o v < o x :=
    g.2.2 _ (mem_erase.mpr ⟨xv,mem_erase.mpr ⟨xj,mem_erase.mpr ⟨xa,xm⟩⟩⟩)
  have only (x : α) (xm : x ∈ C {a,v}) (t : o x ≤ o v) : x=j := by
    by_contra n
    have a1 : x ≠ a := fun h => disjoint_left.mp (w.avoid _ p) (by simp [h]) xm
    have v1 : x ≠ v := fun h => disjoint_left.mp (w.avoid _ p) (by simp [h]) xm
    exact t.not_gt (last x (mem_union_left _ (mem_union_right _ xm)) a1 n v1)
  refine ⟨p,g.1 _ r,?_,?_,?_⟩
  · intro x
    exact ⟨fun h => (Option.some.inj h) ▸ (show j ∈ C {a,v} ∧ o j ≤ o v ∧
      j ∉ omitSet E a v from ⟨m,(g.2.1 v r).le,un⟩),
      fun h => congrArg some (only x h.1 h.2.1).symm⟩
  · intro x xm n
    have u := nearby w p (by simp : v ∈ ({a,v} : Finset α)) (omit_sub p xm)
    exact g.1 x (mem_erase.mpr ⟨fun h => un (h ▸ xm),
      mem_erase.mpr ⟨n,mem_union_left _ u⟩⟩)
  · intro x xm t
    obtain rfl := only x xm t
    intro y ym ty
    by_contra n
    exact ty.not_gt (last y (mem_union_right _ ym)
      (fun h => an (flip.mpr (h ▸ ym))) (fun h => no_loop c _ (h ▸ ym)) n)

theorem live (c : PairCover E T) (w : Tests E C) (m : ((a,v),k) ∈ deck E C)
    (p : token E C ((a,v),k) o ≠ 0) : Live E C o a v k := by
  obtain ⟨em,km⟩ := (mem_deck c).mp m
  cases k with
  | none =>
    apply primary_live c w em
    exact Classical.byContradiction fun h => p (hit_no h)
  | some j =>
    have n : j ∈ C {a,v} := by simpa [reserve] using km
    apply special_live c w em n (left_ne_zero_of_mul p)
    exact Classical.byContradiction fun h => right_ne_zero_of_mul p (hit_no h)

end Screening.Split.High
