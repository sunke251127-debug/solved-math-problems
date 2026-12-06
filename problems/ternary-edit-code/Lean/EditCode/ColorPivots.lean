import EditCode.BitColor
import EditCode.BitCapacity

namespace EditCode.ColorPivots

open BitSearch (Has Contains pivot)
open BitColor (minus colorClass class_independent)

/-- Remove up to k independent color classes. Any larger clique must meet the remainder. -/
def trim (adj : Word → Nat) : Nat → Nat → Nat
  | 0, p => p
  | k+1, p => if p = 0 then 0 else trim adj k (minus p (colorClass adj 729 p))

private theorem disjoint_bound (adj : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → Has (adj x) y)
    {k p : Nat} {c : List Word} (hc : ValidCode c) (hin : Contains p c)
    (miss : ∀ w ∈ c, ¬Has (trim adj k p) w) : c.length ≤ k := by
  induction k generalizing p c with
  | zero =>
    cases c with
    | nil => simp
    | cons w ws => exact False.elim <| miss w List.mem_cons_self (hin w List.mem_cons_self)
  | succ k ih =>
    by_cases empty : p = 0
    · subst p
      cases c with
      | nil => simp
      | cons w ws => have := hin w List.mem_cons_self; simp [Has] at this
    · let paint := colorClass adj 729 p
      let pred := fun w : Word => paint.testBit w.val
      let hits := c.filter pred
      have one : hits.length ≤ 1 := by
        have hv : ValidCode hits := hc.sublist (List.filter_sublist ..)
        have inside := fun w (hw : w ∈ hits) => (List.mem_filter.mp hw).2
        cases he : hits with
        | nil => simp
        | cons x xs =>
          cases xs with
          | nil => simp
          | cons y ys =>
            rw [he] at hv
            have hxy := (List.pairwise_cons.mp hv).1 y List.mem_cons_self
            exact False.elim (class_independent adj sound 729 p
              (inside x (by simp [he])) (inside y (by simp [he])) hxy)
      have keep := ih (p := minus p paint) (c := c.filter (fun w => !pred w))
        (hc.sublist (List.filter_sublist ..)) (by
          intro w hw
          obtain ⟨hcw,no⟩ := List.mem_filter.mp hw
          have all := hin w hcw
          simpa [Has,all,pred,paint] using no) (by
          intro w hw
          simpa [trim,empty,paint] using miss w (List.mem_filter.mp hw).1)
      have parts (xs : List Word) : (xs.filter pred).length +
          (xs.filter (fun w => !pred w)).length = xs.length := by
        induction xs with
        | nil => rfl
        | cons w ws ih' => cases hv : pred w <;> simp [hv] <;> omega
      have total := parts c
      change (c.filter pred).length ≤ 1 at one
      omega

/-- Branch only on vertices outside the first k colors. Each excluded pivot is
    dropped from both the pivot list and the full candidate pool. -/
def branches (adj : Word → Nat) (recur : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | _, 0, _, _ => false
  | 0, _+1, _, _ => true
  | f+1, choices, pool, common =>
    let v := pivot choices
    let rest := minus pool (2^v.val)
    recur (rest &&& adj v) (common &&& adj v) ||
      branches adj recur f (BitSearch.tail choices) rest common

private theorem in_minus_pivot {p : Nat} {v w : Word} (h : Has p w) (hne : w ≠ v) :
    Has (minus p (2^v.val)) w := by
  have ne : v.val ≠ w.val := fun e => hne (Fin.ext e.symm)
  simp [Has,h,ne]

private theorem branches_complete (adj : Word → Nat) (recur : Nat → Nat → Bool)
    (sound : ∀ {x y}, Compatible x y → Has (adj x) y)
    {f choices pool common k : Nat} {A B : List Word} (ha : ValidCode A)
    (hpool : Contains pool A) (hk : k+1 ≤ A.length)
    (cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y) (hcommon : Contains common B)
    (hit : ∃ w ∈ A, Has choices w)
    (done : ∀ {r : List Word} {p u : Nat}, ValidCode r → Contains p r → k ≤ r.length →
      (∀ x ∈ r, ∀ y ∈ B, Compatible x y) → Contains u B → recur p u = true) :
    branches adj recur f choices pool common = true := by
  induction f generalizing choices pool with
  | zero =>
    cases choices with
    | zero => obtain ⟨w,_,hw⟩ := hit; simp [Has] at hw
    | succ n => rfl
  | succ f ih =>
    cases choices with
    | zero => obtain ⟨w,_,hw⟩ := hit; simp [Has] at hw
    | succ n =>
      let v := pivot (n+1)
      simp only [branches,Bool.or_eq_true]
      by_cases h : v ∈ A
      · left
        obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := Compatible) (fun h => h.symm) ha h
        apply done hr _ (by omega) (fun x hx => cross x (hm x hx).1)
          (fun y hy => BitSearch.in_inter (hcommon y hy) (sound (cross _ h y hy)))
        intro w hw
        have wo := hm w hw
        have dne : w ≠ v := by
          intro eq
          have hh : Compatible w w := eq ▸ wo.2
          simp [Compatible,distance] at hh
        exact BitSearch.in_inter (in_minus_pivot (hpool w wo.1) dne) (sound wo.2)
      · right
        obtain ⟨w,hw,bit⟩ := hit
        have diff : ∀ z ∈ A, z ≠ v := fun z hz eq => h (eq ▸ hz)
        exact ih (fun z hz => in_minus_pivot (hpool z hz) (diff z hz))
          ⟨w,hw,BitSearch.in_tail bit (diff w hw)⟩

def choose (adj : Word → Nat) (finish : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, common => finish common
  | k+1, pool, common =>
    if !BitCapacity.enough (k+1) pool then false else
      branches adj (choose adj finish k) 730 (trim adj k pool) pool common

theorem choose_complete (adj : Word → Nat) (finish : Nat → Bool)
    (sound : ∀ {x y}, Compatible x y → Has (adj x) y)
    {k pool common : Nat} {A B : List Word} (ha : ValidCode A)
    (hpool : Contains pool A) (hk : k ≤ A.length)
    (cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y) (hcommon : Contains common B)
    (done : ∀ us, Contains us B → finish us = true) :
    choose adj finish k pool common = true := by
  induction k generalizing A pool common with
  | zero => exact done _ hcommon
  | succ k ih =>
    have yes := BitCapacity.complete ha.nodup hpool hk
    simp only [choose,yes,Bool.not_true,Bool.false_eq_true,if_false]
    apply branches_complete adj _ sound ha hpool hk cross hcommon _ (fun hr hp hl hx hu =>
      ih hr hp hl hx hu)
    apply Classical.byContradiction
    intro nohit
    have lim := disjoint_bound adj sound ha hpool
      (fun w hw hh => nohit ⟨w,hw,hh⟩)
    omega

end EditCode.ColorPivots
