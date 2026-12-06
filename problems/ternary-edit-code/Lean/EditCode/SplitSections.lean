import EditCode.BitCapacity
import EditCode.PrefixProfiles

namespace EditCode.SplitSections

open BitSearch (Contains Has pivot)

inductive Label where
  | sub (t : Digit)
  | one
  | two
  deriving DecidableEq

def label (w : Word) : Label :=
  if firstSymbol w = 0 then .sub (SixSections.second w) else
    if firstSymbol w = 1 then .one else .two

def group (c : List Word) (s : Label) := c.filter fun w => label w == s

def bucket : Label → Nat
  | .sub s => PackedSections.bucket (some s)
  | .one => BitSearch.mask (fun w => firstSymbol w == 1)
  | .two => BitSearch.mask (fun w => firstSymbol w == 2)

private theorem digits3 (i : Digit) : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ x : Digit, x = 0 ∨ x = 1 ∨ x = 2) i

private theorem sub_pred (w : Word) (s : Digit) :
    (label w == .sub s) = (PackedSections.label w == some s) := by
  rcases digits3 (firstSymbol w) with h|h|h <;>
    simp [label,PackedSections.label,h]
  by_cases eq : SixSections.second w = s
  · simp [eq]
  · simp [beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr (show Label.sub (SixSections.second w) ≠ Label.sub s from fun e => eq (Label.sub.inj e))]

private theorem one_pred (w : Word) : (label w == .one) = (firstSymbol w == 1) := by
  rcases digits3 (firstSymbol w) with h|h|h <;> simp [label,h]
private theorem two_pred (w : Word) : (label w == .two) = (firstSymbol w == 2) := by
  rcases digits3 (firstSymbol w) with h|h|h <;> simp [label,h]

theorem group_sub (c : List Word) (i : Digit) : group c (.sub i) = PackedSections.slice c (some i) :=
  List.filter_congr (fun x _ => sub_pred x i)
theorem group_one (c : List Word) : (group c .one).length = symbolCount c firstSymbol 1 :=
  congrArg List.length (List.filter_congr (fun x _ => one_pred x))
theorem group_two (c : List Word) : (group c .two).length = symbolCount c firstSymbol 2 :=
  congrArg List.length (List.filter_congr (fun x _ => two_pred x))

theorem in_bucket {w : Word} (s : Label) (h : (label w == s) = true) : Has (bucket s) w := by
  cases s with
  | sub t => exact PackedSections.in_bucket (some t) ((sub_pred w t) ▸ h)
  | one => exact BitSearch.in_mask _ ((one_pred w) ▸ h)
  | two => exact BitSearch.in_mask _ ((two_pred w) ▸ h)

abbrev Quota := Label × Nat

/-- Drop branches as soon as a later label lacks its required number of surviving
    words. Only the two full rows need the greedy-color bound. -/
def choose (neighbors : Word → Nat) (colored : Bool) (guard finish : Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | _, 0, _, common => finish common
  | 0, _+1, _, _ => true
  | f+1, k+1, pool, common =>
    if !BitCapacity.enough (k+1) pool || (colored && BitColor.cut neighbors k pool) then false else
      let v := pivot pool
      let adj := neighbors v
      let rest := pool ^^^ (2^v.val)
      let next := common &&& adj
      (guard next && choose neighbors colored guard finish f k (rest &&& adj) next) ||
        choose neighbors colored guard finish f (k+1) rest common

theorem choose_complete (neighbors : Word → Nat) (colored : Bool) (guard finish : Nat → Bool)
    (sound : ∀ {x y}, Compatible x y → Has (neighbors x) y)
    {f k pool common : Nat} {A B : List Word} (ha : ValidCode A)
    (hpool : Contains pool A) (hk : k ≤ A.length)
    (cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y) (hcommon : Contains common B)
    (allow : ∀ us, Contains us B → guard us = true)
    (done : ∀ us, Contains us B → finish us = true) :
    choose neighbors colored guard finish f k pool common = true := by
  induction f generalizing A k pool common with
  | zero => cases k with
            | zero => exact done _ hcommon
            | succ k => rfl
  | succ f ih =>
    cases k with
    | zero => exact done _ hcommon
    | succ k =>
      have he := BitCapacity.complete ha.nodup hpool hk
      have notCut : BitColor.cut neighbors k pool = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        have := BitColor.cut_bound neighbors sound ok ha hpool
        omega
      simp only [choose,he,notCut,Bool.not_true,Bool.and_false,Bool.false_or,
        Bool.false_eq_true,if_false,Bool.or_eq_true,Bool.and_eq_true]
      by_cases h : pivot pool ∈ A
      · left
        have nc : Contains (common &&& neighbors (pivot pool)) B :=
          fun y hy => BitSearch.in_inter (hcommon y hy) (sound (cross _ h y hy))
        refine ⟨allow _ nc,?_⟩
        obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := Compatible) (fun h => h.symm) ha h
        apply ih hr _ (by omega) (fun x hx => cross x (hm x hx).1) nc
        intro y hy
        have hy' := hm y hy
        have hne : y ≠ pivot pool := by
          intro e
          have hh : Compatible y y := e ▸ hy'.2
          simp [Compatible,distance] at hh
        exact BitSearch.in_inter (BitSearch.in_tail (hpool y hy'.1) hne) (sound hy'.2)
      · right
        exact ih ha (fun y hy => BitSearch.in_tail (hpool y hy) (fun e => h (e ▸ hy))) hk cross hcommon

def room (todo : List Quota) (us : Nat) :=
  todo.all fun e => BitCapacity.enough e.2 (us &&& bucket e.1)

def test (neighbors : Word → Nat) : List Quota → Nat → Bool
  | [], _ => true
  | (t,n)::ts, common =>
    let colored := match t with | .sub _ => false | _ => true
    choose neighbors colored (room ts) (test neighbors ts) 730 n (common &&& bucket t) common

private theorem different {c : List Word} (hc : ValidCode c)
    {x y : Word} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) : Compatible x y := by
  induction c with
  | nil => simp at hx
  | cons a as ih =>
    have ⟨ha,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact (ha x hx).symm
      · exact ih ht hx hy

theorem test_complete (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    (todo : List (Label × Nat)) {c : List Word} {common : Nat}
    (hd : (todo.map Prod.fst).Nodup) (hc : ValidCode c) (hin : BitSearch.Contains common c)
    (hq : ∀ e ∈ todo, e.2 ≤ (group c e.1).length) : test neighbors todo common = true := by
  induction todo generalizing c common with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨t,n⟩
    let A := group c t
    let B := c.filter (fun w => label w != t)
    have ha : ValidCode A := hc.sublist (List.filter_sublist ..)
    have hb : ValidCode B := hc.sublist (List.filter_sublist ..)
    have pool : BitSearch.Contains (common &&& bucket t) A := by
      intro w hw
      have h := List.mem_filter.mp hw
      exact BitSearch.in_inter (hin _ h.1) (in_bucket _ h.2)
    have size : n ≤ A.length := hq (t,n) List.mem_cons_self
    have cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y := by
      intro x hx y hy
      obtain ⟨hx1,hx2⟩ := List.mem_filter.mp hx
      obtain ⟨hy1,hy2⟩ := List.mem_filter.mp hy
      apply different hc hx1 hy1
      intro eq
      subst y
      exact (bne_iff_ne.mp hy2) (beq_iff_eq.mp hx2)
    have hcommon : BitSearch.Contains common B := fun w hw => hin w (List.mem_filter.mp hw).1
    have quotaB (e : Quota) (he : e ∈ es) : e.2 ≤ (group B e.1).length := by
      have hdd := List.nodup_cons.mp hd
      have hne : e.1 ≠ t := by
        intro eq
        exact hdd.1 (eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
      have same : group B e.1 = group c e.1 := by
        simp only [B,group,List.filter_filter]
        apply List.filter_congr
        intro w _
        by_cases hy : label w = e.1
        · simp [hy,hne]
        · simp [hy]
      rw [same]
      exact hq e (List.mem_cons_of_mem _ he)
    have done (us : Nat) (hu : Contains us B) : test neighbors es us = true :=
      ih (List.nodup_cons.mp hd).2 hb hu quotaB
    have allow (us : Nat) (hu : Contains us B) : room es us = true := by
      apply List.all_eq_true.mpr
      intro e he
      have hvg : ValidCode (group B e.1) := hb.sublist (List.filter_sublist ..)
      apply BitCapacity.complete hvg.nodup (hk := quotaB e he)
      intro w hw
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hw
      exact BitSearch.in_inter (hu _ h1) (in_bucket _ h2)
    exact choose_complete neighbors _ _ _ sound ha pool size cross hcommon allow done

end EditCode.SplitSections
