import EditCode.BitSearch

namespace EditCode.BitColor

open BitSearch (Has Contains pivot)

/-- Set difference on finite masks without choosing a machine word width. -/
def minus (a b : Nat) := a ^^^ (a &&& b)

@[simp] theorem bit_minus (a b i : Nat) :
    (minus a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [minus, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

/-- Greedy independent set. The mask decreases by a pivot and all its neighbors. -/
def colorClass (neighbors : Word → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, pool =>
    if pool = 0 then 0 else
      let x := pivot pool
      let bit := 2^x.val
      let next := minus pool (bit ||| neighbors x)
      pool &&& (bit ||| colorClass neighbors f next)

private theorem class_sub (neighbors : Word → Nat) (f p : Nat) {w : Word}
    (h : Has (colorClass neighbors f p) w) : Has p w := by
  cases f with
  | zero => simp [Has,colorClass] at h
  | succ n =>
    by_cases hp : p = 0
    · simp [Has,colorClass,hp] at h
    · simp only [Has,colorClass,hp,if_false,Nat.testBit_and,Bool.and_eq_true] at h
      exact h.1

theorem class_independent (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → Has (neighbors x) y)
    (f p : Nat) {x y : Word} (hx : Has (colorClass neighbors f p) x)
    (hy : Has (colorClass neighbors f p) y) : ¬ Compatible x y := by
  induction f generalizing p with
  | zero => simp [Has,colorClass] at hx
  | succ f ih =>
    by_cases hp : p = 0
    · simp [Has,colorClass,hp] at hx
    · simp only [Has,colorClass,hp,if_false,Nat.testBit_and,Nat.testBit_or,
        Nat.testBit_two_pow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx hy
      rcases hx.2 with xp | xr <;> rcases hy.2 with yp | yr
      · have eq : x = y := Fin.ext (xp.symm.trans yp)
        subst y
        simp [Compatible,distance]
      · have eq : pivot p = x := Fin.ext xp
        intro h
        have hh := class_sub neighbors _ _ (w := y) yr
        have he := sound (eq ▸ h)
        simp [Has,he] at hh
      · have eq : pivot p = y := Fin.ext yp
        intro h
        have hh := class_sub neighbors _ _ (w := x) xr
        have he := sound (eq ▸ h.symm)
        simp [Has,he] at hh
      · exact ih _ xr yr

/-- Does repeatedly removing independent classes cover the pool in at most k colors? -/
def cut (neighbors : Word → Nat) : Nat → Nat → Bool
  | 0, p => p == 0
  | k+1, p => p == 0 || cut neighbors k (minus p (colorClass neighbors 729 p))

theorem cut_bound (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → Has (neighbors x) y)
    {k p : Nat} {c : List Word} (ok : cut neighbors k p = true)
    (hc : ValidCode c) (hin : Contains p c) : c.length ≤ k := by
  induction k generalizing p c with
  | zero =>
    have hp : p = 0 := beq_iff_eq.mp ok
    cases c with
    | nil => simp
    | cons x xs => have := hin x List.mem_cons_self; simp [Has,hp] at this
  | succ k ih =>
    simp only [cut, Bool.or_eq_true] at ok
    rcases ok with hp | rest
    · have eq : p = 0 := beq_iff_eq.mp hp
      cases c with
      | nil => simp
      | cons x xs => have := hin x List.mem_cons_self; simp [Has,eq] at this
    · let paint := colorClass neighbors 729 p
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
            exact False.elim (class_independent neighbors sound 729 p
              (inside x (by simp [he])) (inside y (by simp [he])) hxy)
      have keep := ih rest (c := c.filter (fun w => !pred w))
        (hc.sublist (List.filter_sublist ..)) (by
          intro w hw
          obtain ⟨hcw,no⟩ := List.mem_filter.mp hw
          have all := hin w hcw
          simpa [Has,all,pred,paint] using no)
      have parts (xs : List Word) : (xs.filter pred).length +
          (xs.filter (fun w => !pred w)).length = xs.length := by
        induction xs with
        | nil => rfl
        | cons w ws ih' => cases hv : pred w <;> simp [hv] <;> omega
      have split := parts c
      change (c.filter pred).length ≤ 1 at one
      omega

/-- Branch on the pivot only when independent colors leave room for the target. -/
def choose (neighbors : Word → Nat) (finish : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | _, 0, _, common => finish common
  | 0, _+1, _, _ => true
  | f+1, k+1, pool, common =>
    if !BitSearch.enough (k+1) pool || cut neighbors k pool then false else
      let v := pivot pool
      let rest := BitSearch.tail pool
      choose neighbors finish f k (rest &&& neighbors v) (common &&& neighbors v) ||
        choose neighbors finish f (k+1) rest common

theorem choose_complete (neighbors : Word → Nat) (finish : Nat → Bool)
    (sound : ∀ {x y}, Compatible x y → Has (neighbors x) y)
    {f k pool common : Nat} {A B : List Word} (ha : ValidCode A)
    (hpool : Contains pool A) (hk : k ≤ A.length)
    (cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y) (hcommon : Contains common B)
    (done : ∀ us, Contains us B → finish us = true) :
    choose neighbors finish f k pool common = true := by
  induction f generalizing A k pool common with
  | zero => cases k with
            | zero => exact done _ hcommon
            | succ k => rfl
  | succ f ih =>
    cases k with
    | zero => exact done _ hcommon
    | succ k =>
      have he := BitSearch.enough_complete ha.nodup hpool hk
      have notCut : cut neighbors k pool = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        have := cut_bound neighbors sound ok ha hpool
        omega
      simp only [choose,he,notCut,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,Bool.or_eq_true]
      by_cases h : pivot pool ∈ A
      · left
        obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := Compatible) (fun h => h.symm) ha h
        apply ih hr _ (by omega) (fun x hx => cross x (hm x hx).1)
          (fun y hy => BitSearch.in_inter (hcommon y hy) (sound (cross _ h y hy)))
        intro y hy
        have hy' := hm y hy
        have hne : y ≠ pivot pool := by
          intro e
          have hh : Compatible y y := e ▸ hy'.2
          simp [Compatible,distance] at hh
        exact BitSearch.in_inter (BitSearch.in_tail (hpool y hy'.1) hne) (sound hy'.2)
      · right
        exact ih ha (fun y hy => BitSearch.in_tail (hpool y hy) (fun e => h (e ▸ hy))) hk cross hcommon

end EditCode.BitColor
