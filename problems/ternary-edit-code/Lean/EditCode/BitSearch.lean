import EditCode.MatrixSearch

namespace EditCode.BitSearch

abbrev Has (n : Nat) (w : Word) := n.testBit w.val = true
abbrev Contains (n : Nat) (c : List Word) := ∀ w ∈ c, Has n w

def maskList (p : Word → Bool) : List Word → Nat
  | [] => 0
  | w :: ws => if p w then 2^w.val ||| maskList p ws else maskList p ws

def mask (p : Word → Bool) : Nat := maskList p (List.finRange 729)

private theorem in_maskList (p : Word → Bool) {w : Word} {ws : List Word}
    (hm : w ∈ ws) (hp : p w = true) : Has (maskList p ws) w := by
  induction ws with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | hw
    · simp [Has,maskList,hp,Nat.testBit_two_pow]
    · cases h : p x <;> simp [Has,maskList,h,show (maskList p xs).testBit w.val = true from ih hw]

theorem in_mask (p : Word → Bool) {w : Word} (h : p w = true) : Has (mask p) w :=
  in_maskList p (by simp) h

def whole := 2^729 - 1
theorem in_whole (w : Word) : Has whole w := by simp [Has,whole,w.isLt]

def table : Vector Nat 729 := Vector.ofFn fun v => mask (MatrixSearch.edge v)
def adj (v : Word) : Nat := table[v.val]
theorem in_adj {x y : Word} (h : Compatible x y) : Has (adj x) y := by
  simpa only [adj,table,Vector.getElem_ofFn] using in_mask _ ((MatrixSearch.edge_spec x y).mpr h)

def pivot (n : Nat) : Word := Fin.ofNat 729 n.log2
def tail (n : Nat) : Nat := n ^^^ (2^(pivot n).val)

theorem in_tail {n : Nat} {w : Word} (h : Has n w) (hne : w ≠ pivot n) : Has (tail n) w := by
  have ne : (pivot n).val ≠ w.val := fun e => hne (Fin.ext e.symm)
  simp [Has,tail,Nat.testBit_two_pow,ne,h]

theorem in_inter {a b : Nat} {w : Word} (ha : Has a w) (hb : Has b w) : Has (a &&& b) w := by
  simp [Has,ha,hb]

def enough : Nat → Nat → Bool
  | 0, _ => true
  | k+1, n => n != 0 && enough k (tail n)

theorem enough_complete {k n : Nat} {c : List Word} (hc : c.Nodup)
    (hin : Contains n c) (hk : k ≤ c.length) : enough k n = true := by
  induction k generalizing c n with
  | zero => rfl
  | succ k ih =>
    have hn : n ≠ 0 := by
      intro e
      subst n
      cases c with
      | nil => simp at hk
      | cons y ys => have := hin y List.mem_cons_self; simp [Has] at this
    simp only [enough,bne_iff_ne.mpr hn,Bool.true_and]
    by_cases hp : pivot n ∈ c
    · obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := fun a b : Word => a ≠ b)
        (@Ne.symm Word) hc hp
      exact ih hr (fun y hy => in_tail (hin y (hm y hy).1) (Ne.symm (hm y hy).2)) (by omega)
    · exact ih hc (fun y hy => in_tail (hin y hy) (fun e => hp (e ▸ hy))) (by omega)

/-- On fuel exhaustion the conservative return preserves completeness. A search
    over 729-bit masks uses 730 steps, enough to remove every possible pivot. -/
def choose (neighbors : Word → Nat) (finish : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | _, 0, _, common => finish common
  | 0, _+1, _, _ => true
  | f+1, k+1, pool, common =>
    if !enough (k+1) pool then false else
      let v := pivot pool
      let rest := tail pool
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
      have he := enough_complete ha.nodup hpool hk
      simp only [choose,he,Bool.not_true,Bool.false_eq_true,if_false,Bool.or_eq_true]
      by_cases h : pivot pool ∈ A
      · left
        obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := Compatible) (fun h => h.symm) ha h
        apply ih hr _ (by omega) (fun x hx => cross x (hm x hx).1)
          (fun y hy => in_inter (hcommon y hy) (sound (cross _ h y hy)))
        intro y hy
        have hy' := hm y hy
        have hne : y ≠ pivot pool := by
          intro e
          have hh : Compatible y y := e ▸ hy'.2
          simpa [Compatible,distance] using hh
        exact in_inter (in_tail (hpool y hy'.1) hne) (sound hy'.2)
      · right
        exact ih ha (fun y hy => in_tail (hpool y hy) (fun e => h (e ▸ hy))) hk cross hcommon

end EditCode.BitSearch
