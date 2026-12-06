import EditCode.ColorPivots
import EditCode.Reduction

namespace EditCode.ResidualRows

def masks : Vector Nat 3 := Vector.ofFn fun i => BitSearch.mask (fun w => firstSymbol w == i)
def rowMask (i : Digit) := masks[i.val]

theorem has_row {i : Digit} {w : Word} (hi : firstSymbol w = i) : BitSearch.Has (rowMask i) w := by
  simpa only [rowMask,masks,Vector.getElem_ofFn] using
    BitSearch.in_mask (fun v => firstSymbol v == i) (beq_iff_eq.mpr hi)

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

def ordered (adj : Word → Nat) (i j : Digit) (a b p : Nat) : Bool :=
  ColorPivots.choose adj
    (fun vs => ColorPivots.choose adj (fun _ => true) b vs 0)
    a (p &&& rowMask i) (p &&& rowMask j)

private theorem ordered_complete (adj : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (adj x) y)
    {xs : List Word} (hc : ValidCode xs) {p : Nat} (hin : BitSearch.Contains p xs)
    {i j : Digit} (ne : i ≠ j) {a b : Nat}
    (ha : a ≤ symbolCount xs firstSymbol i) (hb : b ≤ symbolCount xs firstSymbol j) :
    ordered adj i j a b p = true := by
  let A := symbolSection xs firstSymbol i
  let B := symbolSection xs firstSymbol j
  have va : ValidCode A := hc.sublist (List.filter_sublist ..)
  have vb : ValidCode B := hc.sublist (List.filter_sublist ..)
  refine ColorPivots.choose_complete adj _ sound va ?_ ha (B := B) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,e⟩ := List.mem_filter.mp hx
    exact BitSearch.in_inter (hin x h) (has_row (beq_iff_eq.mp e))
  · intro x hx y hy
    obtain ⟨h,e⟩ := List.mem_filter.mp hx
    obtain ⟨g,f⟩ := List.mem_filter.mp hy
    apply different hc h g
    intro eq
    subst y
    exact ne ((beq_iff_eq.mp e).symm.trans (beq_iff_eq.mp f))
  · intro y hy
    obtain ⟨h,e⟩ := List.mem_filter.mp hy
    exact BitSearch.in_inter (hin y h) (has_row (beq_iff_eq.mp e))
  · intro vs hv
    refine ColorPivots.choose_complete adj _ sound vb hv hb (B := []) ?_ ?_ ?_
    · simp
    · simp [BitSearch.Contains]
    · simp

/-- Number of greedy independent classes, truncated at the only useful target size. -/
def capacity (adj : Word → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, p => if p = 0 then 0 else 1 + capacity adj k (BitColor.minus p (BitColor.colorClass adj 729 p))

private theorem cut_at_capacity (adj : Word → Nat) (k p : Nat)
    (small : capacity adj k p < k) : BitColor.cut adj (capacity adj k p) p = true := by
  induction k generalizing p with
  | zero => simp [capacity] at small
  | succ k ih =>
    by_cases h : p = 0
    · simp [capacity,h,BitColor.cut]
    · simp only [capacity,h,if_false] at small ⊢
      have child := ih (BitColor.minus p (BitColor.colorClass adj 729 p)) (by omega)
      rw [Nat.add_comm,BitColor.cut]
      simp [h,child]

private theorem fit (adj : Word → Nat) (sound : ∀ {x y}, Compatible x y → BitSearch.Has (adj x) y)
    {k a p : Nat} {c : List Word} (hc : ValidCode c) (inside : BitSearch.Contains p c)
    (hk : a ≤ k) (ha : a ≤ c.length) : a ≤ capacity adj k p := by
  apply Nat.le_of_not_gt
  intro short
  have cut := cut_at_capacity adj k p (by omega)
  have bound := BitColor.cut_bound adj sound cut hc inside
  omega

/-- Enumerate all exact splits of the required residual size, and always choose
    the larger leading-digit section first. -/
def test (adj : Word → Nat) (r p : Nat) : Bool :=
  let one := capacity adj r (p &&& rowMask 1)
  let two := capacity adj r (p &&& rowMask 2)
  (List.range (r+1)).any fun a =>
    let b := r-a
    decide (a ≤ one ∧ b ≤ two) &&
      (if b ≤ a then ordered adj 1 2 a b p else ordered adj 2 1 b a p)

theorem complete (adj : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (adj x) y)
    {xs : List Word} (hc : ValidCode xs) {p r : Nat} (hin : BitSearch.Contains p xs)
    (none : ∀ w ∈ xs, firstSymbol w ≠ 0) (hr : r ≤ xs.length) : test adj r p = true := by
  let ys := xs.take r
  have vy : ValidCode ys := hc.take r
  have len : ys.length = r := by simp [ys,List.length_take,Nat.min_eq_left hr]
  have sub : ∀ w ∈ ys, w ∈ xs := fun _ h => List.mem_of_mem_take h
  have inside : BitSearch.Contains p ys := fun w h => hin w (sub w h)
  have zero : symbolCount ys firstSymbol 0 = 0 := by
    change (ys.filter (fun w => firstSymbol w == 0)).length = 0
    rw [List.filter_eq_nil_iff.mpr (fun w hw => by simpa using none w (sub w hw))]
    rfl
  let a := symbolCount ys firstSymbol 1
  let b := symbolCount ys firstSymbol 2
  have sum : a+b=r := by have t := symbolCount_sum ys firstSymbol; omega
  apply List.any_eq_true.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  have val : r-a=b := by omega
  dsimp only
  rw [val]
  have capacities (i : Digit) : symbolCount ys firstSymbol i ≤ capacity adj r (p &&& rowMask i) := by
    let part := symbolSection ys firstSymbol i
    have vp : ValidCode part := vy.sublist (List.filter_sublist ..)
    apply fit adj sound vp _ _ (Nat.le_refl part.length)
    · intro w hw
      obtain ⟨h,e⟩ := List.mem_filter.mp hw
      exact BitSearch.in_inter (inside w h) (has_row (beq_iff_eq.mp e))
    · have le := List.length_filter_le (fun w => firstSymbol w == i) ys
      simpa only [part,symbolSection,len] using le
  have pre : a ≤ capacity adj r (p &&& rowMask 1) ∧ b ≤ capacity adj r (p &&& rowMask 2) :=
    ⟨capacities 1,capacities 2⟩
  simp only [decide_eq_true pre,Bool.true_and]
  by_cases h : b ≤ a
  · simp only [h,if_true]
    exact ordered_complete adj sound vy inside (by decide) (Nat.le_refl a) (Nat.le_refl b)
  · simp only [h,if_false]
    exact ordered_complete adj sound vy inside (by decide) (Nat.le_refl b) (Nat.le_refl a)

end EditCode.ResidualRows
