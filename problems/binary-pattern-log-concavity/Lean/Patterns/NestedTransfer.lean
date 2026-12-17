import Patterns.WeightedWords
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Nested run thresholds with arbitrary gaps. Index i starts at zero and
represents the extra pattern u^(a i+1) (!u)^(b i+1). The base transition
is counted separately. -/

noncomputable section
namespace Patterns.Nested

open TwoRun Weighted

structure Chain where
  a : ℕ → ℕ
  b : ℕ → ℕ
  ha : Monotone a
  hb : Monotone b
  hp : 1 ≤ a 0 + b 0

namespace Chain

variable (p : Chain)

def width (i : ℕ) := p.a i + p.b i

def factor (u : Bool) (i : ℕ) :=
  block u (p.a i+1) (p.b i+1)

def extra (u : Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | l+1, w => extra u l w + occurrences (p.factor u l) w

def trigger (u : Bool) (i : ℕ) := block u (p.a i) (p.b i+1)

/-- New occurrences after prepending u. The first l extra patterns
may contribute several hits at this same position. -/
def starts (u : Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | l+1, w => starts u l w + if (p.trigger u l).isPrefixOf w then 1 else 0

theorem extra_cons (u : Bool) (l : ℕ) (w : List Bool) :
    p.extra u l (u :: w) = p.extra u l w + p.starts u l w := by
  induction l with
  | zero => rfl
  | succ i ih =>
    simp only [extra, starts, ih, occ_cons, factor, trigger, block,
      List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
    omega

theorem extra_other (u : Bool) (l : ℕ) (w : List Bool) :
    p.extra u l ((!u) :: w) = p.extra u l w := by
  induction l with
  | zero => rfl
  | succ i ih =>
    rw [extra, extra, ih, occ_cons]
    cases u <;> simp [factor, block, List.replicate_succ, List.isPrefixOf_cons₂]

def strand (u : Bool) (i : ℕ) := block u (p.a i) (p.b i)

private theorem strand_eq (u : Bool) (i : ℕ) :
    p.trigger u i = p.strand u i ++ [!u] := by
  simp [trigger, strand, block, List.replicate_succ']

private theorem pref_long (u : Bool) (a b x : ℕ) (h : a < x) (w : List Bool) :
    (block u (a+1) (b+1)).isPrefixOf (u :: (List.replicate x u ++ w)) = false := by
  induction a generalizing x with
  | zero =>
    cases x with
    | zero => omega
    | succ x => cases u <;> rfl
  | succ a ih =>
    cases x with
    | zero => omega
    | succ x =>
      simpa only [block, List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
        using ih x (by omega)

private theorem runs_prefix (u : Bool) (b y : ℕ) (h : b ≤ y) (xs : List Bool) :
    (List.replicate (b+1) u).isPrefixOf (List.replicate y u ++ u :: xs) = true := by
  induction b generalizing y with
  | zero =>
    cases y <;> simp [List.replicate_succ]
  | succ b ih =>
    cases y with
    | zero => omega
    | succ y =>
      rw [List.replicate_succ (n := b+1), List.replicate_succ (n := y),
        List.cons_append, List.isPrefixOf_cons₂_self]
      exact ih y (by omega)

private theorem pref_exact (u : Bool) (a b y : ℕ) (h : b ≤ y) (xs : List Bool) :
    (block u (a+1) (b+1)).isPrefixOf (u :: (block u a y ++ (!u) :: xs)) = true := by
  induction a with
  | zero =>
    simpa only [block, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, List.isPrefixOf_cons₂_self] using runs_prefix (!u) b y h xs
  | succ a ih =>
    simpa only [block, List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
      using ih

private theorem no_first_hit (u : Bool) (a b x y : ℕ) (hx : x ≤ a) (xs : List Bool) :
    occurrences [!u,u] (block u x y ++ (!u) :: xs) = occurrences [!u,u] ((!u) :: xs) ∧
    occurrences (block u (a+1) (b+1)) (block u x y ++ (!u) :: xs) =
      occurrences (block u (a+1) (b+1)) ((!u) :: xs) := by
  rw [block, List.append_assoc]
  cases y with
  | zero => exact drop_first u a b x hx xs
  | succ y =>
    rw [List.replicate_succ, List.cons_append]
    have h := drop_first u a b x hx (List.replicate y (!u) ++ (!u) :: xs)
    rw [h.1, h.2]
    simpa only [List.replicate_succ, List.cons_append] using drop_second u a b (y+1) xs

private theorem one_first_hit (u : Bool) (a b x y : ℕ) (hx : a ≤ x) (hy : b ≤ y)
    (xs : List Bool) :
    occurrences (block u (a+1) (b+1)) (u :: (block u x y ++ (!u) :: xs)) =
      1 + occurrences (block u (a+1) (b+1)) ((!u) :: xs) := by
  induction x, hx using Nat.le_induction with
  | base =>
    rw [occ_cons, pref_exact u a b y hy xs, if_pos rfl, (no_first_hit u a b a y le_rfl xs).2]
  | succ x hx ih =>
    have h := pref_long u a b (x+1) (by omega) (List.replicate y (!u) ++ (!u) :: xs)
    rw [occ_cons, show block u (x+1) y ++ (!u) :: xs =
      List.replicate (x+1) u ++ (List.replicate y (!u) ++ (!u) :: xs) by
        rw [block, List.append_assoc], h]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.replicate_succ, List.cons_append]
    simpa only [block, List.append_assoc] using ih

private theorem earlier (u : Bool) (i l : ℕ) (h : l ≤ i) (xs : List Bool) :
    p.extra u l (u :: (p.strand u i ++ (!u) :: xs)) = p.extra u l ((!u) :: xs) + l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hl : l ≤ i := by omega
    rw [extra, ih hl, extra]
    rw [show occurrences (p.factor u l) (u :: (p.strand u i ++ (!u) :: xs)) =
      1 + occurrences (p.factor u l) ((!u) :: xs) from
      one_first_hit u _ _ _ _ (p.ha hl) (p.hb hl) xs]
    omega

/-- At the i-th trigger the earlier i thresholds have all been met.
Later thresholds have no hit in the old prefix. All other hits are
counted in the suffix beginning with the first opposite bit kept. -/
theorem at_trigger (u : Bool) (i l : ℕ) (h : i ≤ l) (xs : List Bool) :
    let w := p.strand u i ++ (!u) :: xs
    occurrences [!u,u] w = occurrences [!u,u] ((!u) :: xs) ∧
      p.extra u l w + p.starts u i w = p.extra u l ((!u) :: xs) + i := by
  dsimp only
  refine ⟨(no_first_hit u (p.a i) (p.b i) (p.a i) (p.b i) le_rfl xs).1, ?_⟩
  induction l, h using Nat.le_induction with
  | base =>
    rw [← extra_cons]
    exact p.earlier u i i le_rfl xs
  | succ l h ih =>
    rw [extra, extra]
    have hx : occurrences (p.factor u l) (p.strand u i ++ (!u) :: xs) =
        occurrences (p.factor u l) ((!u) :: xs) :=
      (no_first_hit u (p.a l) (p.b l) (p.a i) (p.b i) (p.ha h) xs).2
    rw [hx]
    omega

/-! The entire joint distribution is determined by the ordered list
of pattern lengths in a nested chain. No unit steps are required. -/

/-- The opposite transition and the total number of extra occurrences.
An arbitrary test function retains their joint law. -/
def marked (u : Bool) (l : ℕ) (f : ℕ → ℕ → ℝ) (w : List Bool) : ℝ :=
  f (occurrences [!u,u] w) (p.extra u l w)

def side (u v : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  pref [v] n (p.marked u l f)

theorem side_zero (u v : Bool) (l : ℕ) (f : ℕ → ℕ → ℝ) :
    p.side u v l 0 f = if v = true then f 0 0 else 0 := by
  have h : p.extra u l [true] = 0 := by
    induction l with
    | zero => rfl
    | succ i ih =>
      rw [extra, ih, factor, block, occurrences]
      cases h : p.a i <;> cases u <;>
        simp [List.isPrefixOf_cons₂, List.replicate_succ, occurrences]
  cases u <;> cases v <;>
    simp [side, pref, sumWords, marked, h, occurrences, List.isPrefixOf_cons₂]

theorem opposite_step (u : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) :
    p.side u (!u) l (n+1) f =
      p.side u u l n (fun i j => f (1+i) j) + p.side u (!u) l n f := by
  unfold side
  rw [pref_cons]
  unfold pref
  rw [← sw_add]
  congr 1
  funext w
  simp only [marked, extra_other, occ_cons [!u,u] (!u)]
  cases w with
  | nil => cases u <;> simp [List.isPrefixOf_cons₂]
  | cons v vs =>
    cases u <;> cases v <;> simp [List.isPrefixOf_cons₂]

private theorem sw_sub (n : ℕ) (f g : List Bool → ℝ) :
    sumWords n (fun w => f w - g w) = sumWords n f - sumWords n g := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (sw_add n f (fun w => -1 * g w)).trans
      (congrArg (sumWords n f + ·) (sw_mul n (-1) g))

private def stage (u : Bool) (l i : ℕ) (f : ℕ → ℕ → ℝ) (w : List Bool) :=
  f (occurrences [!u,u] w) (p.extra u l w + p.starts u i w)

private def portion (u : Bool) (l n i : ℕ) (f : ℕ → ℕ → ℝ) :=
  sumWords n (fun w => p.stage u l i f (w ++ [true]))

def increment (u : Bool) (l n i : ℕ) (f : ℕ → ℕ → ℝ) :=
  if p.width i ≤ n then
    p.side u (!u) l (n-p.width i) (fun a b => f a (b+i+1) - f a (b+i))
  else 0

private theorem portion_change (u : Bool) (l n i : ℕ) (hi : i < l) (f : ℕ → ℕ → ℝ) :
    p.portion u l n (i+1) f - p.portion u l n i f = p.increment u l n i f := by
  have h : p.portion u l n (i+1) f - p.portion u l n i f =
      pref (p.trigger u i) n (fun w => p.stage u l (i+1) f w - p.stage u l i f w) := by
    unfold pref portion
    rw [← sw_sub]
    congr 1
    funext w
    split
    next => rfl
    next hh => simp [stage, starts, hh]
  have length : (p.strand u i).length = p.width i := by simp [strand, width, block]
  rw [h, strand_eq, pref_strip, length, increment]
  split
  · unfold side pref
    congr 1
    funext w
    split
    next hw =>
      obtain ⟨xs, hs⟩ := List.isPrefixOf_iff_prefix.mp hw
      change (!u) :: xs = w ++ [true] at hs
      rw [← hs]
      have hhit : (p.trigger u i).isPrefixOf (p.strand u i ++ (!u) :: xs) = true := by
        apply List.isPrefixOf_iff_prefix.mpr
        exact ⟨xs, by rw [strand_eq]; simp⟩
      have hp := p.at_trigger u i l hi.le xs
      simp only [stage, starts, hhit, if_true, hp.1, ← Nat.add_assoc, hp.2, marked]
    next => rfl
  · rfl

theorem start_step (u : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) :
    p.side u u l (n+1) f = p.side u u l n f + p.side u (!u) l n f +
      ∑ i ∈ Finset.range l, p.increment u l n i f := by
  have h : ∀ j ≤ l, p.portion u l n j f =
      p.portion u l n 0 f + ∑ i ∈ Finset.range j, p.increment u l n i f := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), ← p.portion_change u l n j hj f]
      ring
  have h₀ : p.portion u l n 0 f = p.side u u l n f + p.side u (!u) l n f := by
    simpa [portion, stage, starts, side, marked] using pref_split u n (p.marked u l f)
  have h₁ : p.side u u l (n+1) f = p.portion u l n l f := by
    unfold side
    rw [pref_cons]
    simp only [portion, stage, pref, List.isPrefixOf_nil_left, if_true, marked, extra_cons,
      occ_cons [!u,u] u]
    cases u <;> simp [List.isPrefixOf_cons₂]
  rw [h₁, h l le_rfl, h₀]

/-- Matching corresponding lengths is sufficient for equidistribution.
We keep the first bit, the opposite transition and all extra hits. -/
theorem side_congr (p' : Chain) (u : Bool) (l : ℕ)
    (hw : ∀ i < l, p.width i = p'.width i) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    p.side u u l n f = p'.side u u l n f ∧
    p.side u (!u) l n f = p'.side u (!u) l n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp only [side_zero, and_self]
    | succ n =>
      constructor
      · rw [start_step, start_step, (ih n (by omega) f).1, (ih n (by omega) f).2]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        unfold increment
        rw [hw i (Finset.mem_range.mp hi)]
        split
        · exact (ih _ (by omega) _).2
        · rfl
      · rw [opposite_step, opposite_step, (ih n (by omega) _).1, (ih n (by omega) f).2]

/-- Translate from the opposite transition [!u,u] to the selected
transition [base,!base] using the first bit v and the fixed last one. -/
def recode (base u v : Bool) (a : ℕ) : ℕ :=
  if base = !u then a else if u then a - (if v then 0 else 1)
  else a + (if v then 0 else 1)

def joint (base u : Bool) (l : ℕ) (f : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => sumWords n (fun w =>
      f (occurrences [base,!base] (w ++ [true])) (p.extra u l (w ++ [true])))

private theorem recode_eq (base u v : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) :
    pref [v] n (fun w => f (occurrences [base,!base] w) (p.extra u l w)) =
      p.side u v l n (fun a b => f (recode base u v a) b) := by
  unfold side pref
  congr 1
  funext w
  split
  next hw =>
    have hx : [false].isPrefixOf (w ++ [true]) = !v := by
      cases w with
      | nil => cases v <;> simp_all [List.isPrefixOf_cons₂]
      | cons t ts => cases v <;> cases t <;> simp_all [List.isPrefixOf_cons₂]
    have h := balance w
    rw [hx] at h
    unfold marked
    change f _ _ = f _ _
    congr 1
    cases base <;> cases u <;> cases v <;> simp [recode] at * <;> omega
  next => rfl

theorem joint_succ (base u : Bool) (l n : ℕ) (f : ℕ → ℕ → ℝ) :
    p.joint base u l f (n+1) =
      p.side u u l n (fun a b => f (recode base u u a) b) +
      p.side u (!u) l n (fun a b => f (recode base u (!u) a) b) := by
  rw [← recode_eq, ← recode_eq]
  exact pref_split u n (fun w => f (occurrences [base,!base] w) (p.extra u l w))

theorem joint_congr (p' : Chain) (base u : Bool) (l : ℕ)
    (hw : ∀ i < l, p.width i = p'.width i) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    p.joint base u l f n = p'.joint base u l f n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [joint_succ, joint_succ, (p.side_congr p' u l hw n _).1, (p.side_congr p' u l hw n _).2]

/-- Actual count at length n and score k with weight z per extra hit. -/
def count (base u : Bool) (l : ℕ) (z : ℝ) (n k : ℕ) :=
  p.joint base u l (mark z k) n

theorem count_congr (p' : Chain) (base u : Bool) (l : ℕ)
    (hw : ∀ i < l, p.width i = p'.width i) (z : ℝ) (n k : ℕ) :
    p.count base u l z n k = p'.count base u l z n k :=
  p.joint_congr p' base u l hw n (mark z k)

/-- A representative moving the entire excess length to the first run. -/
def packed : Chain where
  a := p.width
  b := fun _ => 0
  ha := fun _ _ h => Nat.add_le_add (p.ha h) (p.hb h)
  hb := fun _ _ _ => le_rfl
  hp := by simpa only [width, Nat.add_zero] using p.hp

theorem count_packed (base u : Bool) (l : ℕ) (z : ℝ) (n k : ℕ) :
    p.count base u l z n k = p.packed.count base u l z n k :=
  p.count_congr p.packed base u l (fun _ _ => rfl) z n k

end Chain
end Patterns.Nested
