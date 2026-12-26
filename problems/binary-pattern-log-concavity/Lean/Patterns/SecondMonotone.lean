import Patterns.SecondCast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# A rational interval test without subtraction of close quantities

Each register is nonnegative and nondecreasing in the scaled
activity. The two sides of the sign test have the same property.
Thus opposite endpoints bound the difference from either side.
-/

noncomputable section
namespace Patterns.Weighted.Second.Bounds

structure Ordered (x y : Moments ℝ) : Prop where
  m0 : 0 ≤ x.m
  c0 : 0 ≤ x.c
  e0 : 0 ≤ x.e
  m : x.m ≤ y.m
  c : x.c ≤ y.c
  e : x.e ≤ y.e

variable {x y z x' y' z' : Moments ℝ} {p d u v : ℝ}

theorem advance_order (hp : 0 ≤ p) (hd : 0 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v)
    (hx : Ordered x x') (hy : Ordered y y') :
    Ordered (advance p d u x y) (advance p d v x' y') := by
  obtain ⟨a,b,c,h,i,j⟩ := hx
  obtain ⟨e,f,g,k,l,m⟩ := hy
  have a' := a.trans h
  have b' := b.trans i
  have c' := c.trans j
  have e' := e.trans k
  have f' := f.trans l
  have g' := g.trans m
  have hv := hu.trans huv
  constructor <;> simp only [advance,initial] <;> first | positivity | gcongr

theorem run_order (hp : 0 ≤ p) (hd : 0 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    Ordered (run p d u n).1 (run p d v n).1 ∧ Ordered (run p d u n).2 (run p d v n).2 := by
  induction n with
  | zero =>
    simp only [run,initial]
    constructor <;> constructor <;> first | exact le_rfl | positivity
  | succ n ih => exact ⟨ih.2,advance_order hp hd hu huv ih.1 ih.2⟩

private theorem parts_order (n : ℕ) (hx : Ordered x x') (hy : Ordered y y')
    (hz : Ordered z z') :
    positive n x y z ≤ positive n x' y' z' ∧ negative n x y z ≤ negative n x' y' z' := by
  obtain ⟨a,b,c,h,i,j⟩ := hx
  obtain ⟨e,f,g,k,l,m⟩ := hy
  obtain ⟨r,s,t,q,v,w⟩ := hz
  have a' := a.trans h
  have b' := b.trans i
  have c' := c.trans j
  have e' := e.trans k
  have f' := f.trans l
  have g' := g.trans m
  have r' := r.trans q
  have s' := s.trans v
  have t' := t.trans w
  unfold positive negative plus minus
  constructor <;> gcongr

theorem totals_order (hp : 0 ≤ p) (hd : 0 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    (totals p d u n).1 ≤ (totals p d v n).1 ∧ (totals p d u n).2 ≤ (totals p d v n).2 := by
  obtain ⟨hx,hy⟩ := run_order hp hd hu huv n
  exact parts_order n hx hy (advance_order hp hd hu huv hx hy)

theorem interval {P d a b : ℕ} (hl : a ≤ u) (hr : u ≤ b) (n : ℕ) :
    ((totals P d b n).2 < (totals P d a n).1 →
      (totals (P:ℝ) d u n).2 < (totals (P:ℝ) d u n).1) ∧
    ((totals P d b n).1 < (totals P d a n).2 →
      (totals (P:ℝ) d u n).1 < (totals (P:ℝ) d u n).2) := by
  have h₀ := totals_order (Nat.cast_nonneg P) (Nat.cast_nonneg d) (Nat.cast_nonneg a) hl n
  have h₁ := totals_order (Nat.cast_nonneg P) (Nat.cast_nonneg d) ((Nat.cast_nonneg a).trans hl) hr n
  obtain ⟨ha,ha'⟩ := totals_cast P d a n
  obtain ⟨hb,hb'⟩ := totals_cast P d b n
  constructor
  · intro h
    exact h₁.2.trans_lt ((hb'.symm.trans_lt (Nat.cast_lt.mpr h)).trans_le (ha.le.trans h₀.1))
  · intro h
    exact h₁.1.trans_lt ((hb.symm.trans_lt (Nat.cast_lt.mpr h)).trans_le (ha'.le.trans h₀.2))

end Patterns.Weighted.Second.Bounds
