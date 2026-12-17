import Patterns.ConvSplit
import Patterns.ConvQuadratic

/-! Sum the three terms of the quadratic inequality at a fixed outer total.
The first two terms move two places to the left or right. -/

noncomputable section
open Finset
namespace Patterns.Conv

/-- Unnormalized average over splits of n. -/
def weighted (a b : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), w i (n-i) * (a i * b (n-i))

/-- D i is a distance assigned to the ith position. No monotonicity
or regularity is assumed. Only the first position may be singular. -/
structure Gauge (c : ℝ) (D : ℕ → ℝ) : Prop where
  first : 0 ≤ D 0
  pos : ∀ i, 0 < D (i+1)
  lower : ∀ i, c ≤ D (i+1)
  strict : ∀ i, c < D (i+2)

def linearGauge (s : ℝ) (i : ℕ) : ℝ := i+s

theorem linearGauge_valid {s c : ℝ} (hs : 0 ≤ s) (hc : c ≤ 1) :
    Gauge c (linearGauge s) := by
  constructor
  · simpa [linearGauge] using hs
  all_goals
    intro i
    simp only [linearGauge, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) i]

/-- The contribution at a lower split (i,j) from the row two steps above. -/
def outer (D E : ℕ → ℝ) (c : ℝ) (a b p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  normRatio c (D (i+2)) * p (i+1)^2 * (a (i+2)*b j) +
  normRatio c (E (j+2)) * (1-p i)^2 * (a i*b (j+2)) +
  2 * p (i+1) * (1-p i) * (a (i+1)*b (j+1))

variable {D E : ℕ → ℝ} {c r : ℝ} {a b p : ℕ → ℝ} {n : ℕ}

private theorem outer_inside (hd : Gauge c D) (he : Gauge c E) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (h : Split a b n r p)
    (i j : ℕ) (hij : i+j=n) :
    normRatio c (D (i+1)+E (j+1)) * (a (i+1)*b (j+1)) ≤
      normRatio c (D (i+1))*p i^2*(a (i+1)*b (j+1)) +
      normRatio c (E (j+1))*(1-p (i+1))^2*(a (i+1)*b (j+1)) +
      2*p (i+1)*(1-p i)*(a (i+1)*b (j+1)) := by
  have hu (hx : D (i+1)=c) : p i = 0 := by
    cases i with
    | zero => exact h.first
    | succ k => exact False.elim ((hd.strict k).ne hx.symm)
  have hv (hy : E (j+1)=c) : 1-p (i+1) = 0 := by
    cases j with
    | zero => rw [show i=n by omega, h.last, sub_self]
    | succ k => exact False.elim ((he.strict k).ne hy.symm)
  have hq := split_quadratic hc (hd.lower i) (he.lower j)
    (by linarith [hd.lower i, he.pos j]) hu hv
  rw [sub_sub_cancel] at hq
  have e := mul_le_mul_of_nonneg_right hq (mul_nonneg (ha (i+1)) (hb (j+1)))
  linarith only [e]

private theorem reindex (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g (n+1) = 0) :
    (∑ i ∈ range (n+1), (f (i+1) + g i)) =
      (∑ i ∈ range (n+1), (f i + g (i+1))) + g 0 + f (n+1) := by
  have a := sum_range_succ' f (n+1)
  have b := sum_range_succ' g (n+1)
  rw [sum_range_succ, hf] at a
  rw [sum_range_succ, hg] at b
  rw [sum_add_distrib,sum_add_distrib]
  linarith

theorem Split.outer_le (h : Split a b n r p)
    (hd : Gauge c D) (he : Gauge c E) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    weighted a b (fun i j => normRatio c (D i+E j)) (n+2) ≤
      ∑ i ∈ range (n+1), outer D E c a b p i (n-i) := by
  let f (i : ℕ) := normRatio c (D (i+1))*p i^2*(a (i+1)*b (n+1-i))
  let g (i : ℕ) := normRatio c (E (n+1-i+1))*(1-p i)^2*(a i*b (n+2-i))
  let z (i : ℕ) := 2*p (i+1)*(1-p i)*(a (i+1)*b (n-i+1))
  have e : (∑ i ∈ range (n+1), outer D E c a b p i (n-i)) =
      (∑ i ∈ range (n+1), (f i + g (i+1) + z i)) + g 0 + f (n+1) := by
    calc
      _ = ∑ i ∈ range (n+1), (f (i+1)+g i+z i) := by
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        dsimp [f,g,z,outer]
        rw [show n+1-i=n-i+1 by omega, show n+2-i=n-i+2 by omega,
          show n+1-(i+1)=n-i by omega]
      _ = _ := by
        rw [sum_add_distrib, reindex f g (by simp [f,h.first]) (by simp [g,h.last])]
        rw [sum_add_distrib (s := range (n+1)) (f := fun i => f i+g (i+1))]
        ring
  have l : normRatio c (D 0+E (n+2)) * (a 0*b (n+2)) ≤ g 0 := by
    have hl := normRatio_anti hc (he.strict n) (le_add_of_nonneg_left hd.first)
    simp only [g,Nat.sub_zero,h.first,sub_zero,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right hl (mul_nonneg (ha _) (hb _))
  have rgt : normRatio c (D (n+2)+E 0) * (a (n+2)*b 0) ≤ f (n+1) := by
    have hr := normRatio_anti hc (hd.strict n) (le_add_of_nonneg_right he.first)
    simp only [f,Nat.sub_self,h.last,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right hr (mul_nonneg (ha _) (hb _))
  rw [e,weighted,sum_range_succ,sum_range_succ',Nat.sub_zero,Nat.sub_self]
  refine add_le_add (add_le_add ?_ l) rgt
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  dsimp [f,g,z]
  rw [show n+2-(i+1)=n-i+1 by omega, show n+1-i=n-i+1 by omega,
    show n+1-(i+1)=n-i by omega]
  exact outer_inside hd he hc ha hb h i (n-i) (by omega)

end Patterns.Conv
