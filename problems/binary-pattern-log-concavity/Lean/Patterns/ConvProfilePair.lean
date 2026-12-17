import Patterns.ConvFinite

/-! Two monotone functions of the distances to the ends. At a given
output split both distances in each contributing row are bounded by the
corresponding aggregate distances. -/

noncomputable section
namespace Patterns.Conv

/-- A function of distance whose scaled deficit decreases on [1,∞). -/
structure DistanceLaw where
  value : ℝ → ℝ
  nonneg : ∀ x, 1 ≤ x → 0 ≤ value x
  one : ∀ x, 1 ≤ x → value x ≤ 1
  anti : ∀ x y, 1 ≤ x → x ≤ y → value y ≤ value x

def DistanceLaw.factor (f : DistanceLaw) (x : ℝ) := 1-f.value x/x

structure PairedLaw (f g : DistanceLaw) (s M : ℝ) (a : ℕ → ℝ) : Prop where
  shift : 0 ≤ s
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  cap : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M
  step : ∀ i : ℕ, 0 < a i → 0 < a (i+1) →
    a i*a (i+2) ≤ f.factor (i+s+2) * g.factor (M-i) * a (i+1)^2

variable {s t M N : ℝ} {a b : ℕ → ℝ} {f g : DistanceLaw}

private theorem weaken_factor (f : DistanceLaw) {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    0 ≤ f.factor x ∧ f.factor x ≤ 1-f.value y/x := by
  have hp : 0 < x := by linarith
  unfold DistanceLaw.factor
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ hp]
    linarith [f.one x hx]
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (f.anti x y hx hy) hp.le) _

private theorem weaken_row (h : PairedLaw f g s M a) {X Y : ℝ}
    (i : ℕ) (hi : 0 < a i) (hx : i+s+2 ≤ X) (hy : M-i ≤ Y) :
    Step s (f.value X) a i (reserve (g.value Y) M i) := by
  rcases (h.nn (i+1)).eq_or_lt with e|hp
  · have hz : a (i+2) = 0 := by
      by_contra hne
      exact (h.interval (show i ≤ i+1 by omega) (by omega) hi
        (lt_of_le_of_ne (h.nn _) (Ne.symm hne))).ne e
    simp [Step, hz, ← e]
  have h₁ : 1 ≤ (i:ℝ)+s+2 := by linarith [h.shift,Nat.cast_nonneg (α := ℝ) i]
  have h₂ : 1 ≤ M-(i:ℝ) := by
    have hh := h.cap (i+1) hp
    push_cast at hh
    linarith
  rw [Step.ratio_iff h.shift (f.one X (h₁.trans hx)),reserve,
    max_eq_left (by linarith : 0 ≤ M-(i:ℝ))]
  have lf := weaken_factor f h₁ hx
  have rg := weaken_factor g h₂ hy
  exact (h.step i hi hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul lf.2 rg.2 rg.1 (lf.1.trans lf.2)) (sq_nonneg _))

/-- Closure for arbitrary distance laws, including unequal powers at the two ends. -/
theorem PairedLaw.convolve (ha : PairedLaw f g s M a) (hb : PairedLaw f g t N b) :
    PairedLaw f g (s+t) (M+N) (Patterns.Conv.convolve a b) := by
  have cap := cap_convolve ha.nn hb.nn ha.cap hb.cap
  refine ⟨add_nonneg ha.shift hb.shift, convolve_nn ha.nn hb.nn,
    convolve_interval ha.nn hb.nn ha.interval hb.interval, cap, ?_⟩
  intro n _ hn
  let X := (n:ℝ)+(s+t)+2
  let Y := M+N-(n:ℝ)
  have hx : 1 ≤ X := by dsimp [X]; linarith [ha.shift,hb.shift,Nat.cast_nonneg (α := ℝ) n]
  have hy : 1 ≤ Y := by
    have hh := cap _ hn
    push_cast at hh
    dsimp [Y]
    linarith
  have hh := two_sided_at (n := n) ha.shift hb.shift (f.nonneg X hx) (f.one X hx)
    (g.nonneg Y hy) (g.one Y hy) ha.nn hb.nn ha.interval hb.interval ha.cap hb.cap
  have hstep : Step (s+t) (f.value X) (Patterns.Conv.convolve a b) n
      (reserve (g.value Y) (M+N) n) := by
    apply hh
    intro i j he hi hj
    have hij : (i:ℝ)+j=n := by exact_mod_cast he
    have hi' := Nat.cast_nonneg (α := ℝ) i
    have hj' := Nat.cast_nonneg (α := ℝ) j
    exact ⟨weaken_row ha i hi (by dsimp [X]; linarith [hb.shift])
        (by dsimp [Y]; linarith [hb.cap j hj]),
      weaken_row hb j hj (by dsimp [X]; linarith [ha.shift])
        (by dsimp [Y]; linarith [ha.cap i hi])⟩
  rw [Step.ratio_iff (add_nonneg ha.shift hb.shift) (f.one X hx),reserve,
      max_eq_left (show 0 ≤ M+N-(n:ℝ) from le_trans zero_le_one hy)] at hstep
  exact hstep

end Patterns.Conv
