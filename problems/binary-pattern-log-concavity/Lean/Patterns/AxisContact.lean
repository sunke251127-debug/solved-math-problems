import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone

/-!
# Left derivatives exclude recovery for a single relaxed test

At the tilt boundary the true comparison is strict. Below the boundary a
zero has negative left derivative, which allows a corner in the reference.
The proof takes the first possible recovery, with no bound on the number
of zeros or regularity requirement away from the comparison interval.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Filter Set Topology

def Drops (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivWithinAt f d (Iio x) x ∧ d < 0

/-- The disjunction used in the local comparison, with threshold six. -/
def relaxed (t f : ℝ → ℝ) : Set ℝ := {x | 6 ≤ t x ∨ 0 ≤ f x}

variable {a b x : ℝ} {f t : ℝ → ℝ}

theorem Drops.left_pos (hd : Drops f x) (he : f x = 0) :
    ∀ᶠ y in 𝓝[<] x, 0 < f y := by
  obtain ⟨d,h,hneg⟩ := hd
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Iio x \ {x} = Iio x by
      ext y
      simp only [mem_Iio]
      exact and_iff_left_of_imp fun hy => hy.ne] at h
  filter_upwards [h.eventually_lt_const hneg, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field, he, sub_zero] at hy
  exact lt_of_not_ge fun hf =>
    hy.not_ge (div_nonneg_of_nonpos hf (sub_nonpos.mpr (show y < x from hyx).le))

private theorem left_open (hc : ContinuousAt f x) (ht : ContinuousAt t x)
    (hs : t x = 6 → 0 < f x) (hd : t x < 6 → f x = 0 → Drops f x)
    (hx : x ∈ relaxed t f) : ∀ᶠ y in 𝓝[<] x, y ∈ relaxed t f := by
  rcases lt_trichotomy (t x) 6 with h|h|h
  · rcases (hx.resolve_left h.not_ge).eq_or_lt with e|e
    · exact ((hd h e.symm).left_pos e.symm).mono fun _ hi => .inr hi.le
    · exact ((hc.eventually (lt_mem_nhds e)).filter_mono nhdsWithin_le_nhds).mono
        fun _ hi => .inr (le_of_lt hi)
  · exact ((hc.eventually (lt_mem_nhds (hs h))).filter_mono nhdsWithin_le_nhds).mono
      fun _ hi => .inr (le_of_lt hi)
  · exact ((ht.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
      fun _ hi => .inl (le_of_lt hi)

theorem relaxed_closed (s : Set ℝ) (hs : IsClosed s)
    (hc : ContinuousOn f s) (ht : ContinuousOn t s) :
    IsClosed (s ∩ relaxed t f) := by
  rw [show s ∩ relaxed t f = {x | x ∈ s ∧ 6 ≤ t x} ∪ {x | x ∈ s ∧ 0 ≤ f x} by
        ext x; exact and_or_left]
  exact (hs.isClosed_le continuousOn_const ht).union (hs.isClosed_le continuousOn_const hc)

/-- If the relaxed comparison passes on the right it passes on the left.
Only a one-sided derivative at contacts is used. -/
theorem relaxed_down (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, ContinuousAt f x)
    (ht : ∀ x ∈ Icc a b, ContinuousAt t x)
    (hs : ∀ x ∈ Ioc a b, t x = 6 → 0 < f x)
    (hd : ∀ x ∈ Ioc a b, t x < 6 → f x = 0 → Drops f x)
    (hb : b ∈ relaxed t f) : a ∈ relaxed t f := by
  let s := Icc a b ∩ relaxed t f
  have hclosed : IsClosed s :=
    relaxed_closed _ isClosed_Icc (fun x hx => (hc x hx).continuousWithinAt)
      (fun x hx => (ht x hx).continuousWithinAt)
  have hmin : IsLeast s (sInf s) :=
    hclosed.isLeast_csInf ⟨b,⟨hab,le_rfl⟩,hb⟩ ⟨a,fun _ hx => hx.1.1⟩
  rcases hmin.1.1.1.eq_or_lt with he|ha
  · exact he.symm ▸ hmin.1.2
  have hi : sInf s ∈ Ioc a b := ⟨ha,hmin.1.1.2⟩
  have h := left_open (hc _ hmin.1.1) (ht _ hmin.1.1) (hs _ hi) (hd _ hi) hmin.1.2
  have hx : ∀ᶠ y in 𝓝[<] (sInf s), a < y := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,hay,hyx⟩ := (h.and (hx.and self_mem_nhdsWithin)).exists
  have hlt : y < sInf s := hyx
  exact (hlt.not_ge (hmin.2 ⟨⟨hay.le,hlt.le.trans hi.2⟩,hy⟩)).elim

end Patterns.Weighted.Axis
