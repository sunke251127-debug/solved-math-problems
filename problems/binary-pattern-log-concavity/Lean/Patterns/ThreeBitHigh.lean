import Patterns.RecoveryTransfer

/-!
# A sufficient hypothesis for comparison with one fixed formula

The analytic input concerns sequences with both weight and score
tending to infinity. It is enough to bound their rates by anything
strictly smaller than the rate of the proposed formula. In
particular the formula does not have to be the reference.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Recovery Filter Topology

variable {P K : ℕ} {a : ℝ} {f : ℝ → ℝ}

def Above (P K : ℕ) (f : ℝ → ℝ) :=
  ∃ J : ℕ, ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → J < c.k →
    0 < c.row z c.k → f z < c.gap z

def EscapesBelow (P K : ℕ) (f : ℝ → ℝ) :=
  ∃ (z : ℕ → ℝ) (c : ℕ → Center), Tendsto z atTop atTop ∧
    Tendsto (fun i => (c i).k) atTop atTop ∧
    ∀ i, (c i).fits P K ∧ 0 < (c i).row (z i) (c i).k ∧ (c i).gap (z i) ≤ f (z i)

theorem above_iff : Above P K f ↔ ¬EscapesBelow P K f := by
  constructor
  · rintro ⟨J,h⟩ ⟨z,c,hz,hk,he⟩
    obtain ⟨i,h₁,h₂⟩ := ((hz.eventually h).and (hk.eventually (eventually_gt_atTop J))).exists
    exact (he i).2.2.not_gt (h₁ _ (he i).1 h₂ (he i).2.1)
  intro h
  by_contra hn
  have he (i : ℕ) : ∃ (z : ℝ) (c : Center), (i:ℝ) ≤ z ∧ i < c.k ∧
      c.fits P K ∧ 0 < c.row z c.k ∧ c.gap z ≤ f z := by
    by_contra hh
    apply hn
    refine ⟨i,?_⟩
    filter_upwards [eventually_ge_atTop (i:ℝ)] with z hz c hc hi hb
    exact lt_of_not_ge fun hl => hh ⟨z,c,hz,hi,hc,hb,hl⟩
  choose z c hc using he
  have hz : Tendsto z atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun i => (hc i).1) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun i => (c i).k) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun i => (hc i).2.1.le) tendsto_id
  exact h ⟨z,c,hz,hi,fun i => (hc i).2.2⟩

theorem above_of_estimate (h : Estimate P K)
    (hf : Tendsto (fun z : ℝ => -f z / z) atTop (𝓝 a)) (ha : edge P < a) :
    Above P K f := by
  rw [above_iff]
  rintro ⟨z,c,hz,hi,he⟩
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hs := h z c hz hi (fun i => ⟨(he i).1,(he i).2.1⟩) b hb
  obtain ⟨i,h₁,h₂,h₃⟩ := (hs.and ((hz.eventually (hf.eventually_const_lt hb')).and
    (hz.eventually (eventually_gt_atTop (0:ℝ))))).exists
  have hh := lt_trans h₁ h₂
  exact (he i).2.2.not_gt (neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right h₃).mp hh))

end Patterns.Weighted.ThreeBit
