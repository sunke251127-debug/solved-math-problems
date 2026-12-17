import Patterns.EventualIsolation

/-! A decision at every cutoff from a single odd column. The column-wise result
allows the starting length to depend on the family and score. Failure already
occurs on a single family at *every* sufficiently large length. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Eventual
open Switch Low Family

/-- Test the limiting gap, breaking a zero by its first-order term. -/
def passes (P j : ℕ) (Z : ℝ) : Prop :=
  let t := Z/(P:ℝ)^2
  0 < oddGap j t ∨ (oddGap j t = 0 ∧ 0 < criterion P j t)

variable {Z : ℝ} {P K j k : ℕ}

theorem all_columns (hp : 1 ≤ P) (hu : 0 ≤ Z)
    (hk : 1 ≤ K) (hj : K ≤ j) (hu' : j ≤ K+1) (ho : j%2=1)
    (h : passes P j Z) (w : Family Z) (hl : P ≤ w.a+w.b) (hi : K ≤ k) :
    ∀ᶠ n : ℕ in atTop, 0 < w.words n k ∧ 0 < w.gap false n k := by
  have pos (hc : 0 < column w.model (w.correction false) k) :
      ∀ᶠ n : ℕ in atTop, 0 < w.words n k ∧ 0 < w.gap false n k :=
    (w.supported_eventually k).and
      ((w.gap_tendsto false k (hk.trans hi)).eventually_const_lt hc)
  have hb := w.envelope_le_column P hp Z hu hl w.hz' K k hk hi
  rw [envelope_normalized P hp Z hu K j hk hj hu' ho] at hb
  have hs : 0 < scale 1 K := by unfold scale; positivity
  rcases h with h|⟨he,hc⟩
  · exact pos (lt_of_lt_of_le (lt_min hs h) hb)
  rw [he,min_eq_right hs.le] at hb
  rcases hb.eq_or_lt with h|h
  · obtain ⟨a,b,rfl,e,f⟩ := only_zero w hp hu hl hk hi hj hu' ho he h.symm
    rw [← f] at he hc
    filter_upwards [critical_words w a b e ho he] with n hn
    exact ⟨hn.1,hn.2.1.mpr hc⟩
  · exact pos h

/-- For a rejected weight, all shortest descending splits fail, at each
sufficiently large length, at the very first permitted odd score. -/
theorem rejected_words (hp : 1 ≤ P) (ho : j%2=1)
    (h : ¬ passes P j Z) (w : Family Z) (hb : w.base = true)
    (hs : w.start = true) (he : w.a+w.b=P) (hz : w.z=Z) :
    ∀ᶠ n : ℕ in atTop, 0 < w.words n j ∧ w.gap false n j < 0 := by
  unfold passes at h
  dsimp only at h
  have hc : oddGap j (Z/(P:ℝ)^2) ≤ 0 := le_of_not_gt (fun a => h (Or.inl a))
  rcases hc.eq_or_lt with hc|hc
  · have ht : 0 < Z/(P:ℝ)^2 := by
      have hu := hz ▸ w.hz
      apply lt_of_le_of_ne (by positivity)
      intro e
      rw [← e,oddGap,loss,zero_pow (by omega : j≠0),zero_div,mul_zero,sub_zero,mul_one] at hc
      exact (by unfold scale; positivity : 0 < scale 1 j).ne' hc
    have hc' := (lt_or_gt_of_ne (criterion_ne hp ho ht hc)).resolve_right
      (fun a => h (Or.inr ⟨hc,a⟩))
    rw [← hz] at hc hc'
    filter_upwards [critical_words w hb hs he ho hc] with n hn
    exact ⟨hn.1,hn.2.2.mpr hc'⟩
  · rw [← hz,← down_limit w hb hs he ho] at hc
    exact (w.supported_eventually j).and
      ((w.gap_tendsto false j (by omega)).eventually_lt_const hc)

/-- The upper weight is the sole test for any nonempty closed interval.
The quantifier over lengths is inside the ones over families and scores. -/
theorem columns_iff (hp : 1 ≤ P) (hu : 0 ≤ Z)
    (hk : 1 ≤ K) (hj : K ≤ j) (hu' : j ≤ K+1) (ho : j%2=1)
    {l : ℝ} (hl : l ≤ Z) :
    (∀ (w : Family Z) (k : ℕ), P ≤ w.a+w.b → l ≤ w.z → K ≤ k →
      ∀ᶠ n : ℕ in atTop, 0 < w.words n k ∧ 0 < w.gap false n k) ↔ passes P j Z := by
  refine ⟨fun h => ?_,fun h w _ h₁ _ h₂ => all_columns hp hu hk hj hu' ho h w h₁ h₂⟩
  by_contra hn
  let v := shortest P hp Z hu
  obtain ⟨_,⟨_,a⟩,_,b⟩ :=
    ((h v j le_rfl hl hj).and (rejected_words hp ho hn v rfl rfl rfl rfl)).exists
  exact a.not_ge b.le

/-- Necessity even if the strict inequality is weakened to a non-strict
one and only an arbitrary unbounded subsequence of lengths is inspected. -/
theorem necessary (hp : 1 ≤ P) (hu : 0 ≤ Z) (hj : K ≤ j) (ho : j%2=1)
    {l : ℝ} (hl : l ≤ Z) (h : ∃ᶠ n : ℕ in atTop, ∀ (w : Family Z) (k : ℕ),
      P ≤ w.a+w.b → l ≤ w.z → K ≤ k → 0 < w.words n k → 0 ≤ w.gap false n k) :
    passes P j Z := by
  by_contra hn
  let v := shortest P hp Z hu
  obtain ⟨n,h₁,h₂,h₃⟩ :=
    (h.and_eventually (rejected_words hp ho hn v rfl rfl rfl rfl)).exists
  exact h₃.not_ge (h₁ v j le_rfl hl hj h₂)

end Patterns.Weighted.Eventual
