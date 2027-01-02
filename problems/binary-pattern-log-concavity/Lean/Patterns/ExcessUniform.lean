import Patterns.ExcessSubsequence

/-!
# A uniform upper bound and the only way to approach it

No restriction remains on the relative growth of the score
and activity. Here the excess is fixed. The sharp limit, if
approached, forces the scaling parameter to tend to zero.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {m : ℕ} {e : Bool} {b : ℝ}

abbrev rates (e : Bool) (m : ℕ) (k r s : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  rate e (r i) (s i) m (k i:ℝ)⁻¹ (x i)

theorem upper (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hp : ∀ i, 0 < x i) (hm : 3 ≤ m) (hb : HermiteRate.peak e < b) :
    ∀ᶠ i in atTop, rates e m k r s x i < b := by
  apply by_scale hp
  intro u hu hh
  have hl := hk.comp hu.tendsto_atTop
  rcases hh with hx|⟨a,ha,hx⟩
  · exact (high_negative hl (hr.comp u) (hs.comp u) hx e hm).mono fun _ hi =>
      hi.trans ((HermiteRate.peak_pos e).trans hb)
  rcases ha.eq_or_lt with rfl|ha
  · obtain ⟨y,hy,_,ht⟩ := zero_limit hl (hr.comp u) (hs.comp u) hx (fun i => hp (u i)) e hm
    exact ht.eventually_lt_const (hy.trans_lt hb)
  exact (positive_bound hl (hr.comp u) (hs.comp u) hx ha hm e).mono fun _ hi => hi.trans hb

theorem detects (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hp : ∀ i, 0 < x i) (hm : 3 ≤ m)
    (hl : Tendsto (rates e m k r s x) atTop (𝓝 (HermiteRate.peak e)))
    (hh : Tendsto x atTop atTop ∨ ∃ a : ℝ, 0 ≤ a ∧ Tendsto x atTop (𝓝 a)) :
    HermiteRate.special e m ∧ Tendsto x atTop (𝓝 0) := by
  rcases hh with hx|⟨a,ha,hx⟩
  · obtain ⟨_,h₁,h₂⟩ := ((high_negative hk hr hs hx e hm).and
      (hl.eventually_const_lt (HermiteRate.peak_pos e))).exists
    exact (h₁.asymm h₂).elim
  rcases ha.eq_or_lt with rfl|ha
  · obtain ⟨y,_,he,ht⟩ := zero_limit hk hr hs hx hp e hm
    exact ⟨he.mp (tendsto_nhds_unique ht hl),hx⟩
  have ht := regular hk hr hs hx (value_pos ha e m).ne'
  exact ((HermiteRate.strict e hm ha).ne (tendsto_nhds_unique ht hl)).elim

theorem optimal_iff (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hp : ∀ i, 0 < x i) (hm : 3 ≤ m) :
    Tendsto (rates e m k r s x) atTop (𝓝 (HermiteRate.peak e)) ↔
      HermiteRate.special e m ∧ Tendsto x atTop (𝓝 0) := by
  constructor
  · intro hl
    have ht : ∀ b : ℝ, 0 < b → ∀ᶠ i in atTop, HermiteRate.special e m ∧ x i < b := by
      intro b hb
      apply by_scale hp
      intro u hu hh
      have hv := hu.tendsto_atTop
      obtain ⟨he,hx⟩ := detects (e:=e) (hk.comp hv) (hr.comp u) (hs.comp u)
        (x:=x ∘ u) (fun i => hp (u i)) hm (hl.comp hv) hh
      exact (hx.eventually_lt_const hb).mono fun _ h => ⟨he,h⟩
    obtain ⟨_,he,_⟩ := (ht 1 one_pos).exists
    exact ⟨he,tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun i => hb.trans (hp i),
      fun b hb => (ht b hb).mono fun _ h => h.2⟩⟩
  rintro ⟨he,hx⟩
  obtain ⟨_,_,hw,ht⟩ := zero_limit hk hr hs hx hp e hm
  rwa [hw.mpr he] at ht

end Patterns.Weighted.Excess
