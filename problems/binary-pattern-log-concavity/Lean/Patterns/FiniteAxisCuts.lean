import Patterns.LocalCount

/-!
# Canonical samples for two different word-length bounds

A failing point followed by a passing point forces a contact.
Taking the last such contact samples success even at a singleton.
Taking a rational point to the left of the first contact samples
failure without jumping past a preceding success.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set

variable {P K M N : ℕ} {x y b : ℝ} {f : ℝ → ℚ}

theorem extend_failure (hl : M ≤ N) (h : boundedFailure P K M x) :
    boundedFailure P K N x := by
  obtain ⟨c,hn,hc⟩ := h
  exact ⟨c,hn.trans hl,hc⟩

theorem above_one (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x)
    (hf : boundedFailure P K M x) : 1 < x := by
  obtain ⟨c,_,hc⟩ := hf
  exact lt_of_not_ge fun he => invalid hp hk hc (unit_valid hp hk ⟨hx,he⟩)

theorem between (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hxy : x < y)
    (hf : boundedFailure P K M x) (hy : ¬boundedFailure P K M y) :
    ∃ t ∈ cuts P K M, x < t ∧ t ≤ y := by
  have hx' := zero_lt_one.trans (above_one hp hk hx hf)
  obtain ⟨c,hn,hc,hi,hg⟩ := hf
  have hs (t : ℝ) (ht : t ∈ Icc x y) : 0 < c.row t c.k :=
    (c.row_transfer c.k hx (hx'.trans_le ht.1)).2 hi
  have h₀ := left_mem_Icc.mpr hxy.le
  have h₁ := right_mem_Icc.mpr hxy.le
  have hd : reference P K y ≤ c.gap y :=
    le_of_not_gt fun he => hy ⟨c,hn,hc,hs _ h₁,he⟩
  obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value₂ h₀ h₁
    (f:=c.gap) (g:=reference P K)
    (fun z hz => (c.gap_continuousAt (hs z hz)).continuousWithinAt)
    (fun z hz => (reference_continuousAt P K (hx.trans hz.1)).continuousWithinAt)
    hg.le hd
  exact ⟨t,⟨hx.trans ht.1,c,hn,hc,hs t ht,he⟩,
    ht.1.lt_of_ne (by rintro rfl; exact hg.ne he),ht.2⟩

theorem last_success (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hxy : x < y)
    (hf : boundedFailure P K N x) (hy : ¬boundedFailure P K N y) :
    ∃ t ∈ cuts P K N, x < t ∧ t ≤ y ∧ ¬boundedFailure P K N t := by
  obtain ⟨w,hw,h₁,h₂⟩ := between hp hk hx hxy hf hy
  let S := cuts P K N ∩ Ioc x y
  have hs : S.Finite := (cuts_finite hp hk N).inter_of_left _
  obtain ⟨t,⟨ht,hl,hr⟩,hmax⟩ := Set.exists_max_image S id hs ⟨w,hw,h₁,h₂⟩
  refine ⟨t,ht,hl,hr,?_⟩
  intro he
  have hty := hr.lt_of_ne (by rintro rfl; exact hy he)
  obtain ⟨v,hv,htv,hvy⟩ := between hp hk (hx.trans hl.le) hty he hy
  exact htv.not_ge (hmax v ⟨hv,hl.trans htv,hvy⟩)

theorem first_failure (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t))
    (hx : 0 ≤ x) (hxy : x < y)
    (he : boundedFailure P K M x) (hy : ¬boundedFailure P K M y) :
    ∃ t ∈ cuts P K M, (f t:ℝ) < y ∧ boundedFailure P K M (f t) ∧
      ∀ b : ℝ, b ≤ x → ¬boundedFailure P K M b → b < f t := by
  obtain ⟨w,hw,h₁,h₂⟩ := between hp hk hx hxy he hy
  let S := cuts P K M ∩ Ioc x y
  have hs : S.Finite := (cuts_finite hp hk M).inter_of_left _
  obtain ⟨t,⟨ht,hl,hr⟩,hmin⟩ := Set.exists_min_image S id hs ⟨w,hw,h₁,h₂⟩
  have hq := hf t ht
  have hqy := hq.2.1.trans_le hr
  have hh : boundedFailure P K M (f t) := by
    rcases le_or_gt (f t:ℝ) x with h|h
    · exact (hq.failure ⟨h,hl⟩).mp he
    by_contra hn
    obtain ⟨v,hv,hxv,hvq⟩ := between hp hk hx h he hn
    exact (hvq.trans_lt hq.2.1).not_ge (hmin v ⟨hv,hxv,hvq.trans hqy.le⟩)
  refine ⟨t,ht,hqy,hh,?_⟩
  intro b hb hb'
  exact lt_of_not_ge fun h => hb' ((hq.failure ⟨h,hb.trans_lt hl⟩).mpr hh)

end Patterns.Weighted.FiniteAxis
