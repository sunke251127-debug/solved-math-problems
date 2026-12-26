import Patterns.LocalTransfer

/-!
# What an undetected return would require

Every actual return has failing words throughout an open left
neighborhood. If a single fixed word cannot witness this, *all*
failing words escape every finite box of columns there. This
includes simultaneous divergence of the shortest failing length.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def UnboundedSide (P K : ℕ) (t : ℝ) :=
  ∀ B : ℕ, ∀ᶠ z in 𝓝[<] t, (∃ c, fails P K c z) ∧
    ∀ c, fails P K c z → (B < c.p ∨ B < c.k) ∧ B < c.n

variable {P K : ℕ} {t : ℝ} {S : Set ℝ}

theorem above_one (hp : 1 ≤ P) (hk : 1 ≤ K) (h : t ∈ returns (valid P K)) : 1 < t := by
  obtain ⟨_,a,ha,hl,hg⟩ := h
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  exact lt_of_not_ge fun he => hg ⟨hx,hx'⟩
    (unit_valid hp hk ⟨ha.trans hx.le,hx'.le.trans he⟩)

theorem outside_box (hs : ¬Recurs P K .left t) (B : ℕ) :
    ∀ᶠ z in 𝓝[<] t, z ∈ cap P K → ∀ c, fails P K c z → B < c.p ∨ B < c.k := by
  have h : ¬∃ᶠ z in 𝓝[<] t, z ∈ cap P K ∧
      ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z := fun hf => hs ⟨B,hf⟩
  filter_upwards [not_frequently.mp h] with z hz hm c hc
  exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge fun h'' =>
    hz ⟨hm,c,le_of_not_gt h',h'',hc⟩

theorem unbounded_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ returns (valid P K)) :
    UnboundedSide P K t ↔ t ∉ visibleReturns P K := by
  constructor
  · rintro hu ⟨_,c,_,hf⟩
    have hf' : ∀ᶠ z in 𝓝[<] t, fails P K c z := hf
    obtain ⟨_,hg,_,hh⟩ := (hf'.and (hu c.n)).exists
    exact lt_irrefl _ (hh _ hg).2
  intro hx B
  have hr : ¬Recurs P K .left t := fun h => hx ((visible_iff hp hk).mpr ⟨ht.1,h⟩)
  obtain ⟨hv,a,ha,hl,hg⟩ := ht
  filter_upwards [outside_box hr (2*B),left_cap hp hk (ha.trans_lt hl) hv,
    Ioo_mem_nhdsLT hl] with z he hz hh
  refine ⟨(failure_iff hp hk hz.1).mp (hg hh),fun c hc => ?_⟩
  have hm := he hz c hc
  have hs := score_le c hc.2.1
  have hn := visible c hp hk hc.1 hc.2.1 hc.2.2.le
  omega

theorem new_return (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : valid P K ⊆ S)
    (hl : LeftPass P K S) (ht : t ∈ returns (valid P K)) (hx : t ∉ returns S) :
    UnboundedSide P K t := by
  apply (unbounded_iff hp hk ht).mpr
  rintro ⟨_,c,hc,hf⟩
  apply hx
  apply to_return (zero_lt_one.trans (above_one hp hk ht)) (hs ht.1)
  have he : ∀ᶠ z in 𝓝[<] t, fails P K c z := hf
  filter_upwards [he,hl t ht.1 c hc] with z hz hh
  exact fun h => hh h hz

end Patterns.Weighted.LocalAxis
