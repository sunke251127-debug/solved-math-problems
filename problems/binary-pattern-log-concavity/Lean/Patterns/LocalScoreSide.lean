import Patterns.LocalScore

/-!
# High-score safety only at valid weights

This route does not use the large-pattern tail. It needs the
score estimate solely to the left, with upper bound t, and only
when t itself is valid. The pointwise separation then suffices.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

variable {P K : ℕ} {t U : ℝ}

theorem margin_at (hp : 1 ≤ P) (ht : 0 < t) (h : reference P K t < bulk P t) :
    ∃ m, ∀ᶠ z in 𝓝 t, reference P K z < (1 - room m) * bulk P z := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (bulk P t - reference P K t))
  have h' := (div_lt_iff₀ (sub_pos.mpr h)).mp
    (show 1 / (bulk P t - reference P K t) < (m:ℝ) + 2 by linarith)
  have hl : room m < bulk P t - reference P K t := by
    rw [room,div_lt_iff₀ (by positivity)]
    linarith only [h']
  have hh : reference P K t < (1 - room m) * bulk P t := by
    linarith only [hl,mul_le_of_le_one_right (room_pos m).le (bulk_le_one hp ht)]
  exact ⟨m,(reference_continuousAt P K ht.le).eventually_lt
    ((continuousAt_const (y:=1 - room m)).mul (bulk_continuous hp ht)) hh⟩

theorem ScoreTail.exclude (hs : ScoreTail P K U) (hp : 1 ≤ P) (ht : 0 < t)
    (hv : t ∈ valid P K) (he : Separated P K t) :
    ∃ J, ∀ᶠ z in 𝓝 t, z ∈ Icc 1 U → ∀ c : Center, J < c.k → ¬fails P K c z := by
  obtain ⟨m,hm⟩ := margin_at hp ht (he.strict hv)
  obtain ⟨J,hJ⟩ := hs m
  refine ⟨J,?_⟩
  filter_upwards [hm] with z hz hu c hk hc
  exact hc.2.2.not_ge (hz.le.trans (hJ z hu c hc.1 hk hc.2.1))

theorem ScoreTail.left (hs : ScoreTail P K t) (hp : 1 ≤ P) (ht : 1 < t)
    (hv : t ∈ valid P K) (he : Separated P K t) :
    ∃ J, ∀ᶠ z in 𝓝[<] t, ∀ c : Center, J < c.k → ¬fails P K c z := by
  obtain ⟨J,hJ⟩ := hs.exclude hp (zero_lt_one.trans ht) hv he
  refine ⟨J,?_⟩
  filter_upwards [hJ.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT ht] with z hz hh
  exact hz ⟨hh.1.le,hh.2.le⟩

theorem high_safe (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : ∀ t ∈ valid P K, 1 < t → ScoreTail P K t)
    (hi : ∀ t ∈ valid P K, 1 < t → Improvement P K t) : HighSafe P K := by
  intro t hv _ _
  rcases lt_or_ge 1 t with ht|ht
  · have he := (separated_iff hp (zero_lt_one.trans ht)).mpr (hi t hv ht)
    obtain ⟨J,hJ⟩ := (hs t hv ht).left hp ht hv he
    exact ⟨J+1,hJ.mono fun _ hz _ c _ hh => hz c hh⟩
  refine ⟨0,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz hb _ _ _ hc
  exact invalid hp hk hc (unit_valid hp hk ⟨hb.1.1,(show z < t from hz).le.trans ht⟩)

theorem two_of_estimates (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : LongAlternative P K) (hc : ShortPass P K)
    (hs : ∀ t ∈ valid P K, 1 < t → ScoreTail P K t)
    (hi : ∀ t ∈ valid P K, 1 < t → Improvement P K t) :
    AtMostTwo (valid P K) :=
  two_intervals hp hu hk hl hc (high_safe hp hk hs hi)

end Patterns.Weighted.LocalAxis
