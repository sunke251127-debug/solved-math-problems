import Patterns.LocalTwo
import Patterns.LocalTrace

/-!
# Necessary high-score obstruction to a third interval

If the long subfamily has the asserted shape and each fixed short
contact passes on its left, any extra return would have an open
left interval of failures. On this interval every failure has a
short pattern, whereas both score and word length tend uniformly
to infinity. One fixed short p recurs arbitrarily close to the return.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def Obstruction (P K : ℕ) (t : ℝ) (p : ℕ) :=
  t ∈ returns (valid P K) ∧ t ∉ returns (baseSet P K) ∧ p ∈ Ico P 55 ∧
    (∀ B : ℕ, ∀ᶠ z in 𝓝[<] t, z ∈ baseSet P K ∧ (∃ c, fails P K c z) ∧
      ∀ c, fails P K c z → c.p < 55 ∧ B < c.k ∧ B < c.n) ∧
    ∃ᶠ z in 𝓝[<] t, ∃ c : Center, c.p = p ∧ fails P K c z

variable {P K : ℕ} {t : ℝ}

theorem base_left (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K) (hl : LongAlternative P K)
    (ht : t ∈ returns (valid P K)) (hx : t ∉ returns (baseSet P K)) :
    ∀ᶠ z in 𝓝[<] t, z ∈ baseSet P K := by
  have hc := left_cap hp hk (zero_lt_one.trans (above_one hp hk ht)) ht.1
  have hs := subset_base hp hk hu ht.1
  rcases hl with h|⟨u,v,ha,hb,h⟩
  · exact hc.mono fun _ hz => ⟨hz,h hz⟩
  rcases (h t hs.1).mp hs.2 with he|he
  · filter_upwards [hc,self_mem_nhdsWithin] with z hz hz'
    exact ⟨hz,(h z hz).mpr (.inl ((show z < t from hz').le.trans he))⟩
  rcases he.eq_or_lt with rfl|hv
  · refine (hx ⟨hs,u,ha.le,hb,?_⟩).elim
    intro z hz hh
    exact ((h z hh.1).mp hh.2).elim hz.1.not_ge hz.2.not_ge
  filter_upwards [hc,Ioo_mem_nhdsLT hv] with z hz he'
  exact ⟨hz,(h z hz).mpr (.inr he'.1.le)⟩

theorem obstruction (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K) (hl : LongAlternative P K)
    (hs : ShortPass P K) (ht : t ∈ returns (valid P K)) (hx : t ∉ returns (baseSet P K)) :
    ∃ p, Obstruction P K t p := by
  have hb := base_left hp hu hk hl ht hx
  have he := new_return hp hk (subset_base hp hk hu) (left_pass hs) ht hx
  have hf : ∃ᶠ z in 𝓝[<] t, ∃ p ∈ Ico P 55, ∃ c : Center, c.p = p ∧ fails P K c z := by
    apply Eventually.frequently
    filter_upwards [hb,he 0] with z hz hh
    obtain ⟨c,hc⟩ := hh.1
    exact short_failure hp hk hz (invalid hp hk hc)
  obtain ⟨p,hp',h⟩ := (frequently_exists_finite (finite_Ico P 55)).mp hf
  refine ⟨p,ht,hx,hp',fun B => ?_,h⟩
  filter_upwards [hb,he (B+55)] with z hz hh
  refine ⟨hz,hh.1,fun c hc => ?_⟩
  have hm : c.p < 55 := lt_of_not_ge fun h' =>
    hc.2.2.not_ge (hz.2.2 c ⟨h',hc.1.2⟩ hc.2.1)
  have hn := hh.2 c hc
  omega

theorem counterexample (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K) (hl : LongAlternative P K)
    (hs : ShortPass P K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ t p, Obstruction P K t p := by
  by_contra h
  apply hn
  apply (returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr
  have hi : returns (valid P K) ⊆ returns (baseSet P K) := by
    intro t ht
    by_contra hx
    exact h ⟨t,obstruction hp hu hk hl hs ht hx⟩
  exact fun _ ha _ hb => base_subsingleton hp hk hl (hi ha) (hi hb)

end Patterns.Weighted.LocalAxis
