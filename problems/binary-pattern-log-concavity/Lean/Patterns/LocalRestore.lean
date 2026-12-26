import Patterns.LocalTransfer
import Patterns.ContactLocation

/-!
# A return test for the original long-pattern subfamily

The new input on the high scores is local, only for a fixed p < 55
at a valid weight. No restrictions are imposed where the long family
already fails. All individual contact signs are also tested only at
weights valid for the entire family.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def baseSet (P K : ℕ) := cap P K ∩ longer P K

def ShortPass (P K : ℕ) :=
  ∀ t ∈ valid P K, ∀ c : Center, c.p < 55 → contact P K c t →
    ∀ᶠ z in 𝓝[<] t, ¬fails P K c z

def HighSafe (P K : ℕ) :=
  ∀ t ∈ valid P K, ∀ p ∈ Ico P 55, ∃ J : ℕ, ∀ᶠ z in 𝓝[<] t,
    z ∈ baseSet P K → ∀ c : Center, c.p = p → J ≤ c.k → ¬fails P K c z

variable {P K : ℕ} {z t : ℝ} {c : Center}

theorem subset_base (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : P ≤ 55) :
    valid P K ⊆ baseSet P K :=
  fun _ hv => ⟨valid_subset_cap hp hk hv, valid_subset_longer hp hk hu hv⟩

theorem left_pass (h : ShortPass P K) : LeftPass P K (baseSet P K) := by
  intro t ht c hc
  rcases lt_or_ge c.p 55 with h'|h'
  · exact (h t ht c h' hc).mono fun _ hz _ => hz
  exact Eventually.of_forall fun _ hz hf =>
    hf.2.2.not_ge (hz.2.2 c ⟨h',hc.1.2⟩ hf.2.1)

theorem short_of_drops (h : ∀ t ∈ valid P K, ∀ c : Center, c.p < 55 →
    contact P K c t → Drops (c.diff P K) t) : ShortPass P K :=
  fun t ht c hs hc => pass_of_drops hc (h t ht c hs hc)

theorem short_of_restoration (hp : 2 ≤ P) (hu : P ≤ 24) (hk : 1 ≤ K)
    {d : Contacts P K} (h : Restoration d) : ShortPass P K :=
  short_of_drops fun _ ht _ hs hc => (hc.short hp hu hk h ht hs).2.2

theorem short_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ baseSet P K)
    (hx : z ∉ valid P K) :
    ∃ p ∈ Ico P 55, ∃ c : Center, c.p = p ∧ fails P K c z := by
  obtain ⟨c,hc⟩ := (failure_iff hp hk hz.1.1).mp hx
  have hl : c.p < 55 := lt_of_not_ge fun h =>
    hc.2.2.not_ge (hz.2.2 c ⟨h,hc.1.2⟩ hc.2.1)
  exact ⟨c.p,⟨hc.1.1,hl⟩,c,rfl,hc⟩

theorem HighSafe.detection (h : HighSafe P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hu : P ≤ 55) : ExtraDetection P K (baseSet P K) := by
  rintro t ⟨ht,a,ha,hl,hg⟩ hx
  have hf : ∃ᶠ z in 𝓝[<] t, z ∈ baseSet P K :=
    fun he => hx (to_return (ha.trans_lt hl) (subset_base hp hk hu ht) he)
  have hh : ∃ᶠ z in 𝓝[<] t, ∃ p ∈ Ico P 55, z ∈ baseSet P K ∧
      ∃ c : Center, c.p = p ∧ fails P K c z := by
    apply (hf.and_eventually (Ioo_mem_nhdsLT hl)).mono
    rintro z ⟨hz,hz'⟩
    obtain ⟨p,hp',hc⟩ := short_failure hp hk hz (hg hz')
    exact ⟨p,hp',hz,hc⟩
  obtain ⟨p,hp',hf'⟩ := (frequently_exists_finite (finite_Ico P 55)).mp hh
  obtain ⟨J,hJ⟩ := h t ht p hp'
  refine ⟨max p J,?_⟩
  apply (hf'.and_eventually hJ).mono
  rintro z ⟨⟨hz,c,hc,he⟩,h'⟩
  have hk' : c.k < J := lt_of_not_ge fun h => h' hz c hc h he
  exact ⟨hz.1,c,hc.trans_le (le_max_left _ _),hk'.le.trans (le_max_right _ _),he⟩

theorem no_new_return (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : P ≤ 55)
    (hs : ShortPass P K) (hh : HighSafe P K) :
    returns (valid P K) ⊆ returns (baseSet P K) :=
  inherited hp hk (subset_base hp hk hu) (left_pass hs) (hh.detection hp hk hu)

end Patterns.Weighted.LocalAxis
