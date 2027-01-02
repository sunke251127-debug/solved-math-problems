import Patterns.LocalShape
import Patterns.LocalWitness

/-!
# Counting returns using only contacts at valid points

Only the left side of an actual return is used. No restriction on
the behavior of a gap strictly below the reference is imposed.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def visibleReturns (P K : ℕ) :=
  {t ∈ valid P K | ∃ c, Crossing P K .left t c}

def LeftDetection (P K : ℕ) :=
  ∀ t ∈ returns (valid P K), Recurs P K .left t

variable {P K : ℕ} {t : ℝ} {c : Center}

theorem left_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hv : t ∈ valid P K) :
    ∀ᶠ z in 𝓝[<] t, z ∈ cap P K := by
  filter_upwards [Ioo_mem_nhdsLT ht] with z hz
  exact ⟨hz.1.le,(valid_nonneg hp hk hv).trans
    (((coeff_strict hp (firstOddAtLeast_pos K hk)) hz.1.le ht.le hz.2).le)⟩

theorem return_bad (hp : 1 ≤ P) (hk : 1 ≤ K) (h : t ∈ returns (valid P K)) :
    Bad P K .left t := by
  obtain ⟨hv,a,ha,hl,hg⟩ := h
  have hh : ∀ᶠ z in 𝓝[<] t, z ∉ valid P K := eventually_of_mem
    (Ioo_mem_nhdsLT hl) (fun _ hz => hg hz)
  exact ((left_cap hp hk (ha.trans_lt hl) hv).and hh).frequently

theorem detected_returns (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : Detection P K .left) : LeftDetection P K :=
  fun t ht => h t ht.1 (return_bad hp hk ht)

theorem visible_subset (hp : 1 ≤ P) (hk : 1 ≤ K) :
    visibleReturns P K ⊆ returns (valid P K) := by
  rintro t ⟨hv,c,hc,hf⟩
  have ht := zero_lt_one.trans (hc.above_one hp hk hv.1)
  obtain ⟨a,ha,hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hf
  refine ⟨hv,max 0 a,le_max_left _ _,max_lt ht ha,?_⟩
  intro z hz
  exact invalid hp hk (hg ⟨(max_lt_iff.mp hz.1).2,hz.2⟩)

theorem visible_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    t ∈ visibleReturns P K ↔ t ∈ valid P K ∧ Recurs P K .left t := by
  constructor
  · rintro ⟨hv,c,hc,hf⟩
    have ht := zero_lt_one.trans (hc.above_one hp hk hv.1)
    have hh : ∀ᶠ z in 𝓝[<] t, fails P K c z := hf
    refine ⟨hv,max c.p c.k,?_⟩
    exact ((left_cap hp hk ht hv).and hh).frequently.mono fun _ hz =>
      ⟨hz.1,c,le_max_left _ _,le_max_right _ _,hz.2⟩
  rintro ⟨hv,hr⟩
  exact ⟨hv,hr.crossing hp hk hv⟩

theorem left_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    LeftDetection P K ↔ returns (valid P K) = visibleReturns P K := by
  refine ⟨fun h => Subset.antisymm ?_ (visible_subset hp hk),?_⟩
  · exact fun t ht => (visible_iff hp hk).mpr ⟨ht.1,h t ht⟩
  intro h t ht
  rw [h] at ht
  exact ((visible_iff hp hk).mp ht).2

theorem necessary (hp : 1 ≤ P) (hk : 1 ≤ K) (h : AtMostTwo (valid P K)) :
    (visibleReturns P K).Subsingleton :=
  fun _ hx _ hy => (returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mp h
    (visible_subset hp hk hx) (visible_subset hp hk hy)

theorem two_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (h : LeftDetection P K) :
    AtMostTwo (valid P K) ↔ (visibleReturns P K).Subsingleton := by
  rw [returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk),
    (left_iff hp hk).mp h]

theorem one_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (h : LeftDetection P K) :
    Initial (valid P K) ↔ visibleReturns P K = ∅ := by
  rw [initial_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk),
    (left_iff hp hk).mp h]

end Patterns.Weighted.LocalAxis
