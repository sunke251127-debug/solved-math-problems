import Patterns.LocalReturns
import Patterns.AxisContact

/-!
# Restoring a family of finite tests without adding a return

A test only needs a one-sided sign at a valid contact. The detection
hypothesis is used exclusively at a return that would be new. No
hypothesis is made about the direction of crossings at invalid weights.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

/-- Near an actual return not inherited from S, some bounded columns
would detect failures arbitrarily close by. -/
def ExtraDetection (P K : ℕ) (S : Set ℝ) :=
  ∀ t ∈ returns (valid P K), t ∉ returns S → Recurs P K .left t

/-- Each individual active test passes on S immediately to the left.
The neighborhood can depend on the test. -/
def LeftPass (P K : ℕ) (S : Set ℝ) :=
  ∀ t ∈ valid P K, ∀ c, contact P K c t →
    ∀ᶠ z in 𝓝[<] t, z ∈ S → ¬fails P K c z

variable {P K : ℕ} {t : ℝ} {c : Center} {S : Set ℝ}

theorem Crossing.not_drops (h : Crossing P K .left t c) : ¬Drops (c.diff P K) t := by
  intro hd
  have hf : ∀ᶠ z in 𝓝[<] t, fails P K c z := h.2
  obtain ⟨z,hz,hg⟩ := (hf.and (hd.left_pos (sub_eq_zero.mpr h.1.2.2))).exists
  exact (sub_neg.mpr hz.2.2).not_ge hg.le

theorem pass_of_drops (h : contact P K c t) (hd : Drops (c.diff P K) t) :
    ∀ᶠ z in 𝓝[<] t, ¬fails P K c z := by
  filter_upwards [hd.left_pos (sub_eq_zero.mpr h.2.2)] with z hz hf
  exact (sub_neg.mpr hf.2.2).not_ge hz.le

theorem to_return (ht : 0 < t) (hs : t ∈ S) (hh : ∀ᶠ z in 𝓝[<] t, z ∉ S) :
    t ∈ returns S := by
  obtain ⟨u,hu,hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  exact ⟨hs,max 0 u,le_max_left _ _,max_lt ht hu,
    fun _ hz => hg ⟨(max_lt_iff.mp hz.1).2,hz.2⟩⟩

theorem inherited (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : valid P K ⊆ S)
    (hl : LeftPass P K S) (hd : ExtraDetection P K S) :
    returns (valid P K) ⊆ returns S := by
  intro t ht
  by_contra hx
  obtain ⟨c,hc,hf⟩ := (hd t ht hx).crossing hp hk ht.1
  have ht' := zero_lt_one.trans (hc.above_one hp hk ht.1.1)
  apply hx
  apply to_return ht' (hs ht.1)
  have he : ∀ᶠ z in 𝓝[<] t, fails P K c z := hf
  filter_upwards [he,hl t ht.1 c hc] with z hz hu
  exact fun h => hu h hz

theorem transfer (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : valid P K ⊆ S)
    (hl : LeftPass P K S) (hd : ExtraDetection P K S) (ht : (returns S).Subsingleton) :
    AtMostTwo (valid P K) := by
  have hi := inherited hp hk hs hl hd
  apply (returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr
  exact fun _ ha _ hb => ht (hi ha) (hi hb)

theorem single_of_drops (hp : 1 ≤ P) (hk : 1 ≤ K) (hd : LeftDetection P K)
    (h : ∀ t ∈ valid P K, ∀ c, contact P K c t → Drops (c.diff P K) t) :
    Initial (valid P K) := by
  apply (one_iff hp hk hd).mpr
  apply eq_empty_of_forall_notMem
  rintro t ⟨ht,c,hc⟩
  exact hc.not_drops (h t ht c hc.1)

end Patterns.Weighted.LocalAxis
