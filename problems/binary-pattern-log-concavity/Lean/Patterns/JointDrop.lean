import Patterns.JointMixed
import Patterns.JointFailure
import Patterns.JointEscape
import Patterns.AxisFamilies
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A downward contact defeats long competitors

At any valid positive weight a finite contact with negative right
derivative gives a strict first-order improvement. All sufficiently
long competitors in a fixed finite list lose to that same center
throughout a right neighborhood. A corner in the reference is allowed.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Set

def downward (P K : ℕ) (c : Center) (t : ℝ) : Prop :=
  contact P K c t ∧ ∃ a : ℝ, HasDerivWithinAt (c.diff P K) a (Ioi t) t ∧ a < 0

variable {P K : ℕ} {t : ℝ} {d : Center} {s : Set Center}

theorem downward.slope (hd : downward P K d t) :
    ∃ b : ℝ, b < 0 ∧ ∀ᶠ z in 𝓝[>] t, d.gap z - reference P K z < b*(z-t) := by
  obtain ⟨⟨_,_,he⟩,a,ha,hn⟩ := hd
  obtain ⟨b,hb,hb'⟩ := exists_between hn
  refine ⟨b,hb',?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi t \ {t} = Ioi t by
    ext z
    simp only [mem_Ioi]
    exact and_iff_left_of_imp fun hz => hz.ne'] at ha
  filter_upwards [ha.eventually_lt_const hb,self_mem_nhdsWithin] with z hz hz'
  rw [slope_def_field,Center.diff,Center.diff,he,sub_self,sub_zero] at hz
  exact (div_lt_iff₀ (sub_pos.mpr (show t < z from hz'))).mp hz

theorem downward.fails_right (hd : downward P K d t) :
    ∀ᶠ z in 𝓝[>] t, fails P K d z := by
  obtain ⟨b,hb,hs⟩ := hd.slope
  have hi := (d.continuous_row d.k).continuousAt.eventually (lt_mem_nhds hd.1.2.1)
  filter_upwards [hs,hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h hzt
  exact ⟨hd.1.1,h,sub_neg.mp (hz.trans
    (mul_neg_of_neg_of_pos hb (sub_pos.mpr (show t < z from hzt))))⟩

theorem downward.bounded (hd : downward P K d t) : ¬escapes P K t := by
  intro h
  obtain ⟨z,hz,he⟩ := (hd.fails_right.and (h d.n)).exists
  exact lt_irrefl _ (he.2 d hz)

private theorem safe_residual (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (c : Center) (hc : c.fits P K)
    (he : reference P K t = (quotient c).val t 0) :
    ∀ᶠ n in atTop, 0 ≤ residual c t n := by
  filter_upwards [eventually_ge_atTop 1,(c.atWeight t ht.le).supported_eventually c.k]
    with n hn hi
  let r := Center.ofFamily (c.atWeight t ht.le) n c.k hn c.hk
  rw [residual,← he]
  exact sub_nonneg.mpr ((valid_iff hp hk ht.le).mp hv r hc hi)

theorem lower_uniformly (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (c : Center) (hc : c.fits P K) {b : ℝ} (hb : b < 0) :
    ∀ᶠ x in around t, t < x.1 →
      b*(x.1-t) < trial c x.1 x.2 - reference P K x.1 := by
  rcases (reference_le hp hk ht.le c hc).eq_or_lt with he|he
  · filter_upwards [residual_lower c ht hb (safe_residual hp hk ht hv c hc he)] with x hx
    intro h
    exact (hx h).trans_le (sub_le_sub_left (reference_le hp hk (ht.trans h).le c hc) _)
  have h := (quotient c).joint (quotient_origin c ht.le)
  have h' : Tendsto (fun x : ℝ × ℕ => reference P K x.1) (around t)
      (𝓝 (reference P K t)) := (reference_continuousAt P K ht.le).tendsto.comp tendsto_fst
  filter_upwards [supported c ht,h'.eventually_lt h he] with x hx hh
  intro hx'
  exact (mul_neg_of_neg_of_pos hb (sub_pos.mpr hx')).trans (sub_pos.mpr (hh.trans_eq hx.2))

theorem downward.dominates (hd : downward P K d t)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hv : t ∈ valid P K)
    (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[>] t, fails P K d z ∧
      ∀ n ≥ N, ∀ c ∈ s, 0 < counts c z n c.k ∧ d.gap z < trial c z n := by
  obtain ⟨b,hb,he⟩ := hd.slope
  let F := fun z n => ∀ c ∈ s, 0 < counts c z n c.k ∧
    (t < z → b*(z-t) < trial c z n - reference P K z)
  have h : ∀ᶠ x in around t, F x.1 x.2 := by
    apply (eventually_all_finite hs).mpr
    intro c hc
    exact ((supported c ht).mono fun _ h => h.1).and
      (lower_uniformly hp hk ht hv c (hf c hc) hb)
  obtain ⟨N,hN⟩ := rectangle (p:=F) h
  refine ⟨N,?_⟩
  filter_upwards [hd.fails_right,he,hN.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with z hz hm h' hz'
  refine ⟨hz,?_⟩
  intro n hn c hc
  have hv' := h' n hn c hc
  exact ⟨hv'.1, (sub_lt_sub_iff_right _).mp (hm.trans (hv'.2 hz'))⟩

end Patterns.Weighted.Joint
