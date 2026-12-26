import Patterns.BulkMillion
import Patterns.BulkDescent

/-!
# Compact activity sets for a fixed level

The index set S can be a singleton, a tail of the positive integers,
or any other set of pattern sizes. Each bounded set of weights needs
only finitely many compact radius windows.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Set Weighted.LocalAxis

def hit (S : Set ℕ) (h : ℝ) : Set ℝ :=
  {z | 0 < z ∧ ∃ p ∈ S, 0 < p ∧ ∃ x ∈ Ioo 0 1, profile p x z ≤ h}

def patch (p : ℕ) (U h : ℝ) :=
  Prod.snd '' {v ∈ radii p U ×ˢ Icc 1 U | profile p v.1 v.2 ≤ h}

variable {S : Set ℕ} {p : ℕ} {U h z : ℝ}

theorem compact_patch (hp : 0 < p) (hu : 0 < U) (h : ℝ) : IsCompact (patch p U h) := by
  have hc : IsCompact (radii p U ×ˢ Icc 1 U) := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn (fun v : ℝ × ℝ => profile p v.1 v.2) (radii p U ×ˢ Icc 1 U) := by
    intro v hv
    exact (profile_continuous hp (radii_inside hu hv.1)
      (zero_lt_one.trans_le hv.2.1)).continuousWithinAt
  have hd := hc.isClosed.isClosed_le hf (continuousOn_const (c:=h))
  exact (hc.of_isClosed_subset hd fun _ hv => hv.1).image continuous_snd

theorem hit_bounded (S : Set ℕ) (hh : h ≤ 1) (hu : 0 < U) :
    hit S h ∩ Iic U = ⋃ p ∈ candidates 1 U ∩ S, patch p U h := by
  ext z
  constructor
  · rintro ⟨⟨hz,p,hp,hp',x,hx,he⟩,hz'⟩
    obtain ⟨hc,hr⟩ := dip_location le_rfl hp' hx hz hz' (he.trans hh)
    have ht := dip_bound hp' hx.1 hx.2 hz (he.trans hh)
    have hs := (million 1).trans_le (window_le hp' (show 1 ≤ p from hp'))
    have hi : 1 ≤ z := by linarith only [ht,hs]
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨⟨hc,hp⟩,(x,z),⟨⟨hr,hi,hz'⟩,he⟩,rfl⟩⟩
  intro hv
  obtain ⟨p,hp⟩ := mem_iUnion.mp hv
  obtain ⟨⟨hc,hs⟩,⟨x,w⟩,⟨⟨hx,hw⟩,he⟩,rfl⟩ := mem_iUnion.mp hp
  exact ⟨⟨zero_lt_one.trans_le hw.1,p,hs,hc.1,x,radii_inside hu hx,he⟩,hw.2⟩

theorem compact_hit (S : Set ℕ) (hh : h ≤ 1) (hu : 0 < U) :
    IsCompact (hit S h ∩ Iic U) := by
  rw [hit_bounded S hh hu]
  exact ((candidates_finite 1 U).inter_of_left S).isCompact_biUnion
    fun _ hp => compact_patch hp.1.1 hu h

end Patterns.Density.Barrier
