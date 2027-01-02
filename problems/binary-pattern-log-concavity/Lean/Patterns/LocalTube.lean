import Patterns.LocalFloor

/-!
# Continuity in the weight of the capped density

A minimizing radius supplies the upper bound. For the lower bound,
a tube about each compact radius interval works simultaneously for
all nearby positive weights. Only a finite intersection is used.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Set Filter Topology

variable {P p : ℕ} {t b U : ℝ}

theorem lower_tube (hp : 1 ≤ P) (ht : 0 < t) (hu : t < U) (hb : b < bulk P t)
    (hc : p ∈ candidates P U) :
    ∀ᶠ z in 𝓝 t, ∀ x ∈ radii p U, b < profile p x z := by
  let S := {y : ℝ × ℝ | b < profile p y.1 y.2}
  have hi : radii p U ×ˢ {t} ⊆ interior S := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    obtain rfl : z = t := hz
    have hr := radii_inside (ht.trans hu) hx
    apply mem_interior_iff_mem_nhds.mpr
    exact (profile_continuous (hp.trans hc.1) hr ht).eventually
      (lt_mem_nhds (hb.trans_le (bulk_le hp ht hc.1 hr)))
  obtain ⟨a,d,_,hd,ha,hd',had⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hi
  have hh : t ∈ d := hd' (mem_singleton t)
  filter_upwards [hd.mem_nhds hh] with z hz x hx
  exact (show (x,z) ∈ S from interior_subset (had ⟨ha hx,hz⟩))

theorem bulk_lower (hp : 1 ≤ P) (ht : 0 < t) (hb : b < bulk P t) :
    ∀ᶠ z in 𝓝 t, b < bulk P z := by
  let U := t+1
  have hu : t < U := lt_add_of_pos_right t one_pos
  have hh : ∀ᶠ z in 𝓝 t, ∀ p ∈ candidates P U, ∀ x ∈ radii p U, b < profile p x z :=
    (eventually_all_finite (candidates_finite P U)).mpr fun _ hc => lower_tube hp ht hu hb hc
  filter_upwards [hh,Ioo_mem_nhds ht hu] with z he hz
  rcases (compact_least hp hz.1 hz.2.le).1 with h|hy
  · rw [h]
    exact hb.trans_le (bulk_le_one hp ht)
  obtain ⟨p,hm⟩ := mem_iUnion.mp hy
  obtain ⟨hc,x,hx,h⟩ := mem_iUnion.mp hm
  exact (he p hc x hx).trans_eq h

theorem bulk_upper (hp : 1 ≤ P) (ht : 0 < t) (hb : bulk P t < b) :
    ∀ᶠ z in 𝓝 t, bulk P z < b := by
  rcases (least_bulk hp ht).1 with h|⟨p,hp',x,hx,h⟩
  · filter_upwards [lt_mem_nhds ht] with z hz
    exact (bulk_le_one hp hz).trans_lt (h ▸ hb)
  have he : ∀ᶠ z in 𝓝 t, profile p x z < b :=
    (profile_weight (hp.trans hp') hx ht).eventually (gt_mem_nhds (h.trans_lt hb))
  filter_upwards [he,lt_mem_nhds ht] with z hh hz
  exact (bulk_le hp hz hp' hx).trans_lt hh

theorem bulk_continuous (hp : 1 ≤ P) (ht : 0 < t) : ContinuousAt (bulk P) t :=
  tendsto_order.mpr ⟨fun _ => bulk_lower hp ht,fun _ => bulk_upper hp ht⟩

end Patterns.Weighted.LocalAxis
