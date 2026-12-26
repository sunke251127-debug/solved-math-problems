import Patterns.BulkPatch

/-!
# The first weight at a given density level

Every attainable level h ≤ 1 has a least weight. At that weight
the infimum is attained and all values are at least h. At every
larger weight there is a strict improvement.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Set Filter Topology Weighted.LocalAxis

def onset (S : Set ℕ) (h : ℝ) := sInf (hit S h)

variable {S : Set ℕ} {h z : ℝ}

theorem first (hh : h ≤ 1) (hs : (hit S h).Nonempty) :
    IsLeast (hit S h) (onset S h) := by
  obtain ⟨U,hU⟩ := hs
  obtain ⟨a,ha,hm⟩ := (compact_hit S hh hU.1).exists_isLeast
    (show (hit S h ∩ Iic U).Nonempty from ⟨U,hU,mem_Iic.mpr le_rfl⟩)
  have hl : IsLeast (hit S h) a := by
    refine ⟨ha.1,?_⟩
    intro t ht
    rcases le_total t U with he|he
    · exact hm ⟨ht,mem_Iic.mpr he⟩
    exact (show a ≤ U from ha.2).trans he
  rwa [onset,hl.csInf_eq]

theorem strict_iff (hh : h ≤ 1) (hs : (hit S h).Nonempty) (hz : 0 < z) :
    onset S h < z ↔ ∃ p ∈ S, 0 < p ∧ ∃ x ∈ Ioo 0 1, profile p x z < h := by
  constructor
  · intro ht
    obtain ⟨hl,p,hp,hp',x,hx,he⟩ := (first hh hs).1
    obtain ⟨y,hy,hi⟩ := descent hp' hx hl ht (he.trans hh)
    exact ⟨p,hp,hp',y,⟨hy.1,hy.2.trans hx.2⟩,hi.trans_le he⟩
  rintro ⟨p,hp,hp',x,hx,he⟩
  have ht : ∀ᶠ u in 𝓝[<] z, profile p x u < h :=
    ((profile_weight hp' hx hz).eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hi⟩ := (ht.and (Ioo_mem_nhdsLT hz)).exists
  exact ((first hh hs).2 ⟨hi.1,p,hp,hp',x,hx,hu.le⟩).trans_lt hi.2

theorem hit_iff (hh : h ≤ 1) (hs : (hit S h).Nonempty) :
    z ∈ hit S h ↔ onset S h ≤ z := by
  refine ⟨fun hz => (first hh hs).2 hz,fun hz => ?_⟩
  rcases hz.eq_or_lt with rfl|he
  · exact (first hh hs).1
  have ht := (first hh hs).1.1.trans he
  obtain ⟨p,hp,hp',x,hx,hi⟩ := (strict_iff hh hs ht).mp he
  exact ⟨ht,p,hp,hp',x,hx,hi.le⟩

theorem touch (hh : h ≤ 1) (hs : (hit S h).Nonempty) :
    IsLeast {v | ∃ p ∈ S, 0 < p ∧ ∃ x ∈ Ioo 0 1, profile p x (onset S h) = v} h := by
  obtain ⟨ht,p,hp,hp',x,hx,he⟩ := (first hh hs).1
  have hlo : ∀ q ∈ S, 0 < q → ∀ y ∈ Ioo (0:ℝ) 1, h ≤ profile q y (onset S h) := by
    intro q hq hq' y hy
    exact le_of_not_gt fun hu => (lt_irrefl _) ((strict_iff hh hs ht).mpr ⟨q,hq,hq',y,hy,hu⟩)
  refine ⟨⟨p,hp,hp',x,hx,he.antisymm (hlo p hp hp' x hx)⟩,?_⟩
  rintro _ ⟨q,hq,hq',y,hy,rfl⟩
  exact hlo q hq hq' y hy

end Patterns.Density.Barrier
