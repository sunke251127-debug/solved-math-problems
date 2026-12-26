import Patterns.CriticalOrderEnvelope
import Patterns.CriticalOrderCells

/-!
# An exact switching criterion, including tangent contacts

The threshold for a fixed center to control the value is weak.
In contrast, a moving length forces new formulas only where it
strictly beats every member of the finite early list.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {c d : Center} {t z : ℝ} {h : Switches P K c t}

theorem Split.early_wins (r : Split h J z) (hs : (early P K J t).Finite)
    (he : ∃ d ∈ early P K J t, d.gap z ≤ h.winningValue z) :
    ∃ d ∈ early P K J t, bandBest P K J d z := by
  obtain ⟨d,hd,hg⟩ := he
  obtain ⟨e,he,hmin⟩ := exists_min_image _ (fun b : Center => b.gap z) hs ⟨d,hd⟩
  have hf := r.early_failure he
  exact ⟨e,he,he.1,hf.1,hf.2.1,⟨e,hf.1,he.1,hf.2.1,rfl⟩,
    r.lower ((hmin _ hd).trans hg) hmin⟩

namespace Switches

variable (h : Switches P K c t)

def Beats (J : ℕ) (z : ℝ) := ∀ d ∈ early P K J t, h.winningValue z < d.gap z

theorem fixed_iff (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hv : t ∈ LongPattern.window P K J) :
    Formulas (scores P K J) t ↔
      ∀ᶠ z in 𝓝[>] t, ∃ d ∈ early P K J t, d.gap z ≤ h.winningValue z := by
  rw [band_formulas h.hp hk hj h.root_pos h.root]
  have hr := h.split hk hj hv
  constructor
  · rintro ⟨d,hd⟩
    have hm : ∀ᶠ z in 𝓝[>] t, d.gap z ≤ h.winningValue z := by
      filter_upwards [hr,hd] with z r ho
      exact ho.2.2.2.2 (r.subset (mem_insert _ _))
    have he : d ∈ early P K J t := by
      obtain ⟨_,hi⟩ := hd.exists
      refine ⟨hi.1,?_⟩
      filter_upwards [hd,hm,h.right] with z ho hl hz
      exact ⟨ho.2.1,ho.2.2.1,hl.trans_lt (h.improvement hz)⟩
    exact hm.mono fun _ hl => ⟨d,he,hl⟩
  intro he
  have hs := early_finite h.hp hk hj h.root_pos hv
  have hm := (hr.and he).mono fun _ hz => hz.1.early_wins hs hz.2
  simp only [← band_realizes] at hm ⊢
  obtain ⟨d,_,hd⟩ := (band_literal P K J).select h.root_pos.le hs hm
  exact ⟨d,hd⟩

theorem infinite_iff (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hv : t ∈ LongPattern.window P K J) :
    ¬Formulas (scores P K J) t ↔ ∃ᶠ z in 𝓝[>] t, h.Beats J z := by
  rw [h.fixed_iff hk hj hv,Filter.Frequently]
  apply not_congr
  apply eventually_congr
  exact Eventually.of_forall fun z => by
    constructor
    · rintro ⟨d,hd,hl⟩ hh
      exact (hh d hd).not_ge hl
    intro hh
    by_contra! hlt
    exact hh hlt

theorem beats_value (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hv : t ∈ LongPattern.window P K J)
    (he : ∀ᶠ z in 𝓝[>] t, h.Beats J z) :
    (fun z => sInf (scores P K J z)) =ᶠ[𝓝[>] t] h.winningValue := by
  filter_upwards [h.split hk hj hv,he] with z r hz
  have hl : IsLeast (scores P K J z) (h.winningValue z) :=
    ⟨r.subset (mem_insert _ _),r.lower le_rfl (fun d hd => (hz d hd).le)⟩
  exact hl.csInf_eq

theorem beats_winners (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hv : t ∈ LongPattern.window P K J) (he : ∀ᶠ z in 𝓝[>] t, h.Beats J z) :
    h.Identifies (bandBest P K J) := by
  filter_upwards [h.split hk hj hv,he] with z r hz d
  have hl : IsLeast (scores P K J z) (h.winningValue z) :=
    ⟨r.subset (mem_insert _ _),r.lower le_rfl (fun d hd => (hz d hd).le)⟩
  constructor
  · intro ho
    exact ((r.winners d).mp ho).1.resolve_left fun hd =>
      (hz d hd).not_ge (ho.2.2.2.2 hl.1)
  rintro ⟨ht,hm⟩
  obtain ⟨hs,hg⟩ := h.target.equal ht (h.root_pos.trans r.near.2).le d.hn
  have hn := (h.choices r.near).mpr hm
  have hh : h.winningValue z = trial c z d.n :=
    ((h.minimizes r.near).2 _ hn.1).antisymm (hn.2 _ (h.minimizes r.near).1)
  have he' : h.winningValue z = d.gap z := hh.trans hg
  exact ⟨ht.score.trans_le hj,ht.fits,(h.live r.near hn.1).trans_eq hs,he' ▸ hl⟩

end Switches

end Patterns.Weighted.CriticalOrder
