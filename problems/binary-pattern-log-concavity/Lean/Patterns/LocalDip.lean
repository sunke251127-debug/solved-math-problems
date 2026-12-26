import Patterns.LocalScoreSide

/-!
# A necessary density dip for any extra return

Nothing about a saddle correction is assumed. If a valid return
is not inherited from the long subfamily, the reference at that
weight must meet or exceed a realized interior bulk value.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Joint Axis Set Filter Topology

variable {P K p : ℕ} {t : ℝ}

theorem Obstruction.not_separated (h : Obstruction P K t p)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ScoreTail P K t) : ¬Separated P K t := by
  intro he
  obtain ⟨J,hJ⟩ := hs.left hp (above_one hp hk h.1) h.1.1 he
  obtain ⟨z,hh,_,⟨c,hc⟩,hg⟩ := (hJ.and (h.2.2.2.1 J)).exists
  exact hh c (hg c hc).2.1 hc

theorem Obstruction.dip (h : Obstruction P K t p) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : ScoreTail P K t) :
    (max 16 ((P:ℝ)+2))^2 < 16*t ∧ bulk P t ≤ reference P K t ∧
      (∃ q ∈ candidates P t, ∃ x ∈ radii q t, profile q x t = bulk P t) ∧
      ∀ y ∈ values P K t, bulk P t ≤ y := by
  have ht := zero_lt_one.trans (above_one hp hk h.1)
  have hn := h.not_separated hp hk hs
  have hl := le_of_not_gt (fun he => hn (.inl he))
  exact ⟨lt_of_not_ge fun he => hn (separated_small hp K ht he),hl,
    bulk_dip hp ht (hl.trans_lt (below_one P K t)),fun _ hy => hl.trans (h.1.1.2.1 hy)⟩

theorem small_returns (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : LongAlternative P K) (hc : ShortPass P K) (hs : ScoreTail P K t)
    (ht : t ∈ returns (valid P K)) (he : 16*t ≤ (max 16 ((P:ℝ)+2))^2) :
    t ∈ returns (baseSet P K) := by
  by_contra hx
  obtain ⟨p,hp'⟩ := obstruction hp hu hk hl hc ht hx
  exact he.not_gt (hp'.dip hp hk hs).1

theorem small_axis (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : LongAlternative P K) (hc : ShortPass P K)
    (hs : ∀ t ∈ valid P K, 1 < t → ScoreTail P K t)
    (hb : ∀ t ∈ valid P K, 16*t ≤ (max 16 ((P:ℝ)+2))^2) :
    AtMostTwo (valid P K) := by
  apply (returns_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr
  have hi : returns (valid P K) ⊆ returns (baseSet P K) :=
    fun t ht => small_returns hp hu hk hl hc (hs t ht.1 (above_one hp hk ht)) ht (hb t ht.1)
  exact fun _ hx _ hy => base_subsingleton hp hk hl (hi hx) (hi hy)

end Patterns.Weighted.LocalAxis
