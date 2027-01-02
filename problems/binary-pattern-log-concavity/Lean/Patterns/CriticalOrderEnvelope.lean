import Patterns.CriticalOrderEarly

/-!
# The envelope of the fixed exceptions and the moving minimum

These formulas include all ties at every weight of a right interval.
When a fixed exception exists it always wins the race to fail first.
It need not attain the smallest value.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {c d : Center} {t z y : ℝ} {h : Switches P K c t}

/-- A single moving value and the finitely many fixed exceptions. -/
def candidates (h : Switches P K c t) (J : ℕ) (z : ℝ) : Set ℝ :=
  insert (h.winningValue z) ((fun d : Center => d.gap z) '' early P K J t)

namespace Split

variable (r : Split h J z)
include r

theorem early_failure (hd : d ∈ early P K J t) : fails P K d z :=
  ((r.failures d).mpr (.inl hd)).2

theorem first (he : (early P K J t).Nonempty) (d : Center) :
    bandFirst P K J d z ↔ d ∈ early P K J t ∧ ∀ e ∈ early P K J t, d.n ≤ e.n := by
  constructor
  · rintro ⟨hi,hf,hm⟩
    have hh (e) (he : e ∈ early P K J t) := hm e he.1 (r.early_failure he)
    refine ⟨((r.failures d).mp ⟨hi,hf⟩).resolve_right ?_,hh⟩
    obtain ⟨e,he⟩ := he
    exact fun hl => (r.short e he).not_ge (hl.2.trans (hh e he))
  rintro ⟨hd,hm⟩
  refine ⟨hd.1,r.early_failure hd,fun e hi hf => ?_⟩
  rcases (r.failures e).mp ⟨hi,hf⟩ with he|he
  · exact hm e he
  exact (r.short d hd).le.trans he.2

theorem member {n : ℕ} (hn : h.N ≤ n) : trial c z n ∈ scores P K J z :=
  ⟨resize c n (h.start.trans_le hn),h.target.fits,h.target.score.trans_le r.inc,h.live r.near hn,rfl⟩

theorem subset : candidates h J z ⊆ scores P K J z := by
  rintro x (rfl|⟨d,hd,rfl⟩)
  · exact r.member (h.minimizes r.near).1
  have hf := r.early_failure hd
  exact ⟨d,hf.1,hd.1,hf.2.1,rfl⟩

theorem dominates (hd : Target P K d) (hn : h.firstLengthAt z ≤ d.n) :
    h.winningValue z ≤ d.gap z := by
  have hg : trial c z d.n = d.gap z :=
    (h.target.equal hd (h.root_pos.trans r.near.2).le d.hn).2
  exact ((h.minimizes r.near).2 _ ((h.first_large r.near).trans hn)).trans_eq hg

theorem lower (hl : y ≤ h.winningValue z) (he : ∀ d ∈ early P K J t, y ≤ d.gap z) :
    y ∈ lowerBounds (scores P K J z) := by
  rintro _ ⟨d,hd,hi,hs,rfl⟩
  by_contra! hg
  have hf : fails P K d z := ⟨hd,hs,hg.trans_le (hl.trans (h.improvement r.near).le)⟩
  rcases (r.failures d).mp ⟨hi,hf⟩ with ha|⟨ht,hn⟩
  · exact hg.not_ge (he d ha)
  exact hg.not_ge (hl.trans (r.dominates ht hn))

theorem least_iff :
    IsLeast (scores P K J z) y ↔ IsLeast (candidates h J z) y := by
  constructor
  · rintro ⟨⟨d,hd,hi,hs,rfl⟩,hl⟩
    have hh : d.gap z ≤ h.winningValue z := hl (r.subset (mem_insert _ _))
    refine ⟨?_,fun _ hx => hl (r.subset hx)⟩
    have hf : fails P K d z := ⟨hd,hs,hh.trans_lt (h.improvement r.near)⟩
    rcases (r.failures d).mp ⟨hi,hf⟩ with ha|⟨ht,hn⟩
    · exact .inr ⟨d,ha,rfl⟩
    exact .inl (hh.antisymm (r.dominates ht hn))
  intro hy
  exact ⟨r.subset hy.1,r.lower (hy.2 (mem_insert _ _)) (fun d hd => hy.2 (.inr ⟨d,hd,rfl⟩))⟩

theorem values (hs : (early P K J t).Finite) :
    sInf (scores P K J z) = sInf (candidates h J z) := by
  have hf : (candidates h J z).Finite := (hs.image _).insert _
  obtain ⟨v,hv,hm⟩ := exists_min_image _ id hf ⟨_,mem_insert _ _⟩
  have hl : IsLeast (candidates h J z) v := ⟨hv,fun _ hx => hm _ hx⟩
  exact (r.least_iff.mpr hl).csInf_eq.trans hl.csInf_eq.symm

theorem winners (d : Center) :
    bandBest P K J d z ↔ (d ∈ early P K J t ∨ Target P K d ∧ h.Chosen z d.n) ∧
      IsLeast (candidates h J z) (d.gap z) := by
  have hz := (h.root_pos.trans r.near.2).le
  constructor
  · rintro ⟨hi,hd,hs,ho⟩
    refine ⟨?_,r.least_iff.mp ho⟩
    have hl := ho.2 (r.member (h.minimizes r.near).1)
    have hf : fails P K d z := ⟨hd,hs,hl.trans_lt (h.improvement r.near)⟩
    rcases (r.failures d).mp ⟨hi,hf⟩ with ha|⟨ht,hn⟩
    · exact .inl ha
    have hg : trial c z d.n = d.gap z := (h.target.equal ht hz d.hn).2
    exact .inr ⟨ht,(h.choices r.near).mp ⟨(h.first_large r.near).trans hn,
      fun m hm => hg.trans_le (ho.2 (r.member hm))⟩⟩
  rintro ⟨hd,ho⟩
  rcases hd with he|⟨ht,hm⟩
  · have hf := r.early_failure he
    exact ⟨he.1,hf.1,hf.2.1,r.least_iff.mpr ho⟩
  have hf := (h.choices r.near).mpr hm
  exact ⟨ht.score.trans_le r.inc,ht.fits,
    (h.live r.near hf.1).trans_eq (h.target.equal ht hz d.hn).1,r.least_iff.mpr ho⟩

end Split

end Patterns.Weighted.CriticalOrder
