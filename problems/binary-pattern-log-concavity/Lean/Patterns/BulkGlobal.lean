import Patterns.BulkCritical

/-!
# The threshold of the lower envelope

The first genuine contact is realized by a finite pattern size. Before
it the adjoined value 1 is the only reason the envelope is at most 1.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Set Weighted.LocalAxis

variable {P Q p : ℕ} {z : ℝ}

theorem tail_hit (P : ℕ) : (hit (Ici P) 1).Nonempty :=
  attainable.mpr ⟨max P 14,mem_Ici.mpr (le_max_left _ _),le_max_right _ _⟩

theorem window_lt (P : ℕ) : window P < firstWeight P := by
  obtain ⟨hz,p,hp,hp',x,hx,he⟩ := (first le_rfl (tail_hit P)).1
  exact (window_le hp' (mem_Ici.mp hp)).trans_lt (dip_bound hp' hx.1 hx.2 hz he)

theorem firstWeight_mono (h : P ≤ Q) : firstWeight P ≤ firstWeight Q := by
  obtain ⟨hz,p,hp,hp',x,hx,he⟩ := (first le_rfl (tail_hit Q)).1
  exact (first le_rfl (tail_hit P)).2
    ⟨hz,p,mem_Ici.mpr (h.trans (mem_Ici.mp hp)),hp',x,hx,he⟩

theorem firstWeight_min (P : ℕ) :
    IsLeast {z | ∃ p, P ≤ p ∧ 14 ≤ p ∧ critical p = z} (firstWeight P) := by
  have ht := first le_rfl (tail_hit P)
  obtain ⟨hz,p,hp,hp',x,hx,he⟩ := ht.1
  have hl : 14 ≤ p := by
    by_contra! h
    exact he.not_gt (short_profile hp' (by omega) hx.1 hx.2 hz)
  have aux : ∀ q, P ≤ q → 14 ≤ q → firstWeight P ≤ critical q := by
    intro q hq hq'
    have hs : (hit {q} 1).Nonempty := attainable.mpr ⟨q,mem_singleton q,hq'⟩
    obtain ⟨hu,r,hr,hr',y,hy,hy'⟩ := (first le_rfl hs).1
    rw [mem_singleton_iff] at hr
    subst r
    exact ht.2 ⟨hu,q,mem_Ici.mpr hq,hr',y,hy,hy'⟩
  refine ⟨⟨p,mem_Ici.mp hp,hl,le_antisymm ?_ (aux p (mem_Ici.mp hp) hl)⟩,?_⟩
  · have hs : (hit {p} 1).Nonempty := attainable.mpr ⟨p,mem_singleton p,hl⟩
    exact (first le_rfl hs).2 ⟨hz,p,mem_singleton p,hp',x,hx,he⟩
  rintro _ ⟨q,hq,hq',rfl⟩
  exact aux q hq hq'

theorem bulk_lt (hp : 1 ≤ P) (hz : 0 < z) :
    bulk P z < 1 ↔ firstWeight P < z := by
  rw [firstWeight,strict_iff le_rfl (tail_hit P) hz]
  constructor
  · intro h
    obtain ⟨p,hp',x,hx,he⟩ := bulk_dip hp hz h
    exact ⟨p,mem_Ici.mpr hp'.1,hp.trans hp'.1,x,radii_inside hz hx,he.trans_lt h⟩
  rintro ⟨p,hp',_,x,hx,he⟩
  exact (bulk_le hp hz (mem_Ici.mp hp') hx).trans_lt he

theorem bulk_eq (hp : 1 ≤ P) (hz : 0 < z) :
    bulk P z = 1 ↔ z ≤ firstWeight P := by
  rw [← not_lt,← bulk_lt hp hz,not_lt]
  exact ⟨fun he => he.ge,fun hh => (bulk_le_one hp hz).antisymm hh⟩

theorem tail_bracket (hp : 300000 ≤ P) :
    window P < firstWeight P ∧ firstWeight P < 73*(P:ℝ)^2 := by
  have hl : 14 ≤ P := by omega
  exact ⟨window_lt P,((firstWeight_min P).2 ⟨P,le_rfl,hl,rfl⟩).trans_lt (bracket hp).2⟩

end Patterns.Density.Barrier
