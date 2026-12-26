import Patterns.IntegerSearchPicks

/-!
# A minimum in a single column

Any strict failure lies below the column limit. Only finitely many
lengths can do as well. Minimizing over that finite set produces
a global minimum of the column and hence a member of the root list.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LastShift LongPattern LocalAxis Set Filter Topology

variable {P K n : ℕ} {c : Center} {z y : ℝ}

def good (c : Center) (z y : ℝ) :=
  {m : ℕ | 1 ≤ m ∧ 0 < counts c z m c.k ∧ trial c z m ≤ y}

theorem below_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hy : y < reference P K z) : (good c z y).Finite := by
  rcases hz.eq_or_lt with h|h
  · have he : good c z y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      exact (unit_strict hp hk ⟨hz,h ▸ zero_le_one⟩ (resize c n hn.1) hc hn.2.1).not_ge
        (hn.2.2.trans hy.le)
    rw [he]
    exact finite_empty
  have hh := trial_limit c h.le
  dsimp only at hh
  rw [← quotient_limit c h.le] at hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hh.eventually_const_lt (hy.trans_le (reference_le hp hk h.le c hc)))
  exact (finite_Iio N).subset fun n hn => lt_of_not_ge fun hl => (hN n hl).not_ge hn.2.2

theorem pick_lower (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hy : y < reference P K z) (hs : (good c z y).Nonempty) :
    ∃ m ∈ picks c z, m ∈ good c z y ∧ Lower c z (trial c z m) := by
  obtain ⟨m,hm,he⟩ := Set.exists_min_image _ (trial c z) (below_finite hp hk hc hz hy) hs
  have hl : Lower c z (trial c z m) := by
    intro n hn hi
    rcases le_total (trial c z n) y with h|h
    · exact he n ⟨hn,hi,h⟩
    exact hm.2.2.trans h
  exact ⟨m,picked hp hk hc hz (hm.2.2.trans hy.le) hl ⟨hm.1,hm.2.1,rfl⟩,hm,hl⟩

theorem replace (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hn : 1 ≤ n) (hi : 0 < counts c z n c.k) (hy : trial c z n ≤ reference P K z)
    (hx : n ∉ picks c z) :
    ∃ m ∈ picks c z, 1 ≤ m ∧ 0 < counts c z m c.k ∧ trial c z m < trial c z n := by
  by_cases h : Lower c z (trial c z n)
  · exact (hx (picked hp hk hc hz hy h ⟨hn,hi,rfl⟩)).elim
  unfold Lower at h
  push Not at h
  obtain ⟨i,hi',hb,he⟩ := h
  obtain ⟨m,hm,hv,_⟩ := pick_lower hp hk hc hz (he.trans_le hy) ⟨i,hi',hb,le_rfl⟩
  exact ⟨m,hm,hv.1,hv.2.1,hv.2.2.trans_lt he⟩

theorem pass_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z) :
    ColumnPass P K c z ↔ ∀ n ∈ picks c z, 1 ≤ n → 0 < counts c z n c.k →
      reference P K z ≤ trial c z n := by
  refine ⟨fun h n _ => h n,?_⟩
  intro h n hn hi
  by_contra! he
  obtain ⟨m,hm,hv,_⟩ := pick_lower hp hk hc hz he ⟨n,hn,hi,le_rfl⟩
  exact he.not_ge ((h m hm hv.1 hv.2.1).trans hv.2.2)

end Patterns.Weighted.IntegerSearch
