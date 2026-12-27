import Patterns.CoverCompact

/-!
# A finite list and a single column give the minimum and all ties

The exceptional column can be started at any prescribed length.
We retain every split. At its finite lengths all splits have the
same support and gap, so one representative suffices for values.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern Turning CriticalOrder Set

variable {P K J N a : ℕ} {z : ℝ} {c : Center}

def kept (P K J N a : ℕ) := {c : Center |
  c ∈ list P K J N ∨ a ≤ c.n ∧ Target P K c}

def entries (P K J N a : ℕ) (z : ℝ) :=
  insert (reference P K z) ((fun c : Center => c.gap z) ''
    {c ∈ kept P K J N a | 0 < c.row z c.k})

theorem scope (hj : firstOddAtLeast K ≤ J) (hc : c ∈ kept P K J N a) :
    c.fits P K ∧ c.k ≤ J := by
  rcases hc with hl|⟨_,ht⟩
  · exact ⟨hl.1.1,hl.2⟩
  exact ⟨ht.fits,ht.score.trans_le hj⟩

theorem keep_all (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (a : ℕ) : ∃ N, ∀ z : ℝ, 0 ≤ z → ∀ c : Center, bandBest P K J c z →
    c ∈ kept P K J N a := by
  obtain ⟨M,hM⟩ := one_column hp hk hj
  refine ⟨max M a,?_⟩
  intro z hz c hc
  by_cases hn : c.n ≤ max M a
  · have he := hc.2.2.2.isGLB.unique (glb hp hk hj hz)
    exact .inl ⟨bounded_test c hp hk hc.2.1 hn hc.2.2.1
      (he.le.trans (le_reference hp hk hj hz)),hc.1⟩
  exact .inr ⟨(le_max_right _ _).trans (lt_of_not_ge hn).le,
    (hM z hz c hc).resolve_left (fun h => hn (h.trans (le_max_left _ _)))⟩

theorem entry_min (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z)
    (h : ∀ c : Center, bandBest P K J c z → c ∈ kept P K J N a) :
    IsLeast (entries P K J N a z) (minimum P K J z) := by
  have hh := glb hp hk hj hz
  constructor
  · obtain ⟨y,hl,hy,_⟩ := Uniform.search hp hk hj hz
    rw [hh.unique hy]
    rcases hl.1 with rfl|⟨d,⟨hd,hb⟩,rfl⟩
    · exact mem_insert _ _
    have hi := IntegerSearch.table_scope hd
    exact mem_insert_of_mem _ ⟨d,⟨h d ⟨hi.2.1,hi.1,hb,
      ⟨d,hi.1,hi.2.1,hb,rfl⟩,hy.1⟩,hb⟩,rfl⟩
  rintro _ (rfl|⟨d,⟨hd,hb⟩,rfl⟩)
  · exact le_reference hp hk hj hz
  have hi := scope hj hd
  exact hh.1 ⟨d,hi.1,hi.2,hb,rfl⟩

theorem band_entries (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (a : ℕ) : ∃ N, ∀ z : ℝ, 0 ≤ z →
      IsLeast (entries P K J N a z) (minimum P K J z) ∧
      ∀ c : Center, bandBest P K J c z → c ∈ kept P K J N a := by
  obtain ⟨N,hN⟩ := keep_all hp hk hj a
  exact ⟨N,fun z hz => ⟨entry_min hp hk hj hz (hN z hz),hN z hz⟩⟩

theorem same_column (hc : Target P K c) {d : Center} (hd : Target P K d) (hz : 0 ≤ z)
    (hn : c.n = d.n) : c.row z c.k = d.row z d.k ∧ c.gap z = d.gap z := by
  have h := hc.equal hd hz c.hn
  rw [hn] at h
  change counts c z c.n c.k = counts d z d.n d.k ∧ trial c z c.n = trial d z d.n
  rwa [hn]

end Patterns.Weighted.Cover
