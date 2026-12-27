import Patterns.CoverSequences
import Patterns.RayGlobal

/-!
# A common finite table with every tie

A bound for the lengths of the actual winners is necessary and
sufficient for a table preserving all of them. It can be stronger
than a table giving just the value. At a root the point itself
belongs to the region with a finite table.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift CriticalOrder Set

variable {P K J N : ℕ} {z t a : ℝ}

def Winners (P K J : ℕ) :=
  {c : Center | ∃ z : ℝ, 0 ≤ z ∧ bandBest P K J c z}

theorem table_of_length (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hn : ∀ c : Center, bandBest P K J c z → c.n ≤ N) :
    Complete P K J N z := by
  obtain ⟨y,hl,hy,_⟩ := Uniform.search hp hk hj hz
  have hr := hl.2 (mem_insert _ _)
  have hs : attaining P K J z y ⊆ list P K J N := by
    rintro c ⟨hc,hi,hb,hg⟩
    have ho : bandBest P K J c z :=
      ⟨hi,hc,hb,⟨c,hc,hi,hb,rfl⟩,hg.symm ▸ hy.1⟩
    exact ⟨bounded_test c hp hk hc (hn c ho) hb (hg.le.trans hr),hi⟩
  refine ⟨y,hy,⟨?_,?_⟩,hs⟩
  · rcases hl.1 with rfl|⟨d,⟨hd,hb⟩,rfl⟩
    · exact mem_insert _ _
    have hi := IntegerSearch.table_scope hd
    exact mem_insert_of_mem _ ⟨d,⟨hs (show d ∈ attaining P K J z (d.gap z) from
      ⟨hi.1,hi.2.1,hb,rfl⟩),hb⟩,rfl⟩
  rintro _ (rfl|⟨d,⟨hd,hb⟩,rfl⟩)
  · exact hr
  exact hy.1 ⟨d,hd.1.1,hd.2,hb,rfl⟩

theorem tables_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (∃ N, ∀ z : ℝ, 0 ≤ z → Complete P K J N z) ↔ ¬Unbounded P K J := by
  constructor
  · rintro ⟨N,hN⟩ h
    obtain ⟨z,hz,_,hc,hn⟩ := h N
    exact hn.not_ge (length_of_table (hN z hz) hc)
  intro h
  unfold Unbounded at h
  push Not at h
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun z hz => table_of_length hp hk hj hz (hN z hz)⟩

theorem winners_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (Winners P K J).Finite ↔ ¬Unbounded P K J := by
  constructor
  · intro hf h
    obtain ⟨N,hN⟩ := (hf.image Center.n).bddAbove
    obtain ⟨z,hz,c,hc,hn⟩ := h N
    exact hn.not_ge (hN (mem_image_of_mem _ (show c ∈ Winners P K J from ⟨z,hz,hc⟩)))
  intro h
  obtain ⟨N,hN⟩ := (tables_iff hp hk hj).mpr h
  apply (list_finite P K J N).subset
  rintro c ⟨z,hz,hi,hf,hb,hl⟩
  obtain ⟨y,hy,_,hs⟩ := hN z hz
  exact hs ⟨hf,hi,hb,hl.isGLB.unique hy⟩

theorem off_right (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) (ha : t < a) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → z ∉ Ioo t a → Complete P K J N z := by
  obtain ⟨N,hN⟩ := locate hp hk hj ht hr ha
  exact ⟨N,fun z hz hu => table_of_length hp hk hj hz fun c hc =>
    le_of_not_gt fun hn => hu (hN z hz c hc hn).1⟩

theorem finite_of_miss (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : t ∉ LongPattern.window P K J) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → Complete P K J N z :=
  (tables_iff hp hk hj).mpr fun h => hv (h.valid hp hk hj ht hr)

theorem unbounded_of_infinite (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (h : ¬Ray.FiniteLaws P K J) : Unbounded P K J := by
  by_contra hn
  obtain ⟨N,hN⟩ := (tables_iff hp hk hj).mpr hn
  exact h ((Ray.finite_iff hp hk hj).mpr ⟨N,fun z hz => Ray.records (hN z hz)⟩)

end Patterns.Weighted.Cover
