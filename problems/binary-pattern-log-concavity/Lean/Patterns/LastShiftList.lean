import Patterns.LastShiftTotal
import Patterns.LongPatternFull

/-!
# Complete lists on compact parts of the first-order cap

No flat-tail exception or second-order sign certificate is needed.
Only the statements passing from a bounded band to an unrestricted
score range use assumptions on the large-score asymptotics.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LocalAxis LongPattern Set Filter Topology

variable {P K J N : ℕ} {z y U : ℝ} {c : Center} {S : Set ℝ}

theorem strict_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hv : ColumnPass P K c z) :
    ∀ᶠ n in atTop, 0 < counts c z n c.k → reference P K z < trial c z n := by
  have hf := (count_all hp hk hc hz le_rfl (show Lower c z (reference P K z) from hv)).1
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn hi
  have hm : 1 ≤ n := by omega
  exact (hv n hm hi).lt_of_ne (fun he => hn.not_ge (hN ⟨hm,hi,he.symm⟩))

theorem all_in_list (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hr : Retains P K J N z) (he : y ≤ reference P K z)
    (hy : y ∈ lowerBounds (scores P K J z)) :
    attaining P K J z y ⊆ list P K J N := by
  rintro c ⟨hc,hi,hb,rfl⟩
  rcases le_or_gt c.n N with hn|hn
  · exact ⟨bounded_test _ hp hk hc hn hb he,hi⟩
  obtain ⟨d,hd,_,_,hb',hg⟩ := hr.shorter hp hk hc hi hb he hn
  rcases hg with hg|⟨_,hg,hf⟩
  · exact (hg.not_ge (hy ⟨d,hd.1.1,hd.2,hb',rfl⟩)).elim
  have hv := column_lower hi hc hy
  rw [hg] at hv
  exact (no_flat hp hk hc hz hv hf).elim

theorem contacts_in_list (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K)
    (hr : Retains P K J N z) (hi : c.k ≤ J) (hc : contact P K c z) :
    c ∈ list P K J N := by
  apply all_in_list hp hk hv.1 hr le_rfl _ (show c ∈ attaining P K J z _ from
    ⟨hc.1,hi,hc.2⟩)
  rintro _ ⟨d,hd,_,hb,rfl⟩
  exact hv.2.1 ⟨d,hd,hb,rfl⟩

theorem winners_in_list (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hr : Retains P K J N z) (hi : c.k ≤ J) (ho : optimizer P K c z) :
    c ∈ list P K J N := by
  apply all_in_list hp hk hz hr (optimizer_le hp hk hz ho) _ (show c ∈ attaining P K J z _ from
    ⟨ho.1,hi,ho.2.1,rfl⟩)
  rintro _ ⟨d,hd,_,hb,rfl⟩
  exact ho.2.2.2 ⟨d,hd,hb,rfl⟩

def Complete (P K J N : ℕ) (z : ℝ) : Prop :=
  ∃ y, IsGLB (scores P K J z) y ∧ IsLeast (candidates P K J N z) y ∧
    attaining P K J z y ⊆ list P K J N

theorem complete (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hr : Retains P K J N z) : Complete P K J N z := by
  obtain ⟨y,hy,hl⟩ := hr.minimum hp hk hj hz
  exact ⟨y,hy,hl,all_in_list hp hk hz hr (hl.2 (mem_insert _ _)) hy.1⟩

theorem compact_complete (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hs : IsCompact S) : ∃ N, ∀ z ∈ S, z ∈ cap P K → Complete P K J N z := by
  obtain ⟨N,hN⟩ := compact hp hk J hs
  exact ⟨N,fun z hz ht => complete hp hk hj ht.1 (hN z hz ht)⟩

theorem cap_complete (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hj' : P < firstOddAtLeast K) :
    ∃ N, ∀ z ∈ cap P K, Complete P K J N z := by
  obtain ⟨N,hN⟩ := global hp hk J hj'
  exact ⟨N,fun z hz => complete hp hk hj hz.1 (hN z hz)⟩

def AllScores (P K J N : ℕ) (z : ℝ) : Prop :=
  (∃ y, IsGLB (values P K z) y ∧ IsLeast (candidates P K J N z) y) ∧
  ∀ c, optimizer P K c z → c ∈ list P K J N

theorem full_list (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (h : FullList P K J N z) : AllScores P K J N z := by
  refine ⟨h.1,fun c ho => (h.2 c ho).resolve_right ?_⟩
  rintro ⟨he,hf⟩
  apply no_flat hp hk ho.1 hz _ hf
  intro n hn hi
  rw [← he]
  exact ho.2.2.2 ⟨resize c n hn,ho.1,hi,rfl⟩

theorem whole_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) :
    ∃ J N, ∀ z ∈ cap P K, AllScores P K J N z := by
  obtain ⟨J,N,h⟩ := full_cap hp hk hj hi hs
  exact ⟨J,N,fun z hz => full_list hp hk hz.1 (h z hz)⟩

end Patterns.Weighted.LastShift
