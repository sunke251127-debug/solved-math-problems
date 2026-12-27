import Patterns.RayChoice
import Patterns.CriticalOrderLocation

/-!
# All minimizing tuples eventually stabilize

The reference may win without any finite center attaining the infimum.
The eventual set below allows the empty set and retains every split.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift CriticalOrder Set Filter

variable {P K J N : ℕ} {c : Center} {z : ℝ}

theorem winner_iff (hc : Complete P K J N z) (hz : 0 < z) :
    bandBest P K J c z ↔
      c ∈ list P K J N ∧ 0 < c.row 1 c.k ∧ Wins (laws P K J N) (centerLaw c) z := by
  have h := records hc
  obtain ⟨y,hy,_,hs⟩ := hc
  constructor
  · rintro ⟨hi,hf,hb,hl⟩
    have ha := hs (show c ∈ attaining P K J z y from ⟨hf,hi,hb,hl.isGLB.unique hy⟩)
    have ht := (c.row_transfer _ hz.le one_pos).2 hb
    have hd : centerLaw c ∈ laws P K J N := .inr (.inr ⟨c,⟨ha,ht⟩,rfl⟩)
    refine ⟨ha,ht,(wins_iff h hz hd).mpr ?_⟩
    rw [center_value c hb]
    exact hl.isGLB
  rintro ⟨ha,ht,hw⟩
  have hb := (c.row_transfer _ zero_le_one hz).2 ht
  have hd : centerLaw c ∈ laws P K J N := .inr (.inr ⟨c,⟨ha,ht⟩,rfl⟩)
  have he := (wins_iff h hz hd).mp hw
  rw [center_value c hb] at he
  exact ⟨ha.2,ha.1.1,hb,⟨c,ha.1.1,ha.2,hb,rfl⟩,he.1⟩

theorem eventual_winners (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ S : Set Center, S.Finite ∧
      ∀ᶠ z : ℝ in atTop, ∀ c, bandBest P K J c z ↔ c ∈ S := by
  obtain ⟨N,hN⟩ := eventually_complete hp hk hj
  obtain ⟨z,hz,hs,ht⟩ := (hN.and ((stable (laws_finite P K J N)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  refine ⟨{c | bandBest P K J c z},(list_finite P K J N).subset
    (fun _ h => ((winner_iff hz ht).mp h).1),?_⟩
  filter_upwards [hN,eventually_ge_atTop z] with w hw hi c
  change bandBest P K J c w ↔ bandBest P K J c z
  rw [winner_iff hw (ht.trans_le hi),winner_iff hz ht]
  refine and_congr_right fun hc => and_congr_right fun hb => ?_
  exact (hs (centerLaw c) (.inr (.inr ⟨c,⟨hc,hb⟩,rfl⟩)) w hi).symm

theorem winner_pieces (h : ∀ z : ℝ, 0 < z → Complete P K J N z) (c : Center) :
    Pieces (bandBest P K J c) :=
  ((Pieces.const (c ∈ list P K J N)).both ((Pieces.const (0 < c.row 1 c.k)).both
    (wins_pieces (laws_finite P K J N) (centerLaw c)))).congr fun z hz =>
      (winner_iff (h z hz) hz).symm

theorem whole_winners (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hl : firstOddAtLeast K ≤ P) :
    ∃ S : Set Center, S.Finite ∧
      (∀ z : ℝ, 0 ≤ z → ∀ c, bandBest P K J c z → c ∈ S) ∧
      ∀ c, Pieces (bandBest P K J c) := by
  obtain ⟨N,hN⟩ := whole_axis hp hk hj hl
  refine ⟨_,list_finite P K J N,?_,winner_pieces (fun z hz => hN z hz.le)⟩
  rintro z hz c ⟨hi,hf,hb,he⟩
  obtain ⟨y,hy,_,hs⟩ := hN z hz
  exact hs ⟨hf,hi,hb,he.isGLB.unique hy⟩

end Patterns.Weighted.Ray
