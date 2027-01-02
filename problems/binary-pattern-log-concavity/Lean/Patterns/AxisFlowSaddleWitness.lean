import Patterns.AxisFlowSaddleRange

/-!
# A single canonical circle for a possible third interval

For large actual width, the test uses a unique
radius and at most two choices of sign. Small
starting widths retain the alternative with
a small actual width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand AxisPressure LocalAxis

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

theorem Tight.saddle (h : Tight P K z c) (hp : 1 ≤ P) (hk : 278 ≤ K)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) :
    ∃ x, ∃ H : SaddlePoint c z x, H.range ∧ H.exception := by
  have hl := h.below hp hk ha
  have hs : 2 ≤ c.k := (by norm_num : 2 ≤ 278).trans h.1.2.1
  rcases h.2 with ⟨hu,hf,_⟩|⟨hu,hf,_⟩
  · obtain ⟨x,H,hr⟩ := saddle_range hp hk hu h.1 hl
    have he := (H.panel .before).bound_lower hu hs H.weight (saddle_scale_pos c) H.signs.1.le
    exact ⟨x,H,hr,.inl ⟨hf.1,hf.2.1.trans_eq (H.score_eq hu.rows.2.1).symm,
      he.trans_lt hf.2.2.1⟩⟩
  obtain ⟨x,H,hr⟩ := saddle_range hp hk hu h.1 hl
  have he := (H.panel .after).bound_upper hu hs H.weight (saddle_scale_pos c) H.signs.2.le
  refine ⟨x,H,hr,.inr ⟨?_,?_,hf.2.1.trans_le he⟩⟩
  · rw [H.score_eq hu.rows.2.1]
    exact hf.1
  rw [H.score_eq hu.rows.2.1]
  exact hf.2.2.2

theorem saddle_witness (hp : 1 ≤ P) (hh : High P K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ d ∈ valid P K, ∃ z < d, 0 < firstCoeff P (firstOddAtLeast K) z ∧
      ∃ c : Center, (c.p < 55 ∧ (Point P K .left z c ∨ Point P K .right z c)) ∨
        (c.fits P K ∧ ∃ x, ∃ H : SaddlePoint c z x, H.range ∧ H.exception) := by
  obtain ⟨d,hd,z,hzd,hz,c,h|h⟩ := tight hp hh hn
  · exact ⟨d,hd,z,hzd,hz,c,.inl h⟩
  have hc : c.fits P K := h.2.elim (fun e => e.1.2.2.1.1) (fun e => e.1.2.2.1.1)
  exact ⟨d,hd,z,hzd,hz,c,.inr ⟨hc,h.saddle hp hh.1 hz.le⟩⟩

theorem saddle_wide (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ H : SaddlePoint c z x, H.range ∧ H.exception := by
  obtain ⟨_,_,z,_,_,c,h|⟨hc,x,H,he⟩⟩ := saddle_witness (by omega : 1 ≤ P) ⟨hk,Or.inl hp⟩ hn
  · have hw : P ≤ c.p := h.2.elim (fun e => e.2.2.1.1.1) (fun e => e.2.2.1.1.1)
    exact (h.1.not_ge (hp.trans hw)).elim
  exact ⟨c,hc,z,x,H,he⟩

end Patterns.Weighted.AxisFlow
