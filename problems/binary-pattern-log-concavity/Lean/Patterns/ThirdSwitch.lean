import Patterns.ThirdChecks
import Patterns.ScoreThreeLimit

/-!
# A unique switch beyond the failure threshold

At the failure threshold of a length the next gap is already
strictly smaller. A tie of neighbors therefore lies strictly
farther to the right. The lower powers and the sign of the fifth
coefficient determine whether such a tie exists.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis Joint Set

variable {d : Track} {x z y : ℝ} {i : ℕ}

theorem earlier (hd : d.base = true) (hi : i < d.start) (hz : 0 < z) :
    d.G z (i+1) < d.G z i := by
  have hl : 0 ≤ d.leading i := not_lt.mp fun h => hi.not_ge ((leading_neg hd i).mp h)
  exact (d.delta_sign hz i).1.mpr ((mul_nonneg hl (pow_nonneg hz.le 5)).trans_lt
    (sub_pos.mp (delta_rest hd (Nat.cast_nonneg i) hz.le)))

theorem delta_later (hd : d.base = true) (hx : 0 ≤ x) (hz : 0 < z)
    (h : d.delta x z ≤ 0) (hy : z < y) : d.delta x y < 0 := by
  have h' := sub_pos.mp (delta_scaled hd hx hz (sub_pos.mpr hy))
  rw [add_sub_cancel] at h'
  exact neg_of_mul_neg_left (h'.trans_le
    (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (hz.trans hy).le _))) (by positivity)

theorem delta_neg (hd : d.base = true) (hx : 0 ≤ x) (hl : d.leading x < 0) :
    ∃ z, 0 < z ∧ d.delta x z < 0 := by
  have hu : 0 < d.delta x 1 - d.leading x := by
    simpa using delta_rest hd hx zero_le_one
  let t := (d.delta x 1 - d.leading x)/(-d.leading x)
  have ht : 0 < t := div_pos hu (neg_pos.mpr hl)
  have he : d.delta x 1 + t*d.leading x = d.leading x := by
    unfold t
    field_simp [hl.ne]
    ring
  have hv := delta_upper hd hx ht.le
  rw [he] at hv
  exact ⟨_,by positivity,hv.trans_lt (mul_neg_of_neg_of_pos hl (by positivity))⟩

theorem switch_root (hd : d.base = true) (hi : d.start ≤ i) :
    ∃! z, 0 < z ∧ d.delta i z = 0 := by
  have hx : (0:ℝ) ≤ i := by positivity
  have ha : 0 < d.delta i 0 := by simpa using delta_rest hd hx (le_refl 0)
  obtain ⟨b,hb,hb'⟩ := delta_neg hd hx ((leading_neg hd _).mpr hi)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hb.le (d.delta_cont i).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hb'.le,ha.le⟩)
  have ht' : 0 < t := ht.1.lt_of_ne fun e => ha.ne' (by rwa [← e] at he)
  refine ⟨t,⟨ht',he⟩,?_⟩
  rintro z ⟨hz,h⟩
  exact le_antisymm (not_lt.mp fun hv => (delta_later hd hx ht' he.le hv).ne h)
    (not_lt.mp fun hv => (delta_later hd hx hz h.le hv).ne he)

/-- Index zero compares lengths ten and eleven or thirty and thirty-one. -/
def switch (hd : d.base = true) (i : ℕ) : ℝ :=
  (switch_root hd (Nat.le_add_right d.start i)).exists.choose

theorem switch_spec (hd : d.base = true) (i : ℕ) :
    0 < switch hd i ∧ d.delta ↑(d.start+i) (switch hd i) = 0 :=
  (switch_root hd (Nat.le_add_right d.start i)).exists.choose_spec

theorem switch_sign (hd : d.base = true) (hz : 0 < z) (i : ℕ) :
    (0 < d.delta ↑(d.start+i) z ↔ z < switch hd i) ∧
    (d.delta ↑(d.start+i) z = 0 ↔ z = switch hd i) ∧
    (d.delta ↑(d.start+i) z < 0 ↔ switch hd i < z) := by
  obtain ⟨ht,he⟩ := switch_spec hd i
  rcases lt_trichotomy z (switch hd i) with h|h|h
  · have hp : 0 < d.delta ↑(d.start+i) z :=
      lt_of_not_ge fun hn => (delta_later hd (by positivity) hz hn h).ne he
    exact ⟨iff_of_true hp h,iff_of_false hp.ne' h.ne,iff_of_false hp.not_gt h.not_gt⟩
  · rw [h,he]
    simp
  have hn := delta_later hd (by positivity) ht he.le h
  exact ⟨iff_of_false hn.not_gt h.not_gt,iff_of_false hn.ne h.ne',iff_of_true hn h⟩

theorem switch_order (hd : d.base = true) (hz : 0 < z) (i : ℕ) :
    (d.G z (d.start+i+1) < d.G z (d.start+i) ↔ z < switch hd i) ∧
    (d.G z (d.start+i+1) = d.G z (d.start+i) ↔ z = switch hd i) ∧
    (d.G z (d.start+i) < d.G z (d.start+i+1) ↔ switch hd i < z) := by
  obtain ⟨h₁,h₂,h₃⟩ := d.delta_sign hz (d.start+i)
  rw [h₁,h₂,h₃]
  exact switch_sign hd hz i

theorem cut_lt_switch (hd : d.base = true) (i : ℕ) :
    cut hd (d.start+i) < switch hd i := by
  have hh := cut_contact hd (Or.inr rfl) (d.start+i)
  have hz := (cut_spec hd (Or.inr rfl) (d.start+i)).1
  have hf := step_failure hd (Or.inr rfl) hz.le (Or.inl hh)
  apply (switch_order hd hz i).1.mp
  rw [← (d.word_placed _).gap_eq hz.le,← (d.word_placed _).gap_eq hz.le]
  exact hf.2.2.trans_eq hh.2.2.symm

theorem cut_gt_one (hd : d.base = true) (i : ℕ) : 1 < cut hd i := by
  have h := cut_contact hd (Or.inr rfl) i
  exact (forced d.param_pos (by decide : 1 ≤ 3) (cut_spec hd (Or.inr rfl) i).1.le
    h.1 h.2.1 rfl h.2.2.le).2.1

theorem switch_decreases (hd : d.base = true) : StrictAnti (switch hd) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  obtain ⟨ht,he⟩ := switch_spec hd i
  have hz := (cut_gt_one hd (d.start+i)).trans (cut_lt_switch hd i)
  have h := delta_move hd (Nat.cast_nonneg (d.start+i)) hz.le
  rw [he,zero_mul,sub_zero] at h
  apply (switch_sign hd ht (i+1)).2.2.mp
  rw [← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one]
  exact neg_of_mul_pos_left h ((leading_neg hd _).mpr (Nat.le_add_right _ _)).le

end Patterns.Weighted.ScoreThree.Track
