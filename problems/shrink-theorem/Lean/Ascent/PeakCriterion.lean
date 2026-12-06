import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ascent

/-- Weighted global maxima occur arbitrarily far past every fixed power of the weight. -/
def HasLargePeaks (b : ℕ → ℝ) : Prop :=
  ∀ (R0 c : ℝ) (d N : ℕ), 0 ≤ c → ∃ (R m : ℕ),
    R0 ≤ (R : ℝ) ∧ 1 < R ∧ (N : ℝ) + c*(R : ℝ)^d ≤ (m : ℝ) ∧
      0 < b m ∧ ∀ i, b i * (R : ℝ)^i ≤ b m * (R : ℝ)^m

namespace PeakCriterion

/-- A row of a recurrence cannot vanish if at a weighted peak its first top-degree
    coefficient dominates all lower-degree coefficients to its left and all terms to its right. -/
theorem no_dominant_recurrence {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (peaks : HasLargePeaks b)
    {d N : ℕ} (f : Fin d → ℕ → ℝ) (j : Fin d) {K : ℝ} (hK : 0 < K)
    (dominant : ∀ n ≥ N, 0 < |f j n| ∧
      ∀ i, (if i < j then (n : ℝ) else 1) * |f i n| ≤ K * |f j n|) :
    ¬ ∀ n ≥ N, ∑ i, f i n * b (n+i) = 0 := by
  intro recurrence
  let C : ℝ := (d : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨R,m,hlarge,hR,hm,hmpos,hpeak⟩ :=
    peaks (C*K) (C*K) d (N+d) (mul_nonneg hC.le hK.le)
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast Nat.le_of_lt hR
  have hrpos : (0 : ℝ) < R := by linarith
  have hreserve : 0 ≤ C*K*(R:ℝ)^d := by positivity
  have hmd : N+d ≤ m := by
    exact_mod_cast (show ((N+d : ℕ) : ℝ) ≤ (m:ℝ) by linarith)
  let n := m-j.val
  have hjd := j.isLt
  have hnj : n+j.val = m := by dsimp [n]; omega
  have hn : N ≤ n := by omega
  have hnj' : (n:ℝ)+(j.val:ℝ) = (m:ℝ) := by exact_mod_cast hnj
  have hjd' : (j.val : ℝ) ≤ d := by exact_mod_cast hjd.le
  have hnlarge : C*K*(R:ℝ)^d ≤ (n:ℝ) := by push_cast at hm; linarith
  obtain ⟨hp, hf⟩ := dominant n hn
  have weights (i : Fin d) : b (n+i) * (R:ℝ)^i.val ≤ b m * (R:ℝ)^j.val := by
    apply (mul_le_mul_iff_right₀ (pow_pos hrpos n)).mp
    have hi := hpeak (n+i)
    have hpow : (R:ℝ)^m = (R:ℝ)^n * (R:ℝ)^j.val := by rw [← hnj,pow_add]
    rw [hpow,pow_add] at hi
    simpa [mul_assoc,mul_left_comm,mul_comm] using hi
  let term (i : Fin d) := f i n * b (n+i)
  have key (i : Fin d) (hne : i ≠ j) : C * |term i| ≤ |term j| := by
    have hi := hf i
    simp only [term,abs_mul,abs_of_nonneg (hb _),hnj]
    by_cases hij : i < j
    · rw [if_pos hij] at hi
      have hbi : b (n+i) ≤ b m * (R:ℝ)^d := calc
        _ ≤ b (n+i) * (R:ℝ)^i.val := le_mul_of_one_le_right (hb _) (one_le_pow₀ hr)
        _ ≤ b m * (R:ℝ)^j.val := weights i
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hjd.le) hmpos.le
      have hsmall : C * |f i n| * (R:ℝ)^d ≤ |f j n| := by
        apply (mul_le_mul_iff_right₀ hK).mp
        calc
          _ = (C*K*(R:ℝ)^d) * |f i n| := by ring
          _ ≤ (n:ℝ) * |f i n| := mul_le_mul_of_nonneg_right hnlarge (abs_nonneg _)
          _ ≤ _ := hi
      calc
        _ = (C * |f i n|) * b (n+i) := by ring
        _ ≤ (C * |f i n|) * (b m * (R:ℝ)^d) :=
          mul_le_mul_of_nonneg_left hbi (mul_nonneg hC.le (abs_nonneg _))
        _ = (C * |f i n| * (R:ℝ)^d) * b m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hmpos.le
    · rw [if_neg hij,one_mul] at hi
      have hji : j.val + 1 ≤ i.val := by
        have hh : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hne)
        exact hh
      have hbi : b (n+i) * (R:ℝ) ≤ b m := by
        apply (mul_le_mul_iff_left₀ (pow_pos hrpos j.val)).mp
        calc
          _ = b (n+i) * (R:ℝ)^(j.val+1) := by rw [pow_succ]; ring
          _ ≤ b (n+i) * (R:ℝ)^i.val :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hji) (hb _)
          _ ≤ _ := by simpa [mul_comm] using weights i
      have hsmall : C * |f i n| ≤ (R:ℝ) * |f j n| := calc
        _ ≤ C * (K * |f j n|) := mul_le_mul_of_nonneg_left hi hC.le
        _ = (C*K) * |f j n| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (abs_nonneg _)
      calc
        _ = (C * |f i n|) * b (n+i) := by ring
        _ ≤ ((R:ℝ) * |f j n|) * b (n+i) := mul_le_mul_of_nonneg_right hsmall (hb _)
        _ = |f j n| * (b (n+i) * (R:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbi (abs_nonneg _)
  let others := (Finset.univ : Finset (Fin d)).erase j
  have hsum : term j + ∑ i ∈ others, term i = 0 := by
    simpa [others,Finset.add_sum_erase _ _ (Finset.mem_univ j),term] using recurrence n hn
  have hjpos : 0 < |term j| := by simpa [term,abs_mul,hnj,abs_of_pos hmpos] using mul_pos hp hmpos
  have hcancel : |term j| ≤ ∑ i ∈ others, |term i| := calc
    _ = |∑ i ∈ others, term i| := by
      have he : term j = -(∑ i ∈ others, term i) := by linarith
      rw [he,abs_neg]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  have hbound : C * |term j| ≤ (others.card : ℝ) * |term j| := calc
    _ ≤ C * ∑ i ∈ others, |term i| := mul_le_mul_of_nonneg_left hcancel hC.le
    _ = ∑ i ∈ others, C * |term i| := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ others, |term j| := Finset.sum_le_sum fun i hi => key i (Finset.mem_erase.mp hi).1
    _ = _ := by simp
  have hcard : others.card ≤ d := by
    calc
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = d := by simp
  have hc' : (others.card : ℝ) < C := by dsimp [C]; exact_mod_cast Nat.lt_succ_of_le hcard
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hc' hjpos)) hbound

end PeakCriterion
end Ascent
