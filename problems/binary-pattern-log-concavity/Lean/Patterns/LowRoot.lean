import Patterns.SwitchLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! One strictly decreasing function governs the test for nonnegative targets.
The activity variable here has already been divided by the square of the
minimum extra length minus two. -/

noncomputable section
namespace Patterns.Weighted.Low
open Switch

def oddGap (j : ℕ) (t : ℝ) : ℝ := scale 1 j * (1 - ((j:ℝ)+1) * loss j t)

theorem oddGap_strict {j : ℕ} (hj : 1 ≤ j) {u v : ℝ} (hu : 0 ≤ u) (h : u < v) :
    oddGap j v < oddGap j u := by
  apply mul_lt_mul_of_pos_left _ (by unfold scale; positivity : 0 < scale 1 j)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (loss_strict j hj hu h) (by positivity)) _

private theorem pol_expand {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    pol t j ≤ pol 1 j * t^(j/2) := by
  have hp : 0 ≤ t := by linarith
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [pol]
    | k+2 =>
      rw [pol,pol,add_mul,one_mul]
      apply add_le_add
      · apply (ih (k+1) (by omega)).trans
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
          (pol_pos zero_le_one _).le
      · have h := mul_le_mul_of_nonneg_left (ih k (by omega)) hp
        rw [show (k+2)/2=k/2+1 by omega, pow_succ]
        exact h.trans_eq (by ring)

private theorem pol_continuous (j : ℕ) : Continuous (fun t => pol t j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [pol, continuous_const]
    | k+2 =>
      simp only [pol]
      exact (ih (k+1) (by omega)).add (continuous_id.mul (ih k (by omega)))

theorem loss_linear {j : ℕ} (ho : j % 2 = 1) {t : ℝ} (ht : 1 ≤ t) :
    t / pol 1 j ^ 2 ≤ loss j t := by
  have hp : 0 < t := by linarith
  unfold loss
  rw [div_le_div_iff₀ (sq_pos_of_pos (pol_pos zero_le_one _))
    (sq_pos_of_pos (pol_pos hp.le _))]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pol_pos hp.le j).le (pol_expand ht j) 2) hp.le).trans_eq
  rw [mul_pow, ← pow_mul, show j/2*2=j-1 by omega]
  have htj : t^j = t^(j-1)*t := by
    rw [← pow_succ, show j-1+1=j by omega]
  rw [htj]
  ring

private theorem continuous_oddGap (j : ℕ) (T : ℝ) :
    ContinuousOn (oddGap j) (Set.Icc 0 T) := by
  have h : ContinuousOn (loss j) (Set.Icc 0 T) :=
    (continuousOn_id.pow _).div ((pol_continuous j).continuousOn.pow _)
      (fun x hx => (sq_pos_of_pos (pol_pos hx.1 j)).ne')
  exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul h))

theorem oddGap_root {j : ℕ} (ho : j % 2 = 1) {η : ℝ} (he : 0 ≤ η) (hu : η < scale 1 j) :
    ∃! t : ℝ, 0 < t ∧ oddGap j t = η := by
  have hj : 1 ≤ j := by omega
  let T := 1 + pol 1 j ^ 2
  have hT : 1 ≤ T := le_add_of_nonneg_right (sq_nonneg _)
  have ha : η < oddGap j 0 := by
    simpa [oddGap,loss,zero_pow (by omega : j ≠ 0)] using hu
  have hs : 0 < (pol 1 j)^2 := sq_pos_of_pos (pol_pos zero_le_one _)
  have hb : oddGap j T ≤ η := by
    have hl : 1 ≤ loss j T :=
      ((le_div_iff₀ hs).mpr (by unfold T; linarith)).trans (loss_linear ho hT)
    have h1 : 1 ≤ ((j:ℝ)+1) * loss j T := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) hl
    exact (mul_nonpos_of_nonneg_of_nonpos (by unfold scale; positivity : 0 ≤ scale 1 j)
      (sub_nonpos.mpr h1)).trans he
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' (zero_le_one.trans hT)
    (continuous_oddGap j T) (show η ∈ Set.Icc _ _ from ⟨hb,ha.le⟩)
  have hp : 0 < t := ht.1.lt_of_ne (fun h => by rw [← h] at heq; exact ha.ne heq.symm)
  refine ⟨t,⟨hp,heq⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  rcases lt_trichotomy v t with h|h|h
  · exact False.elim ((oddGap_strict hj hv.le h).ne (heq.trans hv'.symm))
  · exact h
  · exact False.elim ((oddGap_strict hj hp.le h).ne (hv'.trans heq.symm))

theorem oddGap_le_iff {j : ℕ} (hj : 1 ≤ j) {t z η : ℝ} (ht : 0 < t)
    (h : oddGap j t = η) (hz : 0 ≤ z) :
    η ≤ oddGap j z ↔ z ≤ t := by
  rw [← h]
  constructor
  · exact fun h1 => le_of_not_gt (fun hg => (oddGap_strict hj ht.le hg).not_ge h1)
  · intro h1
    rcases h1.eq_or_lt with he|hl
    · rw [he]
    · exact (oddGap_strict hj hz hl).le

end Patterns.Weighted.Low
