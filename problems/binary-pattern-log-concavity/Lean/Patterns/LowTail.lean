import Patterns.LowSlope
import Patterns.LowRoot

/-! The Cassini allowance decreases fast enough from the fifteenth odd
index. Apply the ordered-row estimate directly to a pair of neighbors. -/

noncomputable section
namespace Patterns.Weighted.Low
open Conv Length Avoid Switch
local infixr:67 " ⊛ " => convolve

theorem loss_two {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 9/2) (i : ℕ) :
    loss (i+2) z ≤ (9/11)^2 * loss i z := by
  have hs : pol z i ≤ pol z (i+1) := by
    cases i with
    | zero => simp [pol]
    | succ i =>
      rw [pol]
      exact le_add_of_nonneg_right (mul_nonneg hz (pol_pos hz i).le)
  have ht : z * pol z i ≤ (9/11) * pol z (i+2) := by
    rw [pol]
    linarith only [hs, mul_le_mul_of_nonneg_right hu (pol_pos hz i).le]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg hz (pol_pos hz i).le) ht 2) (pow_nonneg hz i)
  rw [loss, loss, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (pol_pos hz _))
    (sq_pos_of_pos (pol_pos hz _)),pow_add]
  linarith only [h]

set_option maxHeartbeats 1800000 in
theorem tail_loss (j : ℕ) (hj : 15 ≤ j) (ho : j%2 = 1) :
    8*((j:ℝ)+2)*loss j (9/2) < 1 ∧
    8*((j:ℝ)+2)*(2*j+3)*loss j (9/4) < 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases he : j = 15
    · subst j
      norm_num [loss,pol]
    obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
    obtain ⟨a,b⟩ := ih i (by omega) (by omega) (by omega)
    have hi : (15:ℝ) ≤ i := by exact_mod_cast (show 15 ≤ i by omega)
    have hs : 8*((i:ℝ)+4)*(9/11)^2 ≤ 8*(i+2) := by linarith
    have ht : 8*((i:ℝ)+4)*(2*i+7)*(9/11)^2 ≤ 8*(i+2)*(2*i+3) := by nlinarith
    have la := loss_two (by norm_num) (by norm_num : (9:ℝ)/2 ≤ 9/2) i
    have lb := loss_two (by norm_num) (by norm_num : (9:ℝ)/4 ≤ 9/2) i
    push_cast
    have hp : 0 ≤ loss i (9/2) := by unfold loss; positivity
    have hq : 0 ≤ loss i (9/4) := by unfold loss; positivity
    constructor
    · linarith only [a,mul_le_mul_of_nonneg_right hs hp,
        mul_le_mul_of_nonneg_left la (by positivity : 0 ≤ 8*((i:ℝ)+4))]
    · linarith only [b,mul_le_mul_of_nonneg_right ht hq,
        mul_le_mul_of_nonneg_left lb (by positivity : 0 ≤ 8*((i:ℝ)+4)*(2*i+7))]

private theorem allowance {k j : ℕ} (hk : k ≤ j+1) (hj : 15 ≤ j) (ho : j%2 = 1)
    {c B e : ℝ} (hb : B ≤ 2*(k:ℝ)+1)
    (he : (c = 1/2 ∧ e = loss j (9/2)) ∨ (c = 1/4 ∧ e = loss j (9/4))) :
    8*((k:ℝ)+1)*B*e < 8*(k+1)*c-B := by
  obtain ⟨a,b⟩ := tail_loss j hj ho
  have h1 : (k:ℝ) ≤ j+1 := by exact_mod_cast hk
  have h2 : (k:ℝ)+1 ≤ j+2 := by linarith
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : 0 ≤ loss j (9/2) := by unfold loss; positivity
    have v : 8*((k:ℝ)+1)*loss j (9/2) < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith only [h2]) h) a
    linarith only [hb, mul_lt_mul_of_pos_right v (by positivity : 0 < 2*(k:ℝ)+1),
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity : 0 ≤ 8*((k:ℝ)+1)) h)]
  · have h : 0 ≤ loss j (9/4) := by unfold loss; positivity
    have q : 8*((k:ℝ)+1)*B ≤ 8*((j:ℝ)+2)*(2*j+3) :=
      (mul_le_mul_of_nonneg_left (by linarith : B ≤ 2*(j:ℝ)+3)
        (by positivity : 0 ≤ 8*((k:ℝ)+1))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right q h) b).trans_le (by linarith)

variable {X Y Z : Coeffs} {k j n : ℕ} {c B M : ℝ}

/-- Given ordered neighbors and the Cassini error bound, the diagonal gap is
strictly above one eighth. No division by the two neighboring entries. -/
theorem Growth.tail (h : Growth c B X)
    (hX : Kernel X) (hY : ∀ i, 0 ≤ Y i) (hZ : ∀ i, 0 ≤ Z i)
    (hy : Precedes Y X) (hz : Precedes X Z) (hn : 1 ≤ n)
    (hp : 0 < X n) (hi : X n ≤ X (n+1)) (hm : 0 < M)
    (hj : 15 ≤ j) (ho : j%2 = 1) (hk : k ≤ j+1)
    (hc : c ≤ B) (hb : B ≤ 2*(k:ℝ)+1)
    (hd : (c = 1/2 ∧ Y n*Z n ≤ (1+loss j (9/2))*M^2) ∨
          (c = 1/4 ∧ Y n*Z n ≤ (1+loss j (9/4))*M^2)) :
    1/8 < ((k:ℝ)+1) * (1 - (Y (n+1)-Y n)*(unitPart ⊛ Z) n / M^2) := by
  obtain ⟨e,he,hc',he',hu⟩ : ∃ e : ℝ, 0 ≤ e ∧ 0 < c ∧
      ((c = 1/2 ∧ e = loss j (9/2)) ∨ (c = 1/4 ∧ e = loss j (9/4))) ∧
      Y n*Z n ≤ (1+e)*M^2 := by
    rcases hd with ⟨rfl,h1⟩|⟨rfl,h1⟩
    · exact ⟨_,by unfold loss; positivity,by norm_num,Or.inl ⟨rfl,rfl⟩,h1⟩
    · exact ⟨_,by unfold loss; positivity,by norm_num,Or.inr ⟨rfl,rfl⟩,h1⟩
  have bp := hc'.trans_le hc
  have a := allowance hk hj ho hb he'
  have g := (h.neighbors hc'.le bp.le hX hY hZ hy hz hn hp hi).trans
    (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc))
  have q : B * ((Y (n+1)-Y n) * (unitPart ⊛ Z) n) ≤
      (B-c+B*e)*M^2 := g.trans (by
        linarith only [mul_nonneg (mul_nonneg hc'.le he) (sq_nonneg M)])
  rw [mul_sub, mul_one, ← mul_div_assoc, lt_sub_comm, div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ bp.le
  linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (k:ℝ)+1),
    mul_lt_mul_of_pos_right a (sq_pos_of_pos hm)]

end Patterns.Weighted.Low
