import Patterns.DimerExpansion

/-! For an arbitrary nonnegative delay distribution the expected
delay is nondecreasing, so the free length grows by at most one per step. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def Free (s : ℕ) (X : Coeffs) :=
  ∃ B : Coeffs, (∀ i, 0 ≤ B i) ∧ X=B ⊛ parts unitPart s

def available (s : ℕ) (X : Coeffs) (n : ℕ) : ℝ :=
  (s:ℝ)*(unitPart ⊛ X) n/X n

variable {s p : ℕ} {X : Coeffs}

theorem tiles_free {Z : ℝ} (m : Model Z) (p c i : ℕ) : Free (c+i) (tiles m p c i) :=
  ⟨_,polynomial_nn m p i,expansion m p c i⟩

theorem Free.insert (hf : Free s X) (p : ℕ) : Free (s+1) (step p ⊛ X) := by
  obtain ⟨B,hb,rfl⟩ := hf
  refine ⟨capped p ⊛ B,convolve_nn (capped_kernel p).nn hb,?_⟩
  rw [step,Length.assoc,Length.swap unitPart,Length.assoc]
  rfl

theorem Free.nn (hf : Free s X) (n : ℕ) : 0 ≤ X n := by
  obtain ⟨B,hb,rfl⟩ := hf
  exact convolve_nn hb (free_nn s) n

theorem Free.monotone (hf : Free s X) (hs : 1 ≤ s) : Monotone X := by
  obtain ⟨B,hb,rfl⟩ := hf
  obtain _|s := s
  · omega
  rw [parts,Length.swap]
  apply monotone_nat_of_le_succ
  intro n
  rw [unit_step]
  exact le_add_of_nonneg_right (convolve_nn hb (free_nn s) n)

theorem moment_parts (s : ℕ) : moment (parts unitPart s)=
    (s:ℝ) • (parts unitPart s+unitPart ⊛ parts unitPart s) := by
  cases s with
  | zero =>
    funext n
    simp [moment,parts]
  | succ s =>
    rw [(power_rules _ _).1,moment_unit,Length.add_left,Length.assoc,Nat.cast_succ]
    rfl

theorem delay_moment (B : Coeffs) (s n : ℕ) :
    (moment B ⊛ parts unitPart s) n =
    ((n:ℝ)-s)*(B ⊛ parts unitPart s) n-(s:ℝ)*(unitPart ⊛ B ⊛ parts unitPart s) n := by
  have h := congrFun (moment_product B (parts unitPart s)) n
  rw [moment_parts,right_scale,Length.add_right,Length.swap B unitPart] at h
  simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  linarith only [h]

theorem Free.upper (hf : Free s X) {n : ℕ} (hn : 0 < X n) :
    available s X n ≤ (n:ℝ)-s := by
  obtain ⟨B,hb,rfl⟩ := hf
  have ht := convolve_nn (show ∀ i, 0 ≤ moment B i from
    fun i => mul_nonneg (Nat.cast_nonneg _) (hb _)) (free_nn s) n
  rw [delay_moment] at ht
  exact (div_le_iff₀ hn).mpr (sub_nonneg.mp ht)

theorem Free.growth (hf : Free s X) (hs : 1 ≤ s)
    {i j : ℕ} (hij : i ≤ j) (hi : 0 < X i) :
    available s X j ≤ available s X i+((j:ℝ)-i) := by
  have hj := hi.trans_le (hf.monotone hs hij)
  obtain ⟨B,hb,rfl⟩ := hf
  have hm : Precedes B (moment B) := by
    intro a b hab
    simp only [moment]
    linarith only [mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast hab)
      (mul_nonneg (hb a) (hb b))]
  have ht := hm.product (unit_kernel.factors s hs).reg i j hij
  rw [delay_moment,delay_moment] at ht
  unfold available
  field_simp
  linarith only [ht]

end Patterns.Weighted.Dimer
