import Patterns.DimerCone

/-! From the polarised integer inequalities to log-concavity
at every length, including the initial zero coefficients. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {p h l : ℕ} {us : List Grid.Corner} {X : Coeffs}

theorem monotone_kernel (hx : Monotone X) (hz : X 0=0)
    (ht : ∀ t, 1 ≤ t → X t*X (t+2) ≤ X (t+1)^2) : Kernel X := by
  have hn : ∀ i, 0 ≤ X i := fun i => hz ▸ hx (Nat.zero_le i)
  have ha : Precedes (advance X) X := by
    apply from_adjacent (X:=advance X) (fun i => hn (i+1)) hn hx
    intro i
    change X (i+2)*X i ≤ X (i+1)*X (i+1)
    cases i with
    | zero => rw [hz,mul_zero]; exact mul_nonneg (hn _) (hn _)
    | succ i => rw [mul_comm,← sq]; exact ht _ (by omega)
  refine ⟨hz,hn,?_⟩
  intro i j d hij
  rcases (hn i).eq_or_lt with he|he
  · rw [← he,zero_mul]; exact mul_nonneg (hn _) (hn _)
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have hh := ha (i+d) (j+d) (by omega)
    unfold advance at hh
    apply le_of_mul_le_mul_left _ (he.trans_le (hx (Nat.le_add_right i d)))
    linarith only [mul_le_mul_of_nonneg_left hh (hn i),
      mul_le_mul_of_nonneg_right ih (hn (i+d+1))]

def localMinor (t : ℕ) (X Y : Coeffs) : ℝ :=
  2*(X (t+1)*Y (t+1))-(X t*Y (t+2)+Y t*X (t+2))

theorem Cone.kernel (hx : Cone p h l us X) (hp : 3 ≤ p) (hl : 1 ≤ l)
    (ok : Grid.Good (Grid.turn h l) us) : Kernel X := by
  apply monotone_kernel (hx.free.monotone hl) (hx.free.zero hl)
  intro t ht
  have he := hx.polar hx (localMinor t)
    (by intros; unfold localMinor; ring)
    (by intros; simp only [localMinor,Pi.add_apply]; ring)
    (by intros; simp only [localMinor,Pi.smul_apply,smul_eq_mul]; ring)
    (by
      intro u hu v hv
      have hh : (0:ℝ) ≤ (Grid.turn h l u v p t:ℝ) := by exact_mod_cast ok u hu v hv p t hp ht
      simp only [localMinor,corner_eq _ _ _ hl]
      push_cast [Grid.turn] at hh
      exact hh)
  unfold localMinor at he
  linarith only [he]

end Patterns.Weighted.Dimer
