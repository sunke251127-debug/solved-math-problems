import Patterns.PathTotal

/-! Lower bounds from the two leftmost terms of an odd path row. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable (w : Law)

def loss (h : ℕ) : ℝ := w.z^(2*h+1)*w.seed

theorem loss_nn (h : ℕ) : 0 ≤ w.loss h := mul_nonneg (pow_nonneg w.hz _) w.seed_nn

theorem loss_le (h : ℕ) : w.loss h ≤ (w.z^h)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left w.seed_le w.hz
  have h₂ : w.z*w.seed ≤ 1 := by nlinarith only [h₁,sq_nonneg (1-w.z)]
  rw [loss, pow_succ, mul_comm 2 h, pow_mul, mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _) h₂

theorem first_odd {relaxed : Bool} (w : Law relaxed) (h : ℕ) :
    w.tile (2*h+3) (h+2) = w.z^h*(((h:ℝ)+1)*w.c+w.z) := by
  rw [tile, plain, plain]
  have h₁ : T (2*h+1) (h+1) = h+1 := by
    rw [T, if_pos (by omega), show 2*h+1-(h+1)=h+1-1 by omega,
      Nat.choose_symm (by omega : 1 ≤ h+1), Nat.choose_one_right]
  have h₂ : T (2*h+1+1) (h+1) = 1 := by
    simp [T, show h+1 ≤ 2*h+1+1 by omega, show 2*h+1+1-(h+1)=h+1 by omega]
  rw [h₁,h₂,show 2*h+1+1-(h+1)=h+1 by omega, show 2*h+1-(h+1)=h by omega,pow_succ]
  push_cast
  ring

theorem second_odd (h : ℕ) :
    ((h+3).choose 3:ℝ)*w.z^h ≤ w.tile (2*h+3) (h+3) := by
  have hc : T (2*h+3) (h+3) = (h+3).choose 3 := by
    rw [T, if_pos (by omega),
      show 2*h+3-(h+3)=h+3-3 by omega, Nat.choose_symm (by omega : 3 ≤ h+3)]
  have hp : w.plain (2*h+3) (h+3) = ((h+3).choose 3:ℝ)*w.z^h := by
    rw [plain, hc, show 2*h+3-(h+3)=h by omega]
  rw [← hp, w.plain_step (2*h+1) (h+2), tile]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right w.hzc (w.plain_nn _ _))

private theorem first_general (h : ℕ) :
    (((h:ℝ)+2)^2-1)*w.loss h ≤ w.tile (2*h+3) (h+2)^2 := by
  have he : (((h:ℝ)+2)^2-1)*w.z*w.seed ≤ (((h:ℝ)+1)*w.c+w.z)^2 := by
    have hc := mul_nonneg (mul_nonneg (mul_nonneg
      (show 0 ≤ ((h:ℝ)+2)^2-1 by nlinarith [Nat.cast_nonneg (α:=ℝ) h]) w.hz)
      w.c_nn) (sub_nonneg.mpr w.hc)
    unfold seed
    nlinarith only [hc,sq_nonneg (((h:ℝ)+1)*w.c-((h:ℝ)+2)*w.z)]
  rw [loss, first_odd, pow_succ w.z (2*h), mul_comm 2 h, pow_mul, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (w.z^h))]

private theorem first_plain (h : ℕ) (hc : w.c=w.z) :
    ((h:ℝ)+2)^2*w.loss h ≤ w.tile (2*h+3) (h+2)^2 := by
  rw [loss, seed, first_odd, hc, pow_succ w.z (2*h)]
  have hv := mul_nonneg (mul_nonneg (sq_nonneg ((h:ℝ)+2)) (pow_nonneg w.hz (2*h)))
    (mul_nonneg (sq_nonneg w.z) (sub_nonneg.mpr w.z_le))
  rw [mul_comm 2 h, pow_mul] at hv ⊢
  nlinarith only [hv]

theorem odd_square (h s : ℕ) (hk : s ≤ 2*h+4) (hd : w.c=w.z ∨ s ≤ 2*h+2) :
    (s:ℝ)*w.loss h ≤ w.tile (2*h+3) (h+2)^2 := by
  rcases hd with he | hs
  · apply le_trans _ (w.first_plain h he)
    apply mul_le_mul_of_nonneg_right _ (w.loss_nn h)
    have h₁ : (s:ℝ) ≤ 2*h+4 := by exact_mod_cast hk
    nlinarith [Nat.cast_nonneg (α:=ℝ) h]
  · apply le_trans _ (w.first_general h)
    apply mul_le_mul_of_nonneg_right _ (w.loss_nn h)
    have h₁ : (s:ℝ) ≤ 2*h+2 := by exact_mod_cast hs
    nlinarith [Nat.cast_nonneg (α:=ℝ) h]

private theorem bin_lower (h : ℕ) (hh : 1 ≤ h) :
    (h+1)^2 ≤ (h+3).choose 3 := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have h₂ := Nat.choose_succ_right_eq (h+3) 1
    rw [Nat.choose_one_right, show h+3-1=h+2 by omega] at h₂
    rw [show h+1+3=h+3+1 by omega, Nat.choose_succ_succ']
    nlinarith only [h₂, ih, Nat.zero_le h, Nat.zero_le (h^2)]

private theorem multiply_terms {u v g d a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (h₁ : g^2*d ≤ u^2) (h₂ : a^2*d ≤ v^2)
    (h₃ : b ≤ g*a) : b*d ≤ u*v := by
  apply le_trans (mul_le_mul_of_nonneg_right h₃ hd)
  have hmul := mul_le_mul h₁ h₂ (mul_nonneg (sq_nonneg a) hd) (sq_nonneg u)
  have hp : (g*a*d)^2 ≤ (u*v)^2 := by nlinarith only [hmul]
  exact le_of_sq_le_sq hp (mul_nonneg hu hv)

theorem odd_cross (h s : ℕ) (hh : 1 ≤ h) (hk : s ≤ 2*h+4)
    (hd : w.c=w.z ∨ s ≤ 2*h+2) :
    (s:ℝ)*(h+1:ℝ)*w.loss h ≤ w.tile (2*h+3) (h+2)*w.tile (2*h+3) (h+3) := by
  let B : ℝ := (h+3).choose 3
  have hb : ((h:ℝ)+1)^2 ≤ B := by unfold B; exact_mod_cast bin_lower h hh
  have hn : 0 ≤ B := Nat.cast_nonneg _
  have h₂ : B^2*w.loss h ≤ w.tile (2*h+3) (h+3)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (w.loss_le h) (sq_nonneg B))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hn (pow_nonneg w.hz _)) (w.second_odd h) _
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  rcases hd with he | hs
  · apply multiply_terms (w.tile_nn _ _) (w.tile_nn _ _) (w.loss_nn h)
      (w.first_plain h he) h₂
    have hh₂ : 2*((h:ℝ)+1) ≤ B := by nlinarith only [hb,hh']
    have hh₃ : (s:ℝ) ≤ 2*h+4 := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_left hh₂ (show 0 ≤ (h:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_right hh₃ (show 0 ≤ (h:ℝ)+1 by positivity)]
  · have h₁ : (2:ℝ)^2*w.loss h ≤ w.tile (2*h+3) (h+2)^2 := by
      apply le_trans _ (w.first_general h)
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hh']) (w.loss_nn h)
    apply multiply_terms (w.tile_nn _ _) (w.tile_nn _ _) (w.loss_nn h) h₁ h₂
    have hh₃ : (s:ℝ) ≤ 2*h+2 := by exact_mod_cast hs
    nlinarith only [hb,mul_le_mul_of_nonneg_right hh₃ (show 0 ≤ (h:ℝ)+1 by positivity)]

private theorem bin_large (h : ℕ) (hh : 3 ≤ h) :
    (h+2)*(h+1) ≤ (h+3).choose 3 := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have h₂ := Nat.choose_succ_right_eq (h+3) 1
    rw [Nat.choose_one_right, show h+3-1=h+2 by omega] at h₂
    rw [show h+1+3=h+3+1 by omega, Nat.choose_succ_succ']
    nlinarith only [h₂, ih, hh]

/-- The first two weights absorb an extra factor s/4 once the path
has at least nine vertices. -/
theorem odd_amplified (h s : ℕ) (hh : 3 ≤ h) (hk : s ≤ 2*h+4)
    (hd : w.c=w.z ∨ s ≤ 2*h+2) :
    (s:ℝ)*(s*w.loss h/4) ≤ w.tile (2*h+3) (h+2)^2 ∧
    (s:ℝ)*((h:ℝ)+1)*(s*w.loss h/4) ≤
      w.tile (2*h+3) (h+2)*w.tile (2*h+3) (h+3) := by
  have ht : ((s:ℝ)/2)^2*w.loss h ≤ w.tile (2*h+3) (h+2)^2 := by
    rcases hd with he | hs
    · apply le_trans _ (w.first_plain h he)
      apply mul_le_mul_of_nonneg_right _ (w.loss_nn h)
      have ha : (s:ℝ) ≤ 2*h+4 := by exact_mod_cast hk
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · apply le_trans _ (w.first_general h)
      apply mul_le_mul_of_nonneg_right _ (w.loss_nn h)
      have ha : (s:ℝ) ≤ 2*h+2 := by exact_mod_cast hs
      have hb := pow_le_pow_left₀ (show (0:ℝ) ≤ s/2 by positivity)
        (show (s:ℝ)/2 ≤ h+1 by linarith) 2
      nlinarith only [hb,Nat.cast_nonneg (α:=ℝ) h]
  let B : ℝ := (h+3).choose 3
  have hb : ((h:ℝ)+2)*(h+1) ≤ B := by unfold B; exact_mod_cast bin_large h hh
  have hn : 0 ≤ B := Nat.cast_nonneg _
  have hv : B^2*w.loss h ≤ w.tile (2*h+3) (h+3)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (w.loss_le h) (sq_nonneg B))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hn (pow_nonneg w.hz _)) (w.second_odd h) _
  refine ⟨by linarith only [ht],?_⟩
  rw [show (s:ℝ)*((h:ℝ)+1)*(s*w.loss h/4)=
    (s/2*(s/2*((h:ℝ)+1)))*w.loss h by ring]
  apply multiply_terms (w.tile_nn _ _) (w.tile_nn _ _) (w.loss_nn h) ht hv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : (s:ℝ) ≤ 2*h+4 := by exact_mod_cast hk
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hb

end Law
end Patterns.EdgePath
