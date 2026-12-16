import Patterns.PathSlack
import Patterns.PathOddWeights

/-! The odd-row slack estimate, uniformly over the word length. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable (w : Law)

private theorem couple {X C a b u v d e s l : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hupper : X ≤ C*a) (htwo : u*a + v*b ≤ X)
    (havoid : C*a-X ≤ (C-u)*l*(a-b)) (hstep : e*(a-b) = s*b)
    (h₁ : s*d ≤ u^2) (h₂ : s*l*d*(C-u) ≤ C*(u*v)) :
    d*C^2*(e+s)*a^2 ≤ X^2*(C^2+e*d) := by
  have hi : e*(C*a-X) ≤ s*b*(C-u)*l := by
    calc
      _ ≤ e*((C-u)*l*(a-b)) := mul_le_mul_of_nonneg_left havoid he
      _ = e*(a-b)*(C-u)*l := by ring
      _ = _ := by rw [hstep]
  have hj : X^2 ≥ s*d*a^2 + 2*u*v*a*b := by
    have hs := pow_le_pow_left₀ (add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)) htwo 2
    nlinarith only [hs,mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),sq_nonneg (v*b)]
  have hk : e*d*(C*a-X)*(C*a+X) ≤ 2*C^2*u*v*a*b := by
    calc
      _ ≤ e*d*(C*a-X)*(2*C*a) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg he hd) (sub_nonneg.mpr hupper))
        linarith only [hupper]
      _ = e*(C*a-X)*(2*d*C*a) := by ring
      _ ≤ s*b*(C-u)*l*(2*d*C*a) :=
        mul_le_mul_of_nonneg_right hi (by positivity)
      _ = s*l*d*(C-u)*(2*C*a*b) := by ring
      _ ≤ C*(u*v)*(2*C*a*b) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by ring
  nlinarith only [hk,mul_le_mul_of_nonneg_left hj (sq_nonneg C)]

private theorem step_test {n m s e : ℕ} (hn : n=m+s+e) (he : 1 ≤ e) :
    (e:ℝ)*(test n s m - test n s (m+1)) = s*test n s (m+1) := by
  have hh := Nat.choose_mul_succ_eq (n-(m+1)) s
  rw [show n-(m+1)+1=n-m by omega, show n-m-s=e by omega,
    show n-m=s+e by omega] at hh
  have hr : ((n-(m+1)).choose s:ℝ) * ((s:ℝ)+e) = ((n-m).choose s:ℝ)*e := by
    rw [show n-m=s+e by omega]
    exact_mod_cast hh
  unfold test
  linarith only [hr]

private theorem step_prev {n m s e : ℕ} (hn : n=m+1+s+e) :
    (e:ℝ)*test n s m ≤ ((e:ℝ)+s)*test n s (m+1) := by
  have h := step_test (n:=n) (m:=m) (s:=s) (e:=e+1) (by omega) (by omega)
  push_cast at h
  linarith only [h,test_anti n s (show m ≤ m+1 by omega)]

private theorem scaled_cross (h s : ℕ) (hk : s ≤ 2*h+4)
    (hd : w.c=w.z ∨ s ≤ 2*h+2) :
    (s:ℝ)*(h+1:ℝ)*w.loss h*(w.total (2*h+3)-w.tile (2*h+3) (h+2)) ≤
      w.total (2*h+3)*(w.tile (2*h+3) (h+2)*w.tile (2*h+3) (h+3)) := by
  have h₀ := w.tile_le_total (2*h+3) (h+2) (by omega)
  by_cases hh : h=0
  · have hs := w.odd_square h s hk hd
    subst h
    simp only [Nat.mul_zero, Nat.cast_zero, zero_add, mul_one,
      tile_last] at hs h₀ ⊢
    have ht : w.total 3-w.tile 3 2=1 := by
      rw [w.total_step 0, total_two, total_one, w.first_odd 0]
      simp
    rw [ht, mul_one]
    nlinarith only [hs, mul_le_mul_of_nonneg_right h₀ (w.tile_nn 3 2)]
  · have h₁ := w.odd_cross h s (by omega) hk hd
    have h₂ := mul_nonneg (w.tile_nn (2*h+3) (h+2)) (w.tile_nn (2*h+3) (h+3))
    exact (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₀)).trans
      (by nlinarith only [mul_nonneg h₂ (w.tile_nn (2*h+3) (h+2))])

private theorem slack_from_weights (n h s e : ℕ) (hs : 1 ≤ s)
    (hn : n=h+2+s+e) (he : 1 ≤ e) (hN : 2*h+3 ≤ n)
    (q : ℝ) (hq : 0 ≤ q)
    (hw₁ : (s:ℝ)*q ≤ w.tile (2*h+3) (h+2)^2)
    (hw₂ : (s:ℝ)*(h+1:ℝ)*q*(w.total (2*h+3)-w.tile (2*h+3) (h+2)) ≤
      w.total (2*h+3)*(w.tile (2*h+3) (h+2)*w.tile (2*h+3) (h+3))) :
    q*w.total (2*h+3)^2*e*(test n s (h+1)*test n s (h+2)) ≤
      w.entry n (2*h+3) s ^ 2 * (w.total (2*h+3)^2+(e:ℝ)*q) := by
  have hw := couple (X:=w.entry n (2*h+3) s) (w.total_pos (2*h+3)).le
    (test_nn n s (h+2)) (test_nn n s (h+3)) (w.tile_nn (2*h+3) (h+2))
    (w.tile_nn (2*h+3) (h+3)) hq (Nat.cast_nonneg e)
    (w.upper _ _ (by omega) (by omega) _ (test_anti n s))
    (w.two_terms h _ (test_nn n s)) (w.union_avoid n h s hs hN)
    (step_test hn he) hw₁ hw₂
  apply le_trans _ hw
  have hp := step_prev (n:=n) (m:=h+1) (e:=e) (s:=s) (by omega)
  nlinarith only [mul_le_mul_of_nonneg_left hp
    (mul_nonneg (mul_nonneg hq (sq_nonneg (w.total (2*h+3)))) (test_nn n s (h+2)))]

theorem odd_slack (n h s e : ℕ) (hs : 1 ≤ s) (hk : s ≤ 2*h+4)
    (hd : w.c=w.z ∨ s ≤ 2*h+2) (hn : n=h+2+s+e) (he : 1 ≤ e) (hN : 2*h+3 ≤ n) :
    w.loss h*w.total (2*h+3)^2*e*(test n s (h+1)*test n s (h+2)) ≤
      w.entry n (2*h+3) s ^ 2 * (w.total (2*h+3)^2+(e:ℝ)*w.loss h) := by
  exact w.slack_from_weights n h s e hs hn he hN _ (w.loss_nn h)
    (w.odd_square h s hk hd) (w.scaled_cross h s hk hd)

/-- Retain all but four units of the Newton correction on a long odd row. -/
theorem odd_slack_large (n h s e : ℕ) (hs : 1 ≤ s) (hk : s ≤ 2*h+4)
    (hd : w.c=w.z ∨ s ≤ 2*h+2) (hn : n=h+2+s+e) (he : 1 ≤ e)
    (hN : 2*h+3 ≤ n) (hh : 3 ≤ h) :
    (s:ℝ)*w.loss h*w.total (2*h+3)^2*e*(test n s (h+1)*test n s (h+2)) ≤
      w.entry n (2*h+3) s ^ 2 * (4*w.total (2*h+3)^2+(e:ℝ)*s*w.loss h) := by
  obtain ⟨ha,hb⟩ := w.odd_amplified h s hh hk hd
  have ht := w.tile_le_total (2*h+3) (h+2) (by omega)
  have hu := w.slack_from_weights n h s e hs hn he hN _
    (div_nonneg (mul_nonneg (Nat.cast_nonneg s) (w.loss_nn h)) (by norm_num)) ha
    ((mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)).trans
      (by nlinarith only [mul_nonneg (mul_nonneg (w.tile_nn (2*h+3) (h+2))
        (w.tile_nn (2*h+3) (h+3))) (w.tile_nn (2*h+3) (h+2))]))
  linarith only [hu]

end Law
end Patterns.EdgePath
