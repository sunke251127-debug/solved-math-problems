import Patterns.PathEval

/-! A comparison of weighted Cassini determinants on consecutive rows.
It applies to every decreasing log-concave test, before choosing the
binomial degree. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

/-- The form of log-concavity that permits zeros at the ends of the support. -/
def Ordered (f : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

def defect (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  w.value (r+1) f ^ 2 - w.value r f * w.value (r+2) f

def seed : ℝ := w.c^2 + (w.c-w.z)

theorem seed_nn (w : Law) : 0 ≤ w.seed := add_nonneg (sq_nonneg _) (sub_nonneg.mpr w.hzc)

theorem seed_le (w : Law) : w.seed ≤ 2-w.z := by
  unfold seed
  nlinarith only [w.hc,w.c_nn]

theorem drop_two (r : ℕ) (f : ℕ → ℝ) (hf : Ordered f) :
    w.z^2 * w.defect (r+1) (fun i => f (i+1)) ≤ w.defect (r+1+2) f := by
  let g := fun i => f (i+1)
  have h := w.value_minor (r+3) f g hf
  change w.z^2 * w.defect (r+1) g ≤ w.defect (r+1+2) f
  unfold defect
  rw [w.value_step (r+2) f, w.value_step (r+1) f, w.value_step r f]
  dsimp [g] at *
  rw [w.value_step (r+1) f, w.value_step r f] at h
  linear_combination h

private theorem even_seed (f : ℕ → ℝ) (hf : Ordered f) :
    w.c^2 * f 1 ^ 2 + (w.c-w.z)*f 1*f 2 ≤ w.defect 1 f := by
  simp only [defect, Nat.reduceAdd, value_one, value_step, value_two]
  linear_combination hf 1 2 (by decide)

private theorem odd_seed (w : Law) (f : ℕ → ℝ) (hf : Ordered f) (hn : ∀ i, 0 ≤ f i)
    (hd : Antitone f) :
    -(w.z*w.seed) * (f 1*f 2) ≤ w.defect 2 f := by
  have h := w.value_minor 2 f (fun i => f (i+1)) hf
  have h2 := mul_le_mul_of_nonneg_left (hf 1 2 (by decide)) (mul_nonneg w.hz w.c_nn)
  have h3 := mul_le_mul_of_nonneg_left (hd (by decide : 1 ≤ 2))
    (mul_nonneg (mul_nonneg w.hz (sub_nonneg.mpr (show w.z ≤ w.c from w.hzc))) (hn 2))
  simp only [defect, Nat.reduceAdd, value_step, value_two, value_one, seed] at h ⊢
  linear_combination h + h2 + h3

/-- The boundary correction is nonnegative when the distinguished edge is heavier. -/
theorem even_defect (h : ℕ) (f : ℕ → ℝ) (hf : Ordered f) :
    w.z^(2*h) * (w.c^2*f (h+1)^2 + (w.c-w.z)*f (h+1)*f (h+2)) ≤
      w.defect (2*h+1) f := by
  induction h generalizing f with
  | zero => simpa using w.even_seed f hf
  | succ h ih =>
    have h' := ih (fun i => f (i+1)) (fun i j hij => hf (i+1) (j+1) (by omega))
    rw [show 2*(h+1)+1=2*h+1+2 by omega]
    apply le_trans _ (w.drop_two (2*h) f hf)
    rw [show 2*(h+1)=2+2*h by omega, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem odd_defect (w : Law) (h : ℕ) (f : ℕ → ℝ) (hf : Ordered f) (hn : ∀ i, 0 ≤ f i)
    (hd : Antitone f) :
    -(w.z^(2*h+1)*w.seed) * (f (h+1)*f (h+2)) ≤ w.defect (2*h+2) f := by
  induction h generalizing f with
  | zero => simpa using w.odd_seed f hf hn hd
  | succ h ih =>
    have h' := ih (fun i => f (i+1)) (fun i j hij => hf (i+1) (j+1) (by omega))
      (fun i => hn _) (fun i j hij => hd (show i+1 ≤ j+1 by omega))
    rw [show 2*(h+1)+2=2*h+2+2 by omega]
    apply le_trans _ (w.drop_two (2*h+1) f hf)
    rw [show 2*(h+1)+1=2+(2*h+1) by omega, pow_add]
    convert mul_le_mul_of_nonneg_left h' (sq_nonneg w.z) using 1
    ring

end Law
end Patterns.EdgePath
