import Patterns.ConvDecompose

/-! Positive tests of products of the two rows. Applying the one-variable
extension twice proves the inequality for arbitrary balanced inputs. -/

noncomputable section
namespace Patterns.Conv
open Finset

def Valid (t c : ℝ) (Q : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃s a⦄, Profile s c a → ∀ f, (∀ i, 0 ≤ f i) → ∀ n, 0 ≤ slack s t c (paired a) Q f n

namespace Valid
variable {s t c : ℝ} {a : ℕ → ℝ} {x Q : ℕ → ℕ → ℝ}
variable (v : Valid t c Q) (p : Profile s c a) (u : Balanced x)
include v p u

theorem extend (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ slack s t c (weight a x) Q f n := by
  induction n generalizing s a x f with
  | zero =>
    rw [slack_weight_zero]
    exact v p _ (fun i => mul_nonneg (hf i) (u.nn 0 _)) _
  | succ n ih =>
    rw [slack_peel s t c a f u]
    exact add_nonneg (v p _ (fun i => mul_nonneg (hf i) (u.nn 0 _)) _)
      (ih p.tail u.peeled _ (fun i => hf _))

theorem layer_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n l : ℕ) (hl : l ≤ n) :
    slack (s+l) t c (paired (fun i => a (i+l))) Q
      (fun d => f (d+2*l) * layer x l d) (n-l) ≤ slack s t c (weight a x) Q f n := by
  induction l generalizing n s a x f with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Nat.mul_zero, layer, Nat.sub_zero]
    cases n with
    | zero => rw [slack_weight_zero]
    | succ n =>
      rw [slack_peel s t c a f u]
      exact le_add_of_nonneg_right (v.extend p.tail u.peeled _ (fun i => hf _) n)
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [slack_peel s t c a f u]
      have h := ih p.tail u.peeled (fun d => f (d+2)) (fun _ => hf _) n (by omega)
      refine le_add_of_nonneg_of_le (v p _ (fun i => mul_nonneg (hf i) (u.nn 0 _)) _) ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one,
        show s+((l:ℝ)+1) = s+1+l by ring]
      simp only [layer_succ, show ∀ d, d+2*(l+1) = d+2*l+2 by intro d; omega,
        show ∀ i, i+(l+1) = i+l+1 by intro i; omega]
      exact h

end Valid

namespace Profile
variable {s t c : ℝ} {a b : ℕ → ℝ} (p : Profile s c a) (q : Profile t c b)
variable {x y : ℕ → ℕ → ℝ}
include p

theorem shift_by (l : ℕ) : Profile (s+l) c (fun i => a (i+l)) := by
  refine ⟨by linarith [p.shift, Nat.cast_nonneg (α := ℝ) l], p.gap, p.one, fun _ => p.pos _, ?_⟩
  intro i
  have he := p.eqn (i+l)
  rw [Nat.cast_add, show i+l+1 = i+1+l by omega, show i+l+2 = i+2+l by omega] at he
  linarith only [he]

theorem valid : Valid s c (paired a) := by
  intro _ _ q f hf n
  exact q.slack_nonneg p f hf n

theorem valid_weight (u : Balanced x) : Valid s c (weight a x) := by
  intro t b q f hf n
  rw [slack_swap]
  exact Valid.extend q.valid p u _ (fun _ => hf _) n

include q

theorem positive_test (u : Balanced x) (v : Balanced y)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ slack s t c (weight a x) (weight b y) f n :=
  Valid.extend (q.valid_weight v) p u f hf n

/-- One particular pair of layers gives a lower bound for the slack. -/
theorem two_layers (u : Balanced x) (v : Balanced y)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {n l m : ℕ} (hlm : l+m ≤ n) :
    slack (t+m) (s+l) c (paired (fun i => b (i+m))) (paired (fun i => a (i+l)))
      (fun d => f (2*(n-l)-(d+2*m)+2*l) * layer x l (2*(n-l)-(d+2*m)) * layer y m d)
      (n-l-m) ≤ slack s t c (weight a x) (weight b y) f n := by
  apply le_trans _ (Valid.layer_le (q.valid_weight v) p u f hf n l (by omega))
  rw [slack_swap (s+l)]
  exact Valid.layer_le (p.shift_by l).valid q v
    (reflectAt (n-l) (fun d => f (d+2*l) * layer x l d))
    (fun i => mul_nonneg (hf (2*(n-l)-i+2*l)) (u.layer_nn l (2*(n-l)-i))) (n-l) m (by omega)

theorem center_gain (u : Balanced x) (v : Balanced y)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i j : ℕ) :
    (((i+j:ℕ):ℝ)+s+t+1-c) * (a i^2 * layer x i 0) * (b j^2 * layer y j 0) * f (2*i)
      ≤ slack s t c (weight a x) (weight b y) f (i+j) := by
  have h := p.two_layers q u v f hf (le_refl (i+j))
  rw [show i+j-i-j = 0 by omega, slack_zero] at h
  simp only [paired, zero_add, show 2*(i+j-i)-(2*j)=0 by omega] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

theorem odd_gain (u : Balanced x) (v : Balanced y)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : 0 < c) (hc1 : c < 1)
    {i j : ℕ} (hi : 0 < x i (i+1)) (hj : 0 < y j (j+1)) (hF : 0 < f (2*i+1)) :
    0 < slack s t c (weight a x) (weight b y) f (i+j+1) := by
  obtain ⟨l, hl, hx⟩ := u.odd_layer hi
  obtain ⟨m, hm, hy⟩ := v.odd_layer hj
  have h := p.two_layers q u v f hf (show l+m ≤ i+j+1 by omega)
  refine lt_of_lt_of_le ?_ h
  apply (q.shift_by m).slack_pos (p.shift_by l) (d := 2*(j-m)+1) hc hc1 _
    (fun _ => mul_nonneg (mul_nonneg (hf _) (u.layer_nn _ _)) (v.layer_nn _ _))
    (by omega) (by omega)
  rw [show 2*(i+j+1-l)-(2*(j-m)+1+2*m) = 2*(i-l)+1 by omega,
    show 2*(i-l)+1+2*l = 2*i+1 by omega]
  exact mul_pos (mul_pos hF hx) hy

end Profile
end Patterns.Conv
