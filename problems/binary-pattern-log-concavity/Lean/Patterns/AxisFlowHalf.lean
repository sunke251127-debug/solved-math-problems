import Patterns.AxisFlowMidpoints
import Patterns.AxisFlowDiagonal

/-!
# A uniform loss factor for a rounded half-step

Round the cost of i slots down to floor(ip/2).
The sum of the single-step branches uses at most one
additional unit after reflection. Reserve half the word
to control that unit by the same factor at every depth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

def keep (n s : ℕ) : ℝ := 1-2*(s:ℝ)/n

def Half (p n i a s : ℕ) : Prop := 2*(a+i*p+s) ≤ n

theorem Half.step (h : Half p n (i+1) a s) (hb : b ≤ a+p) :
    Half p n i b s := by
  unfold Half at *
  rw [Nat.add_mul,one_mul] at h
  omega

theorem Half.fewer (h : Half p n (i+1) a s) : Half p n i a s :=
  h.step (Nat.le_add_right _ _)

theorem Room.last (ha : Room p R n i a) (hb : b ≤ a+i*p) : Room p R n 0 b := by
  unfold Room at *
  rw [Nat.add_mul] at ha
  rw [zero_add]
  omega

theorem deep_one_retained (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ha : DeepRoom p R n 0 (a+1)) (hs : s ≤ R) (hc : 2*(a+s) ≤ n) :
    keep n s * tier m p n 0 a s ≤ tier m p n 0 (a+1) s := by
  have hp' : 1 ≤ p := by omega
  have hn := room_pos hp' hr ha.basic
  have hb := ha.earlier (by omega : a ≤ a+1)
  cases s with
  | zero => simp [keep,deep_mass m hb,deep_mass m ha]
  | succ s =>
    have hf := deep_pos m hp' hb (show s ≤ 2*R by omega)
    have hl := mean_mul hf
    rw [deep_mean m hp' hb (by omega),firstMoment] at hl
    have hu := tier_cost m hp' ha.basic (show s ≤ 2*R by omega)
    rw [Nat.cast_one,one_mul] at hu
    have ht : (n:ℝ) ≤ 2*(((n-a:ℕ):ℝ)-s) := by
      rw [Nat.cast_sub hb.le]
      have hc' : 2*((a:ℝ)+(s+1)) ≤ n := by exact_mod_cast hc
      linarith only [hc']
    rw [keep,Nat.cast_succ,sub_mul,one_mul,div_mul_eq_mul_div,sub_le_comm,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right ht hf.le,hl]

theorem one_retained (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+1)) (hs : s ≤ R) (hc : 2*(a+s) ≤ n) :
    keep n s * tier m p n 0 a s ≤ tier m p n 0 (a+1) s :=
  deep_one_retained m (by omega) hr (ha.deep hp) hs hc

end Patterns.Weighted.AxisFlow
