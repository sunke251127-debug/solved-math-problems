import Patterns.AxisFlowInsideCassini

/-!
# The two parities after successive pair removals

All intermediate pairs have the same remaining
length after subtracting half the total width. Only
the endpoint difference depends on the parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem Inside.jump (h : Inside p n (i+2*j) a s) : Inside p n i (a+j*p) s := by
  unfold Inside at *
  rwa [show 200*(a+j*p)+100*i*p=200*a+100*(i+2*j)*p by ring]

theorem Inside.delta_iterate (h : Inside p n (i+2*j+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+2*j+1 ≤ s+2) :
    m.z^(2*j)*deltaRow m p n i (a+j*p) s ≤ deltaRow m p n (i+2*j) a s := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [show i+2*(j+1)=i+2*j+2 by omega] at h hi ⊢
    have ht := ih h.pair (by omega)
    apply le_trans _ (h.delta_step m hp hs hi)
    rw [show 2*(j+1)=2+2*j by omega,pow_add,mul_assoc,
      show a+(j+1)*p=a+p+j*p by ring]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem Inside.delta_odd (h : Inside p n (2*j+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : 2*j+1 ≤ s+2) :
    -(m.z^(2*j+1)*tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s) ≤
    deltaRow m p n (2*j) a s := by
  have hb := (show Inside p n (4+2*j) a s by rw [Nat.add_comm]; exact h).jump
  have hm := hb.delta_first m hp hs
  have hw := Inside.delta_iterate (n:=n) (a:=a) (i:=0) (j:=j) (by simpa only [zero_add] using h) m hp hs
    (by omega)
  rw [zero_add] at hw
  have hf := ((hb.fewer (by decide : 0 ≤ 4)).mass_pos m hp (by omega) (by omega)).1
  have hg := ((hb.fewer (by decide : 1 ≤ 4)).mass_pos m hp (by omega) (by omega)).1
  have hn := mul_nonneg hf.le (mul_nonneg m.hb hg.le)
  have hu := pow_nonneg m.hz (2*j)
  rw [pow_succ]
  linarith only [hw,mul_le_mul_of_nonneg_left hm hu,mul_nonneg hu hn]

theorem Inside.delta_even (h : Inside p n (2*j+5) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : 2*j+2 ≤ s+2) :
    m.z^(2*j)*(m.z*tier m p n 0 (a+j*p+p) s*
      (m.z*tier m p n 0 (a+j*p+p) s - m.boundary * tier m p n 1 (a+j*p) s)) ≤
    deltaRow m p n (2*j+1) a s := by
  have hb := (show Inside p n (5+2*j) a s by rw [Nat.add_comm]; exact h).jump
  have hw := Inside.delta_iterate (n:=n) (a:=a) (i:=1) (j:=j) (by rw [show 1+2*j+4=2*j+5 by omega]; exact h)
    m hp hs (by omega)
  rw [Nat.add_comm 1] at hw
  exact le_trans (mul_le_mul_of_nonneg_left (hb.delta_second m hp hs)
    (pow_nonneg m.hz _)) hw

end Patterns.Weighted.AxisFlow
