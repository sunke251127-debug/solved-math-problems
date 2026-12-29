import Patterns.AxisFlowCassini

/-!
# Removing slot pairs at fixed order

Each pair removed shifts the initial offset by p.
The odd lower bound keeps only the two binomial coefficients
from the first slot. The even one retains the boundary test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b s d : ℕ}

theorem Room.jump (ha : Room p R n (i+2*j) a) : Room p R n i (a+j*p) := by
  have hh : (i+2*j+2*R)*p = (i+2*R)*p + 2*(j*p) := by ring
  unfold Room at *
  rw [hh] at ha
  omega

theorem deep_cassini_iterate (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i+2*j ≤ R) (ha : DeepRoom p R n (i+2*j+2) a) (hs : s ≤ R) :
    m.z^(2*j)*deltaRow m p n i (a+j*p) s ≤ deltaRow m p n (i+2*j) a s := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [show i+2*(j+1)=i+2*j+2 by omega] at ha hi ⊢
    have hb := (ha.step le_rfl).fewer (by omega : i+2*j+2 ≤ i+2*j+3)
    have ht := ih (by omega) hb
    apply le_trans _ (deep_cassini_step m hp hr hi ha hs)
    rw [show 2*(j+1)=2+2*j by omega,pow_add,mul_assoc,
      show a+(j+1)*p=a+p+j*p by ring]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem cassini_iterate (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i+2*j ≤ R) (ha : Room p R n (i+2*j+2) a) (hs : s ≤ R) :
    m.z^(2*j)*deltaRow m p n i (a+j*p) s ≤ deltaRow m p n (i+2*j) a s :=
  deep_cassini_iterate m (by omega) hr hi (ha.deep hp) hs

theorem deep_cassini_odd (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : DeepRoom p R n (2*j+2) a) (hs : s ≤ R) :
    -(m.z^(2*j+1)*tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s) ≤
    deltaRow m p n (2*j) a s := by
  have hb := (show DeepRoom p R n (2+2*j) a by rw [Nat.add_comm]; exact ha).jump
  have hm := deep_cassini_first m hp hr hb hs
  have hw := deep_cassini_iterate m hp hr (i:=0) (j:=j) (by omega) (by simpa using ha) hs
  rw [zero_add] at hw
  have hf := deep_pos m (by omega : 1 ≤ p) (hb.fewer (by decide : 0 ≤ 2))
    (show s ≤ 2*R by omega)
  have hg := deep_pos m (by omega : 1 ≤ p) (hb.fewer (by decide : 1 ≤ 2))
    (show s ≤ 2*R by omega)
  have hn := mul_nonneg hf.le (mul_nonneg m.hb hg.le)
  have hu := pow_nonneg m.hz (2*j)
  rw [pow_succ]
  linarith only [hw,mul_le_mul_of_nonneg_left hm hu,mul_nonneg hu hn]

theorem cassini_odd (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j ≤ R) (ha : Room p R n (2*j+2) a) (hs : s ≤ R) :
    -(m.z^(2*j+1)*tier m p n 0 (a+j*p) s*tier m p n 0 (a+j*p+p) s) ≤
    deltaRow m p n (2*j) a s :=
  deep_cassini_odd m (by omega) hr hi (ha.deep hp) hs

theorem deep_cassini_even (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+1 ≤ R) (ha : DeepRoom p R n (2*j+3) a) (hs : s ≤ R) :
    m.z^(2*j)*(m.z*tier m p n 0 (a+j*p+p) s*
      (m.z*tier m p n 0 (a+j*p+p) s - m.boundary * tier m p n 1 (a+j*p) s)) ≤
    deltaRow m p n (2*j+1) a s := by
  have hb := (show DeepRoom p R n (3+2*j) a by rw [Nat.add_comm]; exact ha).jump
  have hw := deep_cassini_iterate m hp hr (i:=1) (j:=j) (by omega)
    (by rw [show 1+2*j+2=2*j+3 by omega]; exact ha) hs
  rw [Nat.add_comm 1] at hw
  exact le_trans (mul_le_mul_of_nonneg_left (deep_cassini_second m hp hr hb hs)
    (pow_nonneg m.hz _)) hw

theorem cassini_even (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+1 ≤ R) (ha : Room p R n (2*j+3) a) (hs : s ≤ R) :
    m.z^(2*j)*(m.z*tier m p n 0 (a+j*p+p) s*
      (m.z*tier m p n 0 (a+j*p+p) s - m.boundary * tier m p n 1 (a+j*p) s)) ≤
    deltaRow m p n (2*j+1) a s :=
  deep_cassini_even m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
