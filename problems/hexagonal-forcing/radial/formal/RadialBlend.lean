import RadialTail

/-! Finite differences of linear combinations. An exact degree obstruction at one known step rules out every positive competing step, even after deleting any finite prefix. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}
variable {a b : ℤ}

def blend (a b : ℤ) (f g : ℕ → ℤ) (t : ℕ) := a*f t+b*g t

theorem linear_jump (p d : ℕ) (a b : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    tower p d (blend a b f g) n=a*tower p d f n+b*tower p d g n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [tower,jump,ih]
    ring

theorem linear_stop (a b : ℤ) (u : Stops p d f) (v : Stops p d g) :
    Stops p d (blend a b f g) := by
  intro n
  rw [linear_jump,u n,v n,mul_zero,mul_zero,add_zero]

theorem linear_tail (u : Stops q m f) (l : 0<q) :
    Stops p d (later f c) ↔ Stops p d f := by
  constructor
  · intro t
    refine zero_tail (c:=c) l (u.higher p d) (fun n => ?_)
    have e := t n
    rw [later_tower] at e
    exact e
  intro h n
  rw [later_tower]
  exact h _

theorem doubled_stop (p d : ℕ) (w : ∀ n, f n=2*g n) :
    Stops p d g ↔ Stops p d f := by
  unfold Stops
  simp only [doubled_tower p d w]
  exact forall_congr' fun n => by omega

theorem lift_stop (t : Stops p d f) (e : d≤m) : Stops p m f := by
  induction e with
  | refl => exact t
  | step _ ih =>
    intro n
    rw [tower,jump,ih _,ih _,sub_self]

theorem no_shorter (l : 0<p) (u : Quasi q f) (v : ¬Stops q d f) :
    ¬Stops p d f := fun w => v ((w.common u l).multiple (Nat.gcd_dvd_right p q))

def joint (a b : ℤ) := blend a b (total grouped) (total reduced)

theorem joint_stop (a b : ℤ) : Stops 240 5 (joint a b) :=
  linear_stop _ _ (totalP.multiple (by decide)) totalR

theorem fourth_sample (f : ℕ → ℤ) (p n : ℕ) :
    tower p 4 f n=f (n+p*4)-4*f (n+p*3)+6*f (n+p*2)-4*f (n+p)+f n := by
  simp only [tower,jump]
  rw [show n+p+p+p+p=n+p*4 by omega,show n+p+p+p=n+p*3 by omega,
    show n+p+p=n+p*2 by omega]
  ring

theorem third_sample (f : ℕ → ℤ) (p n : ℕ) :
    tower p 3 f n=f (n+p*3)-3*f (n+p*2)+3*f (n+p)-f n := by
  simp only [tower,jump]
  rw [show n+p+p+p=n+p*3 by omega,show n+p+p=n+p*2 by omega]
  ring

end Radial
end Hex.Honey
