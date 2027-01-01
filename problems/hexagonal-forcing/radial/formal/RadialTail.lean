import AnnualFundamental

/-! Any tail of an exact quasipolynomial has the same possible steps. A vanishing tail of a solution of a homogeneous finite-difference equation determines the entire sequence. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}

def later (f : ℕ → ℤ) (c n : ℕ) := f (n+c)

theorem later_tower (p d c : ℕ) (f : ℕ → ℤ) :
    tower p d (later f c)=later (tower p d f) c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tower,tower,ih]
    funext n
    simp only [jump,later,Nat.add_right_comm n p c]

theorem doubled_tower (p d : ℕ) (w : ∀ n, f n=2*g n) :
    ∀ n, tower p d f n=2*tower p d g n := by
  induction d with
  | zero => exact w
  | succ d ih =>
    intro n
    rw [tower,tower,jump,jump,ih,ih,mul_sub]

theorem doubled (p : ℕ) (w : ∀ n, f n=2*g n) : Quasi p g ↔ Quasi p f := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,fun n => ?_⟩
    rw [doubled_tower p d w,h n,mul_zero]
  rintro ⟨d,h⟩
  refine ⟨d,fun n => ?_⟩
  have s := h n
  rw [doubled_tower p d w] at s
  omega

theorem zero_tail (l : 0<q) (u : Stops q d f) (t : ∀ n, f (n+c)=0) :
    ∀ n, f n=0 := by
  induction d generalizing f with
  | zero => exact u
  | succ d ih =>
    have v : Stops q d (jump q f) := by
      intro n
      rw [through]
      exact u n
    have j : ∀ n, jump q f (n+c)=0 := by
      intro n
      rw [jump,Nat.add_right_comm n c q,t,t,sub_self]
    have s : Stays q f := fun n => sub_eq_zero.mp (ih v j n)
    intro n
    have h : c≤q*c := by simpa using Nat.mul_le_mul_right c l
    rw [← s.times c n,← Nat.sub_add_cancel (show c≤n+q*c by omega),t]

theorem later_iff (p c : ℕ) (l : 0<q) (a : Stops q d f) :
    Quasi p (later f c) ↔ Quasi p f := by
  constructor
  · rintro ⟨m,s⟩
    have u : Stops q d (tower p m f) := by
      clear s
      induction m with
      | zero => exact a
      | succ m ih =>
        rw [tower]
        exact ih.jump_right p
    refine ⟨m,zero_tail (c:=c) l u (fun n => ?_)⟩
    have h := s n
    rw [later_tower] at h
    exact h
  rintro ⟨m,t⟩
  refine ⟨m,fun n => ?_⟩
  rw [later_tower]
  exact t _

end Radial
end Hex.Honey
