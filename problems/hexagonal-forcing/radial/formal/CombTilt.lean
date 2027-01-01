import CombTrain

/-! A negative longitudinal projection pays for the increase in permitted side length. Only the initial head and its two first neighbors have to be tested. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
open Twig
variable {Z : Finset Pt} {a b c p₀ : ℕ} {v w : Pt} {r : Pose}

variable {f : Pt} {t d : ℤ}

def Tilt (f : Pt) (g : Pose) (t d : ℤ) :=
  dot f (stride g)≤d ∧ ∀ p ∈ head g, dot f p≤t

def SectorWall (f : Pt) (g : Pose) (t : ℤ) :=
  Tilt f g t 0 ∧ Tilt f (attach g g1) t (-dot f (stride g)) ∧
    Tilt f (attach g g2) t (-dot f (stride g))

theorem Tilt.advance (h : Tilt f g t d) (e : 0≤d) (n : ℕ) :
    ∀ x ∈ ray g (n+1), dot f x≤t+n*d := by
  induction n with
  | zero =>
    change ∀ x ∈ ray g 1, dot f x≤t+(↑(0:ℕ) : ℤ)*d
    rw [one_step,Nat.cast_zero,zero_mul,add_zero]
    exact h.2
  | succ n ih =>
    intro x m
    rw [show ray g (n+1+1)=head g ∪ ThreeArms.rise (stride g) (ray g (n+1)) from rfl] at m
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases mem_union.mp m with u|u
    · have a := mul_nonneg (Int.natCast_nonneg n) e
      have b := h.2 _ u
      omega
    obtain ⟨p,v,rfl⟩ := mem_image.mp u
    rw [project]
    have b := h.1
    have c := ih _ v
    omega

theorem SectorWall.bound (h : SectorWall f g t) (m n : ℕ) :
    ∀ x ∈ wedge g (m+1) n, dot f x≤t+m*(-dot f (stride g)) := by
  have r : dot f (stride g)≤0 := h.1.1
  have e : 0≤-dot f (stride g) := by omega
  induction n generalizing m with
  | zero => simp [wedge,flare]
  | succ n ih =>
    intro x s
    rw [wedge_next,wedge_shift,packCells] at s
    simp only [mem_union] at s
    rcases s with ((u|u)|u)|u
    · have a := mul_nonneg (Int.natCast_nonneg m) e
      have b := h.1.2 x u
      omega
    · obtain ⟨p,v,rfl⟩ := mem_image.mp u
      have b := ih (m+1) p v
      rw [Nat.cast_succ,add_mul,one_mul] at b
      rw [project]
      omega
    · exact h.2.1.advance e m _ u
    exact h.2.2.advance e m _ u

theorem SectorWall.stop (h : SectorWall f g t) (n : ℕ) :
    ∀ x ∈ wedge g 1 n, dot f x≤t := by
  simpa using h.bound 0 n

end Radial
end Hex.Honey
