import TideCriterion

/-! Normalize arbitrary signed coefficients at a fixed positive increment. This is a two-variable modular search even though the coefficients are unbounded. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

variable {a b c t : ℤ}

def residue (t a b : ℤ) : Scale := (a,b,t-3*a-b)

theorem residue_pitch (t a b : ℤ) : pitch (residue t a b)=2*t := by
  simp only [pitch,residue,dot]
  ring

theorem lowered (p : Separates (a,b,c)) (y : pitch (a,b,c)=2*t) :
    Test (residue t (a%(2*t)) (b%(2*t))) := by
  have e : t=3*a+b+c := by simp only [pitch,dot] at y; omega
  have u := complete p
  have n := u.1
  rw [y] at n
  refine ⟨by rwa [residue_pitch],?_⟩
  have g : symbol (a,b,c)=symbol (residue t (a%(2*t)) (b%(2*t))) := by
    funext m
    rw [symbol,symbol,residue_pitch,y]
    let z := a/(2*t)*((base m).1-3*(base m).2.2) +
             b/(2*t)*((base m).2.1-(base m).2.2)
    have h : origin (a,b,c) m=
        origin (residue t (a%(2*t)) (b%(2*t))) m+z*(2*t) := by
      simp only [origin,dot,residue,z,Int.emod_def]
      rw [e]
      ring
    rw [h,Int.add_mul_emod_self_right]
  rw [← g]
  exact u.2

theorem reverse_scale (p : Separates (a,b,c)) : Separates (-a,-b,-c) := by
  intro D E k j hk u hj v h
  apply p hk u hj v
  simp only [points,dot,neg_mul] at h ⊢
  omega

def NoStep (u : ℕ) : Prop :=
  ∀ i ∈ List.range (2*u), ∀ j ∈ List.range (2*u),
    ¬Test (residue (u:ℤ) i j)

instance (u : ℕ) : Decidable (NoStep u) := by unfold NoStep;infer_instance

theorem avoids (p : Separates (a,b,c)) (y : pitch (a,b,c)=2*t)
    (h : 0<t) (n : NoStep t.toNat) : False := by
  have r (b : ℤ) : (b%(2*t)).toNat ∈ List.range (2*t.toNat) := by
    have := Int.emod_lt_of_pos b (show 0<2*t by omega)
    rw [List.mem_range]
    omega
  have w := n _ (r a) _ (r b)
  rw [Int.toNat_of_nonneg h.le,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at w
  exact w (lowered p y)

end Shores.Grading

end Hex.Honey
