import CombTilt
import TwigPark
import RadialGarden

/-! One pair of separating half-planes works uniformly over all finite depths. -/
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

def Backstop (A : Finset Pt) (g : Pose) :=
  ∃ (f : Pt) (u w d : ℤ), 0≤d ∧ (∀ i : I, dot f (dir i)≤d) ∧
    u+d<w ∧ (∀ p ∈ A, dot f p≤u) ∧ SectorWall (-f) g (-w)

def Between (g r : Pose) :=
  ∃ (f : Pt) (u w d : ℤ), 0≤d ∧ (∀ i : I, dot f (dir i)≤d) ∧
    u+d<w ∧ SectorWall f g u ∧ SectorWall (-f) r (-w)

theorem neg_projection (f x : Pt) : dot (-f) x= -dot f x := by
  simp only [dot,Prod.fst_neg,Prod.snd_neg,neg_mul]
  omega

theorem SectorWall.front {f : Pt} {w : ℤ} (h : SectorWall (-f) g (-w))
    (n : ℕ) : ∀ x ∈ wedge g 1 n, w≤dot f x := by
  intro x s
  have d := h.stop n x s
  rw [neg_projection] at d
  omega

theorem Backstop.clear (c : Backstop A g) (n : ℕ) :
    Apart A (wedge g 1 n) := by
  obtain ⟨f,u,w,d,q,b,y,h,t⟩ := c
  have r : Screen A 0 (wedge g 1 n) 0 :=
    ⟨f,u,w,d,by simp [dot],by simp [dot],q,b,y,h,t.front n⟩
  exact r.still

theorem Between.clear (c : Between g r) (n m : ℕ) :
    Apart (wedge g 1 n) (wedge r 1 m) := by
  obtain ⟨f,u,w,d,q,b,y,h,t⟩ := c
  have s : Screen (wedge g 1 n) 0 (wedge r 1 m) 0 :=
    ⟨f,u,w,d,by simp [dot],by simp [dot],q,b,y,h.stop n,t.front m⟩
  exact s.still

theorem Base.park {G : List Pose} (h : Base A G k) : Park A G k :=
  ⟨h.plan.credit,h.plan.lower,h.plan.size,fun _ m => ⟨h.plan.sub m,h.marks _ m⟩,
    h.plan.pair.imp (fun e => e.1)⟩

end Radial
end Hex.Honey
