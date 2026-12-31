import RoomWindow
import TrineSeed

/-! A seed for an arbitrary arithmetic progression of optimal witnesses. A later extension starts strictly to the right of the whole tested neighbourhood, even if its exit cell participates in that neighbourhood. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

open Frontier

theorem in_left {o z : Pt} {X : Finset Pt} (b : ∀ p ∈ X, p.1<o.1)
    (v : NearRoom X z) : z.1≤o.1 := by
  obtain ⟨p,r,h⟩ := v
  have f := b p r
  rcases h with h|⟨i,e⟩
  · rw [h];omega
  have q := congrArg Prod.fst e
  change z.1+(dir i).1=p.1 at q
  have u : ∀ j : I, -1≤(dir j).1 := by decide +kernel
  specialize u i
  omega

theorem seed_room {d h n s : ℕ} {T : QuotientData h n s d} {R : Matrix s}
    {W : List Pt} {o : Pt} {J X : Finset Pt}
    (seed : TrineSeed T W R o k) (hk : 3≤k) (size : h=H k)
    (old : insideWindow W.toFinset J X) (b : ∀ p ∈ X, p.1<o.1)
    (u : Cert J X) (q : inertia X=m) (j : ℕ) : RealAt (k+4*j) m := by
  obtain ⟨D,a,c⟩ := seed.iterate hk size j
  refine ⟨D.A,a,of_window a (by omega) ⟨?_,?_⟩ u q⟩
  · exact fun z y => c.inside z (by rw [c.sites];exact old.1 y)
  intro z y v
  have f := c.left z y (in_left b v)
  rw [c.sites] at f
  exact old.2 z f v

end Grow.Rooms

end Hex.Honey
