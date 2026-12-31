import SpotTable

/-! List all possible copies of a mask that keep its contact set fixed as a set. Choose one contact as the origin of the search and try each of its images. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {u : Piece}

def poseAt (p q : Pt) (i : I) (b : Bool) : Pose :=
  ⟨q-Chart.rot i (if b then (p.2,p.1) else p),i,b⟩

theorem pose_here (p : Pt) (g : Pose) :
    poseAt p (g.map p) g.turn g.mirror=g := by
  cases g
  simp [poseAt,Pose.map]

def pivots (P : Finset Pt) (p : Pt) :=
  (P.product ((univ : Finset I).product (univ : Finset Bool))).image
    (fun a => poseAt p a.1 a.2.1 a.2.2)

def fixedPins (X P : Finset Pt) (p : Pt) :=
  ((pivots P p).filter (fun g => P.image g.map=P)).image (fun g => X.image g.map)

def copies (u : Piece) :=
  fixedPins u.1.toFinset u.2.toFinset (u.2.headD (0,0))

def ambiguity (n : ℕ) : ℕ := if n=1 then 6 else if n=2 then 2 else 1

theorem pin_non : ∀ u ∈ patterns, u.2.headD (0,0) ∈ u.2.toFinset := by decide +kernel

theorem normalized {X : Finset Pt} (h : u ∈ patterns) :
    X ∈ copies u ↔ ∃ c, ∃ F : Chart c,
      u.1.toFinset.image F.f=X ∧ u.2.toFinset.image F.f=u.2.toFinset := by
  constructor
  · intro e
    obtain ⟨g,s,r⟩ := mem_image.mp e
    refine ⟨_,g.chart,?_⟩
    rw [funext g.action]
    exact ⟨r,(mem_filter.mp s).2⟩
  rintro ⟨_,F,w,o⟩
  obtain ⟨g,l⟩ := F.poses
  rw [l] at w o
  refine mem_image.mpr ⟨g,mem_filter.mpr ⟨?_,o⟩,w⟩
  let p := u.2.headD (0,0)
  have y : g.map p ∈ u.2.toFinset :=
    o ▸ mem_image_of_mem g.map (pin_non u h)
  exact mem_image.mpr ⟨(g.map p,g.turn,g.mirror),mem_product.mpr ⟨y,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,
    pose_here p g⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 9000000

theorem multiplicity :
    ∀ u ∈ patterns, (copies u).card=ambiguity u.2.toFinset.card := by decide +kernel

end Grow.Rooms

end Hex.Honey
