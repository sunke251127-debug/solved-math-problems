import TideModes

/-! Count size-two sides, odd stamps, and all other sides, in this order. On each of the fifteen modes this is an affine function of the block number. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

abbrev Scale := ℤ × ℤ × ℤ

def base (m : Mode) : Scale :=
  let r : ℤ := m.1
  let d : ℤ := m.2.1
  let l : ℤ := m.2.2.1
  let v : ℤ := m.2.2.2
  (6+2*r-d+v,d-2*l,d+2*l-v)

noncomputable def buckets (A : Finset Pt) : Scale :=
  ((read A 2).card,entries A-regular A,regular A-(read A 2).card)

def stripe (n : ℕ) (m : Mode) : Scale :=
  ((base m).1 + 6*(n:ℤ),(base m).2.1 + 2*(n:ℤ),(base m).2.2 + 2*(n:ℤ))

theorem stripe_eq (hk : 3≤k) (a : Optimal D.A k) :
    buckets D.A=stripe ((k-3)/4) (tag D k) := by
  have u := (D.end_tally hk a).2.1
  rw [buckets,two_count hk a,entries_eq hk a,regular_eq hk a]
  simp only [stripe,base,tag,Prod.mk.injEq]
  omega

def dot (s x : Scale) : ℤ := s.1*x.1+s.2.1*x.2.1+s.2.2*x.2.2

noncomputable def points (s : Scale) (A : Finset Pt) : ℤ := dot s (buckets A)

def pitch (s : Scale) := dot s (6,2,2)

def origin (s : Scale) (m : Mode) := dot s (base m)

def line (s : Scale) (n : ℕ) (m : Mode) := origin s m + (n:ℤ)*pitch s

theorem affine (hk : 3≤k) (a : Optimal D.A k) (s : Scale) :
    points s D.A=line s ((k-3)/4) (tag D k) := by
  rw [points,stripe_eq hk a]
  simp only [line,pitch,origin,stripe,dot]
  ring

theorem order_div {m : Mode} (h : m ∈ modes) (n : ℕ) : (order n m-3)/4=n := by
  have := step_small h
  unfold order
  omega

theorem line_realized {m : Mode} (h : m ∈ modes) (u : 3≤n) (s : Scale) :
    ∃ D : World, Optimal D.A (order n m) ∧ tag D (order n m)=m ∧
      points s D.A=line s n m := by
  obtain ⟨D,a,b⟩ := tower h u
  exact ⟨D,a,b,by rw [affine (by unfold order; omega) a,order_div h,b]⟩

end Shores.Grading

end Hex.Honey
