import BudPair

/-! Use a negative bit of the already certified closed neighbourhood for clearance from the centre. Different cells need not have different bit positions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

def ClearAt (D : List Pt) (s : Seat) (n : ℕ) (x : Panel) :=
    x.ok ∧ x.cells.Nodup ∧ x.cells.length=n ∧
      ∀ p ∈ without D (Seat.cap s), x.halo.testBit (field p)=false

instance (D : List Pt) (s : Seat) (n : ℕ) (x : Panel) : Decidable (ClearAt D s n x) := by
  unfold ClearAt Panel.ok
  infer_instance

theorem ClearAt.sound (a : ClearAt D s n x) : x.facts D s n := by
  obtain ⟨b,e,w,g⟩ := a
  refine ⟨b,e,w,?_⟩
  intro p i q j f
  have h := (b q j).2
  have v : x.halo.testBit (field p)=true := by
    rcases f with rfl|m
    · exact h.1
    obtain ⟨t,r⟩ := m.symm
    exact r ▸ h.2 t
  exact Bool.false_ne_true ((g _ i).symm.trans v)

theorem make_cart (a : Equipped s k m L) (r : ∀ x ∈ L, ClearAt D s n x)
    (i : (L.map Panel.ix).Nodup) (t : (L.map line).Nodup)
    (c : List Mark) (u : review (screenRow D s L) Z c=true) : Cart D s Z k n m L :=
  a.cart (fun x h => (r x h).sound) i t (accepts_of c u)

end Grow.Saddle.Gauge

end Hex.Honey
