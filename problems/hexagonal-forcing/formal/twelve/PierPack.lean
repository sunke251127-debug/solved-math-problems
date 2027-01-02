import BudMask

/-! Reassemble short batches of independently certified unequal limbs. Screening concerns the full branch catalogue. -/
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

structure Pack (D : List Pt) (s : Seat) (k n m : ℕ) (L : List Panel) : Prop where
  ready : Equipped s k m L
  clear : ∀ x ∈ L, ClearAt D s n x

theorem Pack.add (l : Pack D s k n m L) (r : Pack D s k n m M) :
    Pack D s k n m (L++M) := by
  refine ⟨⟨fun x i => (List.mem_append.mp i).elim (l.ready.fit x) (r.ready.fit x),l.ready.prints.append r.ready.prints,?_⟩,?_⟩
  · intro x i
    exact (List.mem_append.mp i).elim (l.ready.ends x) (r.ready.ends x)
  intro x i
  exact (List.mem_append.mp i).elim (l.clear x) (r.clear x)

theorem Pack.checked (p : Pack D s k n m L) (g : Accepts D s Z L)
    (i : (L.map Panel.ix).Nodup) (t : (L.map line).Nodup) : Cart D s Z k n m L :=
  p.ready.cart (fun _ b => (p.clear _ b).sound) i t g

end Grow.Saddle.Gauge

end Hex.Honey
