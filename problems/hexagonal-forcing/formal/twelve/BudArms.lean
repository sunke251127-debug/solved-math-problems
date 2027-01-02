import BudSeats
import BudSplice

/-! Move both the attachment proof and the surviving domino count from a common origin. -/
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

open Shores
variable {a : ℕ} {C : List Seat}

structure EndProof (L : List Pt) (k m : ℕ) : Prop where
  price : Limb basePair.toFinset L.toFinset true k
  hooks : Hooks 0 basePair.toFinset L.toFinset
  extra : Yield (basePair.toFinset ∪ L.toFinset) L.toFinset 2 m

theorem certified_end (price : Limb basePair.toFinset D.toFinset true k)
    (p : Hooks 0 basePair.toFinset D.toFinset)
    (e : Buds (basePair++D) D.toFinset m C) : EndProof D k m := by
  refine ⟨price,p,?_⟩
  have h := e.all
  rw [List.toFinset_append] at h
  exact h

theorem EndProof.turn (h : EndProof D k m) (s : Seat) :
    Yield (cap s ∪ (turned s D).toFinset) (turned s D).toFinset 2 m := by
  have y := h.extra.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [image_union,funext s.pose.action,← map_list,← map_list,d] at y
  exact y

structure Equipped (s : Seat) (k m : ℕ) (L : List Panel) : Prop where
  fit : BoardLimbs s k L
  prints : Lines s L
  ends : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 2 m

theorem Equipped.nil (s : Seat) (k m : ℕ) : Equipped s k m [] :=
  ⟨BoardLimbs.nil _ _,Lines.nil _,by simp⟩

theorem Equipped.add {i u v : ℕ} (p : EndProof D k m) (h : Equipped s k m L) :
    Equipped s k m (⟨turned s D,i,u,v⟩::L) := by
  refine ⟨BoardLimbs.add p.price h.fit, Lines.add p.hooks h.prints,?_⟩
  intro x v
  rcases List.mem_cons.mp v with rfl|v
  · exact p.turn s
  exact h.ends x v

structure Cart (D : List Pt) (s : Seat) (Z : Stock) (k n m : ℕ) (L : List Panel) : Prop where
  board : Board D s k n L
  prints : Lines s L
  ends : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset 2 m
  keys : Keys L
  screen : Accepts D s Z L

theorem Equipped.cart (a : Equipped s k m L) (positive : ∀ x ∈ L, x.facts D s n)
    (i : (L.map Panel.ix).Nodup) (l : (L.map line).Nodup) (screen : Accepts D s Z L) :
    Cart D s Z k n m L :=
  ⟨⟨positive,a.fit⟩,a.prints,a.ends,⟨i,l,fun _ b => (positive _ b).2.1⟩,screen⟩

end Grow.Saddle.Gauge

end Hex.Honey
