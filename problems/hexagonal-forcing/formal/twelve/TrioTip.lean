import TrioPrice
import BudMask
import TrineCells

/-! The short arm carries a signed credit. Keep four private ends for type 17 or one certified seven-cell side for type 23. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio
open Shores Rooms Pendants
variable {A B X Y Z S T U : Finset Pt} {a b c e k l m n : ℕ} {p q r : Pt}
  {s t u : Seat} {D E : List Pt} {L M N : List Panel} {x y z : Panel}
  {g : Pose} {f : Bool} {F : Chart f}
variable {C : List Seat} {w : Piece}

structure Tip (D : List Pt) (m n : ℕ) : Prop where
  price : BranchCredit basePair.toFinset D.toFinset true 2
  hooks : Hooks 0 basePair.toFinset D.toFinset
  gift : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset m n

theorem four (j : BranchCredit basePair.toFinset D.toFinset true 2)
    (h : Hooks 0 basePair.toFinset D.toFinset)
    (v : Buds (basePair++D) D.toFinset 4 C) : Tip D 2 4 := by
  refine ⟨j,h,?_⟩
  simpa only [List.toFinset_append] using v.all

def Spot (D E : List Pt) (p : Pt) (w : Piece) (g : Pose) :=
  let U := E.toFinset
  let V := basePair.toFinset ∪ D.toFinset
  let Y := w.1.toFinset.image g.map
  U ⊆ D.toFinset ∧ p ∈ V ∧ p ∉ U ∧ U.card=7 ∧ linkedList E=true ∧
    (∀ x ∈ U, ∀ y ∈ V, Adj x y → y ∉ U → y=p) ∧
    w ∈ patterns ∧ Y ⊆ U ∧ (∃ y ∈ Y, Adj p y) ∧ spots (insert p U) Y=w.2.toFinset.image g.map

instance : Decidable (Spot D E p w g) := by
  unfold Spot
  dsimp only
  infer_instance

theorem seven (j : BranchCredit basePair.toFinset D.toFinset true 2)
    (h : Hooks 0 basePair.toFinset D.toFinset)
    (v : Spot D E p w g) : Tip D 7 1 := by
  obtain ⟨i,a,b,c,d,e,m,r,s,t⟩ := v
  refine ⟨j,h,{E.toFinset},by simp,?_⟩
  intro V u
  obtain rfl := mem_singleton.mp u
  refine ⟨mem_read.mpr ⟨c,p,i.trans subset_union_right,a,b,linked_meets d,e,?_⟩,i⟩
  refine ⟨_,r,s,w,m,r.trans (subset_insert _ _),_,g.chart,?_,?_⟩
  · rw [funext g.action]
  rw [funext g.action,t]

theorem Tip.turn (h : Tip D m n) (s : Seat) :
    Yield (cap s ∪ (turned s D).toFinset) (turned s D).toFinset m n := by
  have y := h.gift.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [image_union,funext s.pose.action,← map_list,← map_list,d] at y
  exact y

structure Pack (s : Seat) (m n : ℕ) (L : List Panel) : Prop where
  fit : ∀ x ∈ L, BranchCredit (cap s) x.cells.toFinset (tint s.2) 2
  prints : Lines s L
  ends : ∀ x ∈ L, Yield (cap s ∪ x.cells.toFinset) x.cells.toFinset m n

theorem Pack.nil (s : Seat) (m n : ℕ) : Pack s m n [] :=
  ⟨by simp,Lines.nil _,by simp⟩

theorem Pack.add {i u v : ℕ} (p : Tip D m n) (h : Pack s m n L) :
    Pack s m n (⟨turned s D,i,u,v⟩::L) := by
  refine ⟨?_,Lines.add p.hooks h.prints,?_⟩
  · intro x r
    rcases List.mem_cons.mp r with rfl|r
    · exact p.price.turn s
    exact h.fit _ r
  intro x r
  rcases List.mem_cons.mp r with rfl|r
  · exact p.turn s
  exact h.ends _ r

structure Short (D : List Pt) (s : Seat) (Z : Stock) (m n : ℕ) (L : List Panel) : Prop where
  pack : Pack s m n L
  basic : ∀ x ∈ L, x.facts D s 18
  keys : Keys L
  screen : Accepts D s Z L

theorem make_short {Z : Stock} (a : Pack s m n L) (p : ∀ x ∈ L, ClearAt D s 18 x)
    (i : (L.map Panel.ix).Nodup) (t : (L.map line).Nodup)
    (c : List Mark) (u : review (screenRow D s L) Z c=true) : Short D s Z m n L :=
  ⟨a,fun _ h => (p _ h).sound,⟨i,t,fun _ h => (p _ h).sound.2.1⟩,accepts_of c u⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
