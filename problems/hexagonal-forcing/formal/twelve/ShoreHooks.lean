import ShoreSlot
import PanelRows
import TileTurns

/-! Finite checks of the base socket and transport to an arbitrary labelled position. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

open Grow

def PrintAt (X : Finset Pt) (u : Piece) (g : Pose) :=
  let V := basePair.toFinset ∪ X
  let W := u.1.toFinset.image g.map
  u ∈ patterns ∧ W ⊆ V ∧ (∃ y ∈ W, Adj 0 y) ∧
    spots (insert 0 V) W=u.2.toFinset.image g.map ∧
    0 ∉ X ∧ ∀ x ∈ X, ¬ Adj 0 x

instance (X : Finset Pt) (u : Piece) (g : Pose) : Decidable (PrintAt X u g) := by
  unfold PrintAt
  dsimp only
  infer_instance

theorem from_print {u : Piece} (h : PrintAt X u g) : Hooks 0 basePair.toFinset X := by
  obtain ⟨v,s,w,b,l⟩ := h
  refine ⟨⟨_,s,w,u,v,s.trans (subset_insert _ _),_,g.chart,?_,?_⟩,l⟩
  · rw [funext g.action]
  rw [funext g.action,b]

theorem Hooks.move (h : Hooks p S X) (F : Chart c) :
    Hooks (F.f p) (S.image F.f) (X.image F.f) := by
  refine ⟨by rw [← image_union]; exact h.1.move F,?_,?_⟩
  · intro e
    obtain ⟨x,r,q⟩ := mem_image.mp e
    exact h.2.1 (F.inj q ▸ r)
  intro y i a
  obtain ⟨x,r,rfl⟩ := mem_image.mp i
  exact h.2.2 x r (F.reflect a)

theorem Hooks.turn {L : List Pt} (s : Seat) (h : Hooks 0 basePair.toFinset L.toFinset) :
    Hooks s.1 (Seat.cap s).toFinset (turned s L).toFinset := by
  have m := h.move s.pose.chart
  have d : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have e : s.pose.map 0=s.1 := by
    rw [← s.pose.action,s.pose.home_point]
    rfl
  rw [funext s.pose.action,e,← map_list,← map_list,d] at m
  exact m

def Lines (s : Seat) (L : List Grow.Panel) :=
    ∀ x ∈ L, Hooks s.1 (Seat.cap s).toFinset x.cells.toFinset

theorem Lines.add {i u v : ℕ} {s : Seat} {L : List Grow.Panel} {X : List Pt}
    (q : Hooks 0 basePair.toFinset X.toFinset) (a : Lines s L) :
    Lines s (⟨turned s X,i,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem Lines.nil (s : Seat) : Lines s [] := by simp [Lines]
theorem Lines.append {s : Seat} {L M : List Grow.Panel} (a : Lines s L) (b : Lines s M) :
    Lines s (L++M) := fun x h => (List.mem_append.mp h).elim (a x) (b x)

end Shores

end Hex.Honey
