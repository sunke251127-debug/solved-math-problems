import MidpointFrame

/-! A rotation and integer translation place the unique shared edge in the same coordinate frame in every even-area half-turn example. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def locate (p : Pt) (i : I) : Pose := ⟨-Chart.rot i p,i,false⟩

theorem locate_zero (p : Pt) (i : I) : (locate p i).map p=0 := neg_add_cancel _

theorem locate_next (p : Pt) (i : I) : (locate p (-i)).map (p+dir i)=(1,0) := by
  change -Chart.rot (-i) p+Chart.rot (-i) (p+dir i)=(1,0)
  rw [Chart.rot_plus,← add_assoc,neg_add_cancel,zero_add]
  exact (by decide +kernel : ∀ j : I, Chart.rot (-j) (dir j)=(1,0)) i

theorem block_edge (t : IsHalfTurn g) (w : A=A.image g.map) (l : 0<A.card)
    (n : g.map p=p+dir i) (u : Has A 2 b) (s : Bool) :
    ∃ B, Congruent A B ∧ ∀ f : Pose, B=B.image f.map ↔ Model 2 b s true f := by
  let r := locate p (-i)
  have a : Congruent A (A.image r.map) := Congruent.pose_iff.mpr ⟨r,rfl⟩
  refine ⟨_,a,edge_model (transfer a u) ?_ s⟩
  have x : IsHalfTurn (r.carried g) := by
    exact ⟨rfl,show g.turn=3 from t.2⟩
  have z : (r.carried g).map 0=(1,0) := by
    have y := congrFun (Pose.carried_map t.1 r) p
    change (r.carried g).map (r.map p)=r.map (g.map p) at y
    rw [n,show r.map p=0 from locate_zero ..,show r.map (p+dir i)=(1,0) from locate_next ..] at y
    exact y
  have v : 0<(A.image r.map).card := by rw [card_image_of_injective _ r.injective];exact l
  exact fun _ => anchored_sum v x (Pose.carried_keeps t.1 w r) z

end PointGroup

end Hex.Honey
