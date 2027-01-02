import HarborQuick
import EstuaryDetect

/-! A partial geometric measurement gives a certified lower bound on the corresponding coefficients. Only selected contacts need to be supplied. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

open Harbors Grow.Rooms Shores

structure View where
  tile : Piece
  pose : Pose
  pin : Pt
  body : List Pt

namespace View
variable {v : View} {U : List Pt} {L : List View}

def room (v : View) := v.tile.1.toFinset.image v.pose.map
def anchor (v : View) : Anchor := (v.room,v.pin)

def Test (A : Finset Pt) (n : ℕ) (v : View) :=
  v.tile ∈ patterns ∧ v.room ⊆ A ∧ spots A v.room=v.tile.2.toFinset.image v.pose.map ∧
  v.pin ∈ spots A v.room ∧ Checked n v.pin v.body ∧ v.room ⊆ v.body.toFinset

instance (A n v) : Decidable (Test A n v) := by
  unfold Test
  infer_instance

theorem verify (a : Good U.toFinset) (h : Indexed U n) (b : Test U.toFinset n v) :
    v.anchor ∈ anchors U.toFinset ∧ (detach U.toFinset v.anchor).card=v.body.length := by
  obtain ⟨p,q,r,s,t,i⟩ := b
  have u : v.room ∈ windows U.toFinset := by
    refine win.mpr ⟨v.tile,p,q,_,v.pose.chart,?_,?_⟩
    · rw [funext v.pose.action];rfl
    rw [funext v.pose.action]
    exact r
  have e := Closed.of_bits h.1 h.2 t
  obtain ⟨x,m⟩ := (a.connected u).1
  refine ⟨anchor_iff.mpr ⟨win.mp u,s⟩,?_⟩
  change (basin U.toFinset v.room v.pin).card=_
  rw [a.basin u s m,e.full (i m),List.toFinset_card_of_nodup e.1]

def sizes (L : List View) := L.map fun v => v.body.length

theorem subtotal (p : (L.map anchor).Nodup)
    (g : ∀ v ∈ L, v.anchor ∈ anchors A ∧ (detach A v.anchor).card=v.body.length)
    (m : ℕ) : (sizes L).count m ≤
      ((anchors A).filter (fun r => (detach A r).card=m)).card := by
  let R := L.filter fun v => decide (v.body.length=m)
  have d : (R.map anchor).Nodup := ((List.filter_sublist (l:=L)
    (p:=fun v => decide (v.body.length=m))).map anchor).nodup p
  have e : (sizes L).count m=(R.map anchor).toFinset.card := by
    rw [List.toFinset_card_of_nodup d,List.length_map]
    suffices ∀ M : List View, (sizes M).count m =
        (M.filter fun v => decide (v.body.length=m)).length from this L
    intro M
    induction M with
    | nil => rfl
    | cons v t ih =>
      by_cases c : v.body.length=m <;>
        simp [sizes,c] at ih ⊢ <;> exact ih
  rw [e]
  apply card_le_card
  intro u i
  obtain ⟨v,y,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp i)
  obtain ⟨z,l⟩ := List.mem_filter.mp y
  exact mem_filter.mpr ⟨(g v z).1,(g v z).2.trans (of_decide_eq_true l)⟩

theorem observe (hk : 3≤k) (a : Optimal D.A k) (b : D.A=U.toFinset)
    (h : Indexed U n) (f : ∀ v ∈ L, Test U.toFinset n v) (p : (L.map anchor).Nodup)
    (m : ℕ) : (sizes L).count m ≤ tally D m := by
  rw [← indexed_count hk a,b]
  exact subtotal p (fun v j => verify ⟨k,hk,b ▸ a⟩ h (f v j)) m

end View

end Estuary

end Hex.Honey.Books
