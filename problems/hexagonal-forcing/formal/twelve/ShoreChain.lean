import ShoreNear
import CentralCover
import PathSites

/-! Read the length-two branches of frame 30, with their true incidences and their one-sided pin bounds. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow
variable {r : D.Area}

def walks (x : Frame) :=
  ∀ p ∈ List.range x.1.length, ∀ q ∈ List.range x.1.length, Neighbours x p q →
    ((RowAt x p).1=6 → RowAt x q=(5,2,2,4,0)) ∧
    ((RowAt x p).1=5 → (RowAt x q).1=6 ∨ RowAt x q=(10,1,0,6,0))

theorem walk30 : walks (sheet 30) := by
  unfold walks
  decide +kernel

open scoped Classical

theorem nearby (h : Exhibits D.A (sheet 30)) (a : D.AdjArea i j) :
    (i.val.card=6 → state D j=(5,2,2,4,0)) ∧
    (i.val.card=5 → j.val.card=6 ∨ state D j=(10,1,0,6,0)) := by
  obtain ⟨p,b,q,c,v,l,g⟩ := state_link h.1 (h.2.2 D rfl) a
  have e := walk30 p b q c v
  rw [← l,← g] at e
  exact e

theorem chain30 (h : Exhibits D.A (sheet 30)) (n : j.val.card=6)
    (z : D.Binary) (p : t ∈ D.joint j) : Nonempty (D.Leg j t 0 D.StandardSix) := by
  have hk : 3≤10 := by decide
  have a := h.1
  obtain ⟨r,w,l⟩ := D.pair_regions p
  obtain ⟨b,_,v,q,d⟩ := (state_iff a).mp ((nearby h ⟨w,t,p,l⟩).1 n)
  rw [demand] at v
  have g := D.fee_cast hk a r
  have m := (D.standard_away hk a (i:=r) (by omega)).resolve_right
    (fun y => by have := y.1;omega)
  have s := D.separated (by decide : 2≤10) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨u,o,f⟩ := D.standard_pair s m l
  have y : u ∈ D.joint r := by rw [f];simp
  obtain ⟨i,k,v'⟩ := D.pair_regions y
  have j' : i ≠ j := by
    rintro rfl
    have eq : u=t := D.shared_gate w (D.at_joint.mp l).1 (D.at_joint.mp p).1
      (D.at_joint.mp y).1 (D.at_joint.mp v').1
    exact o (eq ▸ rfl)
  have dif : i.val.card≠6 := fun e =>
    j' (lone_size (r:=2) (h.2.2 D rfl) (by decide +kernel) e n)
  have tip := ((nearby h ⟨k,u,y,v'⟩).2 b).resolve_left dif
  obtain ⟨_,card,c,q',d'⟩ := (state_iff a).mp tip
  rw [demand] at c
  have p' := D.fee_cast hk a i
  have nh : i ∉ D.hubs := by intro e;have := (D.atHub.mp e).1;omega
  have six := (D.standard_away hk a (i:=i) (by omega)).resolve_left (fun y => nh y.1)
  have own : D.joint i={u} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr v') (by rw [card_singleton,card])
  exact ⟨⟨r,i,u,p,l,m.1,⟨k,own,y,D.binary_joint z y⟩,six,nh,
    (D.clip_counts hk a i).2.2.2 q',j',w,o,f,D.binary_joint z p⟩⟩

end Hex.Honey.Books
