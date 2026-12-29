import SharpenTrine
import GridType
import RigidTrines

/-! The intrinsic junction profile and the signed point group can take only the listed joint values. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r : ℕ} {b e : Bool}

def Signed (k v n q r : ℕ) (b s : Bool) :=
  (r=1 ∧ b=false ∧ s=false ∧ JunctionRule k v n q) ∨
  (r=1 ∧ b=true ∧ Ray k v n q true (!s)) ∨
  (r=2 ∧ b=false ∧ s=false ∧ Ray k v n q false true)

def Marked (k v n q r : ℕ) (b s e : Bool) :=
  Signed k v n q r b s ∧ (e=true ↔ r=2 ∧ ¬IsHalfTurn.FaceOrder k)

theorem no_axis_bit (d : Detail A r false s) : s=false :=
  Bool.eq_false_iff.mpr (fun e => Bool.false_ne_true (d.1.2.mp ((d.2.mpr e).mirror)))

theorem unsigned {r : ℕ} (d : Has A r false) : Detail A r false false :=
  ⟨d,iff_of_false (fun h => Bool.false_ne_true (d.2.mp h.mirror)) Bool.false_ne_true⟩

theorem signed_must (hk : 1≤k) (a : Optimal A k) (p : 0<v)
    (t : ShowsMode A v n q) (d : Detail A r b s) : Signed k v n q r b s := by
  have f := shape_triple t p
  have h := lower hk a f
  rcases three_groups hk a f with u|u|⟨c,u⟩
  · obtain ⟨rfl,rfl⟩ := unique_type d.1 ((asymmetric_iff (card_pos.mpr a.1.1)).mpr u)
    exact .inl ⟨rfl,rfl,no_axis_bit d,(junction_exact hk).mp ⟨_,a,t⟩⟩
  · obtain ⟨rfl,rfl⟩ := unique_type d.1 ((half_only_iff (by omega) a).mpr u)
    exact .inr (.inr ⟨rfl,rfl,no_axis_bit d,restrain hk a p t (m:=false) (s:=true) ⟨rfl,u.1⟩⟩)
  obtain ⟨rfl,rfl⟩ := unique_type d.1 (mirror_iff.mpr u.forget)
  exact .inr (.inl ⟨rfl,rfl,restrain hk a p t (detail_single.mp d).2⟩)

theorem nontrivial_must (hk : 1≤k) (a : Optimal A k) (f : HasTriple A)
    (d : Detail A r b s) : ∃ v n q, 0<v ∧ ShowsMode A v n q ∧ Signed k v n q r b s := by
  obtain ⟨D,rfl,z⟩ := f
  obtain ⟨q,y⟩ := D.has_mode hk a
  have t := (shape_mode D rfl).mpr y
  exact ⟨_,_,_,card_pos.mpr z,t,signed_must hk a (card_pos.mpr z) t d⟩

end Ternary

end Hex.Honey
