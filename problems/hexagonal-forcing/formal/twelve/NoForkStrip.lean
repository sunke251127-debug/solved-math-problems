import StripCross
import StripGaps
import SharpenTrine

/-! Exclude ternary terminals uniformly in both binary seed families, irrespective of what is attached beyond the two sides of the strip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow

theorem plain_of_absent (hk : 1≤k) (a : Optimal A k) (t : ¬HasTriple A) :
    ShowsMode A 0 0 0 := by
  obtain ⟨M,w⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,w⟩
  exact ⟨D,rfl,D.no_trine_mode hk a (not_nonempty_iff_eq_empty.mp (fun y => t ⟨D,rfl,y⟩))⟩

theorem plain_iff (hk : 1≤k) (a : Optimal A k) :
    ShowsMode A 0 0 0 ↔ ¬HasTriple A := by
  refine ⟨?_,plain_of_absent hk a⟩
  rintro t ⟨D,rfl,u⟩
  have z := (shape_mode D rfl).mp t
  exact (Nat.ne_of_gt (card_pos.mpr u)) z.1

def ProfileBand (k : ℕ) (A : Finset Pt) :=
  (k%8=2 ∧ Band A BoxBase2.cells) ∨ (k%8=6 ∧ Band A BoxBase6.cells)

theorem strip_zero (hk : 1≤k) (a : Optimal A k) (z : ProfileBand k A)
    (e : A=A.image g.map) (x : ∀ p, (g.map p).1=4-p.1)
    (m : g.mirror=true ∨ IsHalfTurn g) (s : (!tint g.turn)=true) :
    ShowsMode A 0 0 0 := by
  apply plain_of_absent hk a
  intro t
  have h : 3≤k := le_trans (by decide) (lower hk a t)
  obtain ⟨D,rfl,u⟩ := t
  have f : Function.Involutive g.chart.f :=
    m.elim (fun l => g.mirror_square l (card_pos.mpr D.flat.non) e) IsHalfTurn.twice
  let p : D.Wheel := ⟨g,f,by rw [funext g.action];exact e⟩
  obtain ⟨t,b⟩ := u
  obtain ⟨r,d,_⟩ := D.ternary_root h a b
  have y := at_axis p (p.keeps_positive h a d) x
  have l := (D.fork_bound trine_tables h a d).1
  have two : (D.forks 3).card=2 := by
    have v := card_pos.mpr (show (D.forks 3).Nonempty from ⟨_,b⟩)
    by_contra! n
    have w := (p.single_order h a d (.inr s) (by omega)).2.1
    exact Bool.false_ne_true (w.symm.trans s)
  rcases p.double_order h a d (.inr s) two with ⟨q,_,v,_⟩|⟨q,_,v⟩
  · exact strip_two h a q (z.resolve_left (by omega)).2 y
  exact strip_four h a d q (z.resolve_right (by omega)).2 y b

end Ternary

end Hex.Honey
