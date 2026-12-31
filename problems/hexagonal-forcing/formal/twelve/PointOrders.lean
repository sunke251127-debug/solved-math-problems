import CommonMove
import AngleForm
import TypeSpectrum

/-! Exactly the order-two rotation groups at even optimal areas have no common fixed lattice point. A threefold centre is an actual cell. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

theorem third_point (z : 3≤k) (a : Optimal A k) (t : Threefold A) : HasPoint A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨g,u,e⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  obtain ⟨i,n⟩ := p.central_area z a
  obtain ⟨x,_,d⟩ := p.fixed_cell z a n
  exact ⟨x,fun _ => bary_fixed (card_pos.mpr D.flat.non) (u.bary_zero e d)⟩

theorem point_orders (l : 1≤k) (a : Optimal A k) (u : Has A r b) :
    HasPoint A ↔ r≠2 ∨ IsHalfTurn.FaceOrder k := by
  have z := (spectrum l).mp (show Occurs k r b from ⟨_,a,u⟩)
  have f := flat_iff_holeFree.mpr a.1
  rcases possible_counts u.1 with rfl|rfl|rfl|rfl
  · exact iff_of_true (one_center (card_pos.mpr f.non) u) (.inl (by decide))
  · obtain ⟨g,t,w⟩ := (is_half_size u.1).mpr (.inl rfl)
    rw [half_point t w f,a.2.2.2,IsHalfTurn.odd_size l]
    simp
  · have v : 3≤k := by simp [Allowed] at z;omega
    exact iff_of_true (third_point v a ((is_third_size u.1).mpr (.inl rfl))) (.inl (by decide))
  have h : k=1 := by simp [Allowed] at z;exact z.2
  obtain ⟨g,t,w⟩ := (is_half_size u.1).mpr (.inr rfl)
  rw [half_point t w f,a.2.2.2,h,main_result.1]
  exact iff_of_true rfl (.inl (by decide))

end PointGroup

end Hex.Honey
