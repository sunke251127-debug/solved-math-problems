import ThreeExits

/-! Every shared room gives an actual exit from the clipped region. Two points in the same or in adjacent cells of a socket cannot belong to different rooms. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {S T X Y : Finset Pt}
theorem joint_exit (hk : 3≤k) (a : Optimal D.A k) (h : t ∈ D.joint i) :
    ∃ p ∈ (D.sector i).sight t, ∃ q ∈ D.A, q ∉ D.clip i ∧ Adj p q := by
  obtain ⟨v,d⟩ := D.at_joint.mp h
  have e := D.gate_size hk a.2.2.1 a.2.2.2 t
  obtain ⟨y,w⟩ := (D.sector i).sight_pair (D.optimal_compact hk a i) v
  have sub : (D.sector i).sight t ⊆ D.room t.val := filter_subset ..
  obtain ⟨q,x,u,p,m,z⟩ := frontier_cell (A:=D.room t.val) y.1 (D.terminals.link t) sub (by omega)
  exact ⟨p,m,q,D.room_sub _ x,fun f => D.body_off (mem_sdiff.mpr ⟨f,u⟩) x,z⟩

def SingleSeat (S : Finset Pt) := ∀ p ∈ S, ∀ q ∈ S, p=q ∨ Adj p q

theorem draws_same (e : SingleSeat S) (w : D.Draws i S t) (u₀ : D.Draws i S u) : t=u := by
  obtain ⟨_,p,j,x⟩ := w
  obtain ⟨_,q,l,y⟩ := u₀
  obtain ⟨v,h,g⟩ := overlap_corner (e p j q l)
  exact Subtype.ext ((D.room_label (t:=t) (mem_filter.mp x).1 h).symm.trans
    (D.room_label (t:=u) (mem_filter.mp y).1 g))

theorem two_seat_degree (a : Optimal D.A 12) (e : D.A=D.clip i ∪ X ∪ Y)
    (f : Apart (D.clip i \ S) X) (g : Apart (D.clip i \ T) Y)
    (h : Apart X Y) (z : Apart S T) (s : SingleSeat S) (o : SingleSeat T)
    (c : Disjoint (D.clip i) X) (d : Disjoint (D.clip i) Y)
    (l : X.card=35) (r : Y.card=44) : (D.joint i).card=2 := by
  have b : D.A.card=101 := a.2.2.2.trans (by rw [formula];decide)
  obtain ⟨t,m⟩ := D.any_side_exit (by decide) a e f h c (by omega) (by omega) b
  obtain ⟨u,n⟩ := D.any_side_exit (by decide) a (e.trans (union_right_comm _ _ _)) g h.symm
    d (by omega) (by omega) b
  have j : D.joint i={t,u} := by
    refine Subset.antisymm ?_ (insert_subset m.1 (singleton_subset_iff.mpr n.1))
    intro v w
    obtain ⟨p,x,q,y,z₀,k⟩ := D.joint_exit (by decide) a w
    have p₀ := D.sight_in_clip (D.at_joint.mp w).1 x
    rw [e] at y
    rw [mem_insert,mem_singleton]
    rcases mem_union.mp y with y|y
    · have p₁ : p ∈ S := by
        by_contra w'
        exact f _ (mem_sdiff.mpr ⟨p₀,w'⟩) _ ((mem_union.mp y).resolve_left z₀) (.inr k)
      exact .inl (D.draws_same (i:=i) s ⟨w,p,p₁,x⟩ m)
    have p₁ : p ∈ T := by
      by_contra w'
      exact g _ (mem_sdiff.mpr ⟨p₀,w'⟩) _ y (.inr k)
    exact .inr (D.draws_same (i:=i) o ⟨w,p,p₁,x⟩ n)
  rw [j,card_pair (D.draws_ne (i:=i) a z m n)]

end Hex.Honey.World
