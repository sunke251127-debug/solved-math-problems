import DuoThird

/-! Recover the individual signed incidence from cell geometry.
The number of shared ends at a hub does not count their arities. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem only_loss_hub (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (e : (i,t) ∈ D.losses) (h : j ∈ D.hubs) (v : (D.joint j).card=3) : j=i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨r,p,_⟩ := D.ternary_root hk a (D.loss_arity hk a e).1
  have w : j≠r := fun y => p.ne' (D.atHub.mp (y ▸ h)).2
  by_contra n
  have s := (D.loss_branch T hk a p e).2.2.2 j n w
  have b : D.StandardHub j := s.resolve_right (fun d => by
    have := d.1
    have := (D.atHub.mp h).1
    omega)
  obtain ⟨u,x⟩ := card_pos.mp (show 0<(D.joint j).card by omega)
  obtain ⟨v',_,d⟩ := D.standard_pair (D.separated (by omega) l) b x
  have := card_insert_le u ({v'} : Finset D.Gate)
  rw [d] at v
  rw [card_singleton] at this
  omega

theorem locate_loss (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k) :
    (i,t) ∈ D.losses ↔ (D.clip i).card=13 ∧ (D.joint i).card=3 ∧
      t ∈ D.split.neighbors i ∧ D.numRegion t=3 := by
  constructor
  · intro e
    obtain ⟨h,w⟩ := D.loss_degree T hk a e
    exact ⟨(D.clip_counts hk a i).2.1 h,w,D.at_area.mp (D.loss_iff.mp e).1,
      (D.at_fork 3).mp (D.loss_arity hk a e).1⟩
  rintro ⟨x,v,_,y⟩
  have h := D.thirteen_hub hk a x
  obtain ⟨⟨j,u⟩,e⟩ := D.hub_three_joints hk a h v
  obtain rfl := D.only_loss_hub T hk a e h v
  have m := (D.loss_arity hk a e).1
  obtain ⟨r,p,_⟩ := D.ternary_root hk a m
  have b := (D.loss_hub T hk a p e).2.2.2.2.2
  have s : D.forks 3={u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [b,card_singleton])).symm
  have g : t=u := mem_singleton.mp (s ▸ (D.at_fork 3).mpr y : t ∈ ({u} : Finset D.Gate))
  rwa [g]

end Hex.Honey.World
