import DuoFix
import DuoSigns

/-! Negative incidence is equivalent to the existence of a four-port
hub with exactly three shared ends. This holds in every order. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem loss_degree (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (e : (i,t) ∈ D.losses) : i ∈ D.hubs ∧ (D.joint i).card=3 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨m,_,y⟩ := D.loss_arity hk a e
  obtain ⟨r,p,_⟩ := D.ternary_root hk a m
  obtain ⟨_,_,b,h,_⟩ := D.loss_hub T hk a p e
  have d := (D.loss_branch T hk a p e).1
  obtain ⟨_,u,v⟩ := D.side_totals hk l z
  have w (q) (c : q ∈ (D.joint i).erase t) : (1:ℤ)≤D.debit i q := by
    have x := (mem_erase.mp c).2
    have g := D.hue_port (D.separated (by omega) l) (D.at_area.mpr (D.at_joint.mp x).1)
    have f : D.valence i q≤0 :=
      D.hub_weight (D.separated (by omega) l) l u v g (D.joint_shared x) h
    rw [debit]
    omega
  have m := sum_le_sum w
  have ft := (D.loss_iff.mp e).2
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem y] at m
  have x := D.shared_debit hk l z i
  rw [← add_sum_erase _ _ y,debit,demand,← D.fee_cast hk a i,b,
    (D.atHub.mp h).1,(D.atHub.mp h).2] at x
  exact ⟨h,by omega⟩

theorem negative_hub_iff (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k) :
    D.losses.Nonempty ↔ ∃ i ∈ D.hubs, (D.joint i).card=3 := by
  constructor
  · rintro ⟨⟨i,t⟩,e⟩
    exact ⟨i,D.loss_degree T hk a e⟩
  rintro ⟨i,h,w⟩
  exact D.hub_three_joints hk a h w

theorem loss_pattern (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (e : (i,t) ∈ D.losses) :
    ∃ u v, t≠u ∧ t≠v ∧ u≠v ∧ D.joint i={t,u,v} ∧
      D.valence i u=0 ∧ D.valence i v=0 ∧ D.hue t.val≠D.hue u.val ∧
      D.hue t.val≠D.hue v.val := by
  have m := (D.loss_arity hk a e).2.2
  have b := (D.loss_degree T hk a e).2
  obtain ⟨u,v,n,w⟩ := card_eq_two.mp
    (show ((D.joint i).erase t).card=2 by rw [card_erase_of_mem m,b])
  obtain ⟨s,x⟩ := mem_erase.mp (show u ∈ (D.joint i).erase t by rw [w];simp)
  obtain ⟨d,y⟩ := mem_erase.mp (show v ∈ (D.joint i).erase t by rw [w];simp)
  obtain ⟨j,l⟩ := D.loss_pair_hue T hk a e b x s
  obtain ⟨z,h⟩ := D.loss_pair_hue T hk a e b y d
  exact ⟨u,v,s.symm,d.symm,n,by rw [← w,insert_erase m],j,z,l,h⟩

end Hex.Honey.World
