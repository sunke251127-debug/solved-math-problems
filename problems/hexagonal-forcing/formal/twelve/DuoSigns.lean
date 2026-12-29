import TrineBalance
import JoinPanel

/-! At a negative incidence, a hub with three shared ends has two
neutral shared ends. Both are opposite in colour to the negative one. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u v : D.Gate} {k : ℕ}

theorem loss_pair_hue (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (e : (i,t) ∈ D.losses) (c : (D.joint i).card=3)
    (b : u ∈ D.joint i) (n : u ≠ t) :
    D.valence i u=0 ∧ D.hue t.val ≠ D.hue u.val := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨m,w⟩ := D.loss_iff.mp e
  obtain ⟨x,_,d⟩ := D.loss_arity hk a e
  obtain ⟨r,p,_⟩ := D.ternary_root hk a x
  obtain ⟨_,_,f,y,_⟩ := D.loss_hub T hk a p e
  obtain ⟨q,g⟩ := D.atHub.mp y
  have j := D.fee_cast hk a i
  have o := ((D.edge_weight hk l z m).2.2.2 w).1
  have all (v) (h : v ∈ (D.joint i).erase t) : D.debit i v≤1 := by
    obtain ⟨r,s⟩ := mem_erase.mp h
    have h : 0≤D.valence i v := le_of_not_gt fun b =>
      r (D.minus_unique hk a (D.loss_iff.mpr ⟨D.at_area.mpr (D.at_joint.mp s).1,b⟩) e).2
    unfold debit
    omega
  have h : D.valence i u=0 := by
    have j' := mem_erase.mpr ⟨n,b⟩
    have h := all u j'
    rw [debit] at h
    by_contra bad
    have pos := sum_lt_sum all ⟨u,j',show D.debit i u<1 by rw [debit];omega⟩
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem d,c] at pos
    have sum := D.shared_debit hk l z i
    rw [← add_sum_erase _ _ d,debit,demand] at sum
    omega
  refine ⟨h,?_⟩
  intro r
  have s := D.separated (by omega) l
  have m₁ := D.hue_port s m
  have m₂ := D.hue_port s (D.at_area.mpr (D.at_joint.mp b).1)
  rw [← r] at m₂
  have neq : t.val ≠ u.val := fun z => n (Subtype.ext z.symm)
  have xs : D.ports (D.hue t.val) i={t.val,u.val} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset m₁ (singleton_subset_iff.mpr m₂))
    rw [D.two_ports s _ y]
    simp [neq]
  obtain ⟨_,l₁,l₂⟩ := D.side_totals hk l z
  have v := D.target_eq s l₁ l₂ (D.hue t.val) i
  rw [xs,sum_pair neq] at v
  rw [valence,← r] at h
  rw [valence] at o
  unfold gap at j
  omega

end Hex.Honey.World
