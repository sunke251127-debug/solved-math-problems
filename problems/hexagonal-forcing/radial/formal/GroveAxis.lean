import GroveFacts

/-! Distinguish the unique contact in the direction of the central region. All other directed cuts miss the fee. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
theorem Core.inward (p : Core D r k) (e : i≠r) :
    ∃ t ∈ D.split.neighbors i, r ∈ D.cutAreas t i ∧
      ∀ s ∈ (D.split.neighbors i).erase t, r ∉ D.cutAreas s i := by
  obtain ⟨s,v⟩ := D.joint_exists p.data.2.2.2.1 i
  have h := D.compass_row (D.at_joint.mp v).1 r
  rw [if_neg e.symm,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  let X := (D.split.neighbors i).filter fun t => r ∈ D.cutAreas t i
  have one : X.card=1 := by unfold X;omega
  obtain ⟨t,b⟩ := card_eq_one.mp one
  obtain ⟨m,w⟩ := mem_filter.mp (show t ∈ X by rw [b];simp)
  refine ⟨t,m,w,fun u h z => ?_⟩
  have j : u ∈ X := mem_filter.mpr ⟨(mem_erase.mp h).2,z⟩
  rw [b,mem_singleton] at j
  exact (mem_erase.mp h).1 j

theorem Core.stamp_out (p : Core D r k) (m : t ∈ D.split.neighbors i)
    (w : r ∉ D.cutAreas t i) :
    (((8*D.breadth t i)%35:ℕ):ℤ)=D.debit i t := by
  have c := D.at_area.mpr m
  obtain ⟨U,cut⟩ := D.cutAreas_ok c
  have e := (D.stamp_identity p.lo p.opt c cut).1
  have z : (∑ j ∈ D.cutAreas t i, D.fee j)=0 := by
    exact sum_eq_zero fun j b => p.thin (fun h => w (h ▸ b))
  rw [D.section_volume p.lo p.opt c cut,stamp,Nat.add_sub_cancel,z] at e
  unfold breadth
  omega

theorem Core.charge_out (p : Core D r k) (e : i≠r) (m : t ∈ D.split.neighbors i)
    (w : r ∉ D.cutAreas t i) (l : D.breadth t i≠0) :
    (((8*D.breadth t i)%35:ℕ):ℤ)=(if i ∈ D.hubs then 1 else 0) := by
  have c := D.positive_joint p.lo p.opt m l
  exact (p.stamp_out m w).trans
    (D.full_arm p.lo p.opt p.four.pos p.base e (D.at_area.mpr m) (D.at_joint.mp c).2)

theorem Core.count_hub (p : Core D r k) (e : i≠r) (w : i ∈ D.hubs)
    (g : D.demand i=2) : (D.joint i).card=2 := by
  have l : Lower (OrderStates D.le) k := p.opt.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.shared_debit p.lo l (D.clean_min p.opt.2.2.1 p.opt.2.2.2).2.1 i
  have eq (t : D.Gate) (m : t ∈ D.joint i) : D.debit i t=1 := by
    rw [D.full_arm p.lo p.opt p.four.pos p.base e (D.at_area.mpr (D.at_joint.mp m).1)
      (D.at_joint.mp m).2,if_pos w]
  rw [g,sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one] at h
  omega

theorem Core.both (p : Core D r k) (m : t ∈ D.split.neighbors i)
    (w : r ∈ D.cutAreas t i) : t ∈ D.joint i := by
  apply D.positive_joint p.lo p.opt m
  have a := single_le_sum (f:=D.massAt) (fun _ _ => Nat.zero_le _) w
  have b := p.data.2.2.1
  unfold breadth
  omega

theorem Core.private_zero (p : Core D r k) (m : t ∈ D.split.neighbors i)
    (w : t ∉ D.joint i) : D.breadth t i=0 :=
  Classical.byContradiction fun l => w (D.positive_joint p.lo p.opt m l)

end Forests
end Hex.Honey
