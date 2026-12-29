import SixLedger
import JointArms
import PostJ8A
import Post2B
import Post2C
import Pairs

/-! At equality only twelve left orientations and six right
orientations need be considered, in each of two frames. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure SlimTests : Prop where
  left : FitMatrix (stock bankSlim) hubCells sideJ8A side2B
  right : FitMatrix (stock bankSlim) hubCells sideJ8A side2C
  valid : Witnesses bankSlim 6 125

variable {A B : Finset Pt} {m c : ℕ}

theorem World.slim_cover (D : World) (v : SlimTests) (a : Optimal D.A 6) (s : D.SlimHub) :
    Within (stock bankSlim) D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,r,i,h,q,b,f⟩ := s
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,z⟩ := D.fork_tree hk a c h (D.distinct_hub h b (by decide))
    (D.distinct_hub h q (by decide)) n
  have ne : t ≠ u := by rintro rfl;exact z rfl
  obtain ⟨p,_,F,o,e,l,m⟩ := D.hub_form hk a h x.parent y.parent z
  have q₂ := D.pos_tag q (by decide)
  have q₈ := D.pos_tag b (by decide)
  have h₈ := (D.more_sizes hk a i).2.2 q₈
  have g := (D.small_gap hk a n.symm (.inl q₂)).2 q₈
  have w := D.join_whole hk a x y ne (by
    rw [(D.clip_counts hk a j).2.1 h,h₈.1,(D.clip_counts hk a r).1 q₂,formula]
    decide)
  have h8 := D.joint_arm_eight (t:=t) hk a g q₈ h₈.2 f (by simp [x.own])
  have left := D.wing_filtered (D.trim_optimal hk a t) x e l h8 addJ8_checked sideJ8A_pass
  have right (V : Stock) := D.wing_filtered (V:=V) (D.trim_optimal hk a u) y e m
    (D.two_leaf hk a q₂) add2_checked
  have d := D.wings_apart j x.own y.own ne
  rcases o with rfl|rfl
  · exact joint_fit F v.left e left (right _ side2B_pass) d w
  exact joint_fit F v.right e left (right _ side2C_pass) d w

namespace Grow

theorem at_threshold_of (s : SingleSix) (v : SlimTests) :
    Optimal A 6 ∧ (maxima A).card=2080 ↔ Within (stock bankSlim) A := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨M,m⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
    exact D.slim_cover v a ((D.slim_iff_of s a).mp h)
  intro x
  have y := slim_mass_bins v.valid x
  exact ⟨y.1,y.2.1⟩

theorem early_iff_of (s : SingleSix) (v : SlimTests) :
    Optimal A 6 ∧ (maxima A).card≤2080 ↔ Within (stock earlySix) A := by
  rw [early_or,← below_iff_of s,← at_threshold_of s v,← and_or_left,le_iff_lt_or_eq]

theorem early_register_of (s : SingleSix) (v : SlimTests) (x : (m,c) ∈ register6) :
    Witnesses (slice earlySix m) 6 c ∧
    ∀ A, Optimal A 6 ∧ (maxima A).card=m ↔
      ∃! i : Fin (slice earlySix m).length,
        Congruent ((slice earlySix m).get i).cells.toFinset A := by
  have y := ledger_entry v.valid x
  have h : m≤2080 := by
    have e : register6.all (fun p => decide (p.1≤2080))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp e _ x)
  refine ⟨y,fun A => ?_⟩
  rw [← y.identifies,(early_valid v.valid).at_mass,← early_iff_of s v]
  exact ⟨fun ⟨a,u⟩ => ⟨⟨a,u.trans_le h⟩,u⟩,fun ⟨a,u⟩ => ⟨a.1,u⟩⟩

theorem early_pair_of (s : SingleSix) (v : SlimTests)
    (a : Optimal A 6) (x : (maxima A).card≤2080)
    (b : Optimal B 6) (y : (maxima B).card≤2080) :
    leadPair 6 A=leadPair 6 B ↔ ∀ j, frequency A j=frequency B j :=
  (early_valid v.valid).pair_rule early_pairs ((early_iff_of s v).mp ⟨a,x⟩)
    ((early_iff_of s v).mp ⟨b,y⟩)

end Grow
end Hex.Honey
