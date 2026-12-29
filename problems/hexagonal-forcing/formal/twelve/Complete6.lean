import Table10
import Table11
import Table12
import Table13
import TwelveRules
import LowJoint
import SlimProof
import Complete8
import CompleteJoint8
import ShapeNumber
import ExtraT
import TinyT

/-! Order six, with no remaining coverage assumptions. The four
tables establish the only premise left in the reduction. -/
namespace Hex.Honey
open Finset Grow Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

theorem single_six : SingleSix := twelve_rules table10 table11 table12 table13

namespace World
variable (D : World)

theorem six_kind_iff (a : Optimal D.A 6) (v : SixLabel) :
    D.SixKind v ↔ Within v.stock D.A := D.six_kind_iff_of single_six a v

theorem six_same {E : World} (a : Optimal D.A 6) (e : Congruent D.A E.A) (v : SixLabel) :
    D.SixKind v ↔ E.SixKind v := D.six_same_of single_six a e v

theorem six_solo_iff (a : Optimal D.A 6) :
    Fintype.card D.Area=1 ↔ Within (stock bank6) D.A := D.six_solo_rule_of single_six a

theorem slim_iff (a : Optimal D.A 6) :
    (maxima D.A).card=2080 ↔ D.SlimHub := D.slim_iff_of single_six a

end World
variable {A B : Finset Pt} {m c : ℕ}

namespace Grow
theorem complete6 : Catalogue sixAll 6 4309 := six_reduction single_six
theorem N_six : N 6=4309 := complete6.number
theorem has_six_label :
    Optimal A 6 ↔ ∃! v : SixLabel, Within v.stock A := has_six_label_of single_six

theorem complete_joint6 :
    JointCatalogue (stock (slice bank6 512)) 6 11 := joint_six_of single_six

theorem jointN_six : jointN 6=11 := complete_joint6.number

theorem six_below :
    Optimal A 6 ∧ (maxima A).card<2080 ↔ Within (stock lowShelf) A := below_iff_of single_six

theorem slim_catalogue :
    Optimal A 6 ∧ (maxima A).card=2080 ↔
      ∃! i : Fin bankSlim.length, Congruent (bankSlim.get i).cells.toFinset A :=
  (at_threshold_of single_six slim_tests).trans bankSlim_ok.identifies

theorem six_early :
    Optimal A 6 ∧ (maxima A).card≤2080 ↔
      ∃! i : Fin earlySix.length, Congruent (earlySix.get i).cells.toFinset A :=
  (early_iff_of single_six slim_tests).trans early_checked.identifies

theorem six_register (x : (m,c) ∈ register6) :
    Witnesses (slice earlySix m) 6 c ∧
    ∀ A, Optimal A 6 ∧ (maxima A).card=m ↔
      ∃! i : Fin (slice earlySix m).length,
        Congruent ((slice earlySix m).get i).cells.toFinset A :=
  early_register_of single_six slim_tests x

theorem six_no_others (a : Optimal A 6) (x : (maxima A).card≤2080) :
    (maxima A).card ∈ register6.map Prod.fst :=
  early_present bankSlim_ok ((early_iff_of single_six slim_tests).mp ⟨a,x⟩)

theorem six_early_pair (a : Optimal A 6) (x : (maxima A).card≤2080)
    (b : Optimal B 6) (y : (maxima B).card≤2080) :
    leadPair 6 A=leadPair 6 B ↔ ∀ j, frequency A j=frequency B j :=
  early_pair_of single_six slim_tests a x b y

theorem six_solo_pair (D E : World) (a : Optimal D.A 6) (x : Fintype.card D.Area=1)
    (b : Optimal E.A 6) (y : Fintype.card E.Area=1) :
    leadPair 6 D.A=leadPair 6 E.A ↔ ∀ j, frequency D.A j=frequency E.A j :=
  bank6_ok.pair_rule solo_pairs.1 (single_six D a x) (single_six E b y)

end Grow

theorem J_six : J 6=512 := J_six_of single_six
theorem T_six : T 6=1 := T_six_of single_six

theorem joint_six_bins (a : JointOptimal A 6) :
    ∀ j, frequency A j=Poly.atD lowSix j := joint_six_bins_of single_six a

theorem slim_bins (a : Optimal A 6) (x : (maxima A).card=2080) :
    ∀ j, frequency A j=Poly.atD slimPoly j :=
  (slim_mass_bins bankSlim_ok ((at_threshold_of single_six slim_tests).mp ⟨a,x⟩)).2.2

theorem six_first_gap (a : Optimal A 6) :
    JointOptimal A 6 ∨ 832≤(maxima A).card := by
  by_cases b : (maxima A).card<832
  · have v := (low_list.mp (six_below.mp ⟨a,by omega⟩)).1
    exact .inl ⟨a,((solo_mass v).resolve_right b.not_ge).1.trans J_six.symm⟩
  exact .inr (by omega)

theorem N_to_eight :
    N 1=1 ∧ N 2=1 ∧ N 3=4 ∧ N 4=8 ∧ N 5=232 ∧ N 6=4309 ∧ N 7=167 ∧ N 8=2101 := by
  obtain ⟨a,b,c,d,e,f⟩ := N_initial
  exact ⟨a,b,c,d,e,N_six,f,N_eight⟩

theorem J_to_eight :
    J 1=2 ∧ J 2=12 ∧ J 3=44 ∧ J 4=128 ∧ J 5=256 ∧ J 6=512 ∧ J 7=26880 ∧ J 8=53760 := by
  obtain ⟨a,b,c,d⟩ := first_J
  exact ⟨a,b,c,d,complete5.2.1,J_six,complete7.2.1,J_extra_values.1⟩

theorem jointN_to_eight :
    jointN 1=1 ∧ jointN 2=1 ∧ jointN 3=1 ∧ jointN 4=3 ∧ jointN 5=4 ∧
    jointN 6=11 ∧ jointN 7=17 ∧ jointN 8=80 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := jointN_initial
  exact ⟨a,b,c,d,e,jointN_six,f,g⟩

theorem T_to_eight :
    T 1=1 ∧ T 2=1 ∧ T 3=1 ∧ T 4=2 ∧ T 5=1 ∧ T 6=1 ∧ T 7=1 ∧ T 8=1 := by
  obtain ⟨a,b,c,d,e⟩ := T_initial
  exact ⟨a,b,c,d,e,T_six,T_regular (n:=1) (by decide),T_extra (n:=1) (by decide)⟩

end Hex.Honey
