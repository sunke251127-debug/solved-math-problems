import ChartJoin
import Complete6
import Tiling
import SharpMargin

/-! The global minimum number of maximum independent sets among optima.
The nineteen-tile criterion is independent of the chosen perfect matching. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {k n r : ℕ} {A : Finset Pt}

theorem J_all (hk : 4≤k) :
    J k=2^((k-3)%4)*total ((k-3)/4) :=
  J_all_of heavy_tables defect_tables single_six hk

theorem J_formula :
    J 1=2 ∧ J 2=12 ∧ J 3=44 ∧
    ∀ k, 4≤k → J k=2^((k-3)%4)*total ((k-3)/4) :=
  ⟨first_J.1,first_J.2.1,first_J.2.2.1,fun _ => J_all⟩

theorem J_progression (hk : 4≤k) : J (k+8)+256*J k=416*J (k+4) :=
  J_sequence_of heavy_tables defect_tables single_six hk

theorem J_shift (hk : 4≤k) (h : (k-3)%4<3) : J (k+1)=2*J k :=
  J_shift_of heavy_tables defect_tables single_six hk h

theorem J_9_to_16 :
    J 9=107520 ∧ J 10=215040 ∧ J 11=11165696 ∧ J 12=22331392 ∧
    J 13=44662784 ∧ J 14=89325568 ∧ J 15=4638048256 ∧ J 16=9276096512 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [J_all (by decide)] <;> decide +kernel

theorem same_joint_all (hk : 7≤k) :
    SameClass k (familyCount ((k-3)%4) ((k-3)/4)) (J k) :=
  same_joint_of heavy_tables defect_tables hk

theorem jointN_growth (hk : 7≤k) :
    6^((k-3)/4) ≤ familyCount ((k-3)%4) ((k-3)/4) ∧
    familyCount ((k-3)%4) ((k-3)/4) ≤ jointN k :=
  ⟨family_lower _ (by omega),(same_joint_all hk).joint⟩

namespace World
variable (D : World)

theorem joint_sites (hk : 7≤k) (a : Optimal D.A k) :
    JointOptimal D.A k ↔ ∀ i, D.PathSite i :=
  D.joint_sites_of heavy_tables defect_tables hk a

theorem joint_order (hk : 7≤k) (w : JointOptimal D.A k) :
    D.OrderedPath ((k-3)/4) :=
  D.joint_order_of heavy_tables defect_tables hk w

theorem joint_tiles (hk : 7≤k) (a : Optimal D.A k) :
    JointOptimal D.A k ↔ D.Tiling ((k-3)/4) :=
  D.joint_tiles_of heavy_tables defect_tables single_six hk a

theorem joint_geometry (hk : 7≤k) (w : JointOptimal D.A k) :
    D.OrderedPath ((k-3)/4) ∧ D.thirteens.card=(k-3)/4 ∧
      ∀ i, ∃! j : Fin tileBank.length, Congruent (tileBank.get j).toFinset (D.clip i) :=
  Tiling.layout D single_six hk w.1 ((D.joint_tiles hk w.1).mp w)

theorem no_tiling (hk : 7≤k) (a : Optimal D.A k) :
    J k < (maxima D.A).card ↔ ¬ D.Tiling ((k-3)/4) := by
  rw [← D.joint_tiles hk a,JointOptimal,and_iff_right a]
  have := J_le (by omega) a
  omega

theorem tiling_independent {E : World} (hk : 7≤k) (a : Optimal D.A k)
    (g : Congruent D.A E.A) :
    D.Tiling ((k-3)/4) ↔ E.Tiling ((k-3)/4) := by
  rw [← D.joint_tiles hk a,← E.joint_tiles hk (g.convey a)]
  exact ⟨convey_joint g,convey_joint g.symm⟩

theorem defect_vector {i : D.Area} (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures i).D) :
    2^((k-3)%4)*(Branch.X ((k-3)/4+1)).off ≤ 4*(maxima D.A).card :=
  D.defect_floor defect_tables hk a w

theorem defect_gap {i : D.Area} (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures i).D) :
    649*J k < 362*(maxima D.A).card :=
  D.defect_margin defect_tables hk a w

theorem near_optimum (hk : 3≤k) (a : Optimal D.A k)
    (p : 362*(maxima D.A).card≤649*J k) :
    (∀ i, (D.figures i).D=0) ∧ Fintype.card D.Area=2*((k-3)/4)+1 ∧
      D.Binary ∧ D.thirteens.card≤(k-3)/4 ∧ ∀ i, ∀ t ∈ D.joint i, 0≤D.valence i t :=
  D.near_shape defect_tables hk a p

end World

theorem joint_some_matching (hk : 7≤k) : JointOptimal A k ↔
    Optimal A k ∧ ∃ D : World, D.A=A ∧ D.Tiling ((k-3)/4) := by
  constructor
  · intro w
    obtain ⟨M,m⟩ := w.1.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr w.1.1,m⟩
    exact ⟨w.1,D,rfl,(D.joint_tiles hk w.1).mp w⟩
  rintro ⟨a,D,rfl,b⟩
  exact (D.joint_tiles hk a).mpr b

theorem joint_all_matchings (hk : 7≤k) : JointOptimal A k ↔
    Optimal A k ∧ ∀ D : World, D.A=A → D.Tiling ((k-3)/4) := by
  constructor
  · intro w
    refine ⟨w.1,fun D e => ?_⟩
    subst A
    exact (D.joint_tiles hk w.1).mp w
  rintro ⟨a,b⟩
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  exact (D.joint_tiles hk a).mpr (b _ rfl)

end Hex.Honey
