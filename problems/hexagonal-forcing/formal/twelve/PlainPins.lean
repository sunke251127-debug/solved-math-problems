import PinUniqueArea
import RigidTrines

/-! One-sided extensions of the two binary seeds are asymmetric once at least one new block has been attached. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Frontier Grow
variable {h l m u : ℕ} {R : Matrix m} {o p : Pt}
variable {T : QuotientData h l m u} {L : List Pt}

theorem simple_bar (c : TrineCopy T L R o D) (hk : 3≤k) (a : Optimal D.A k)
    (v : ListedRegion L R T.block o [p]) (t : CutTest L o p) (r : L.length<H k) :
    Asymmetric D.A := by
  obtain ⟨i,y⟩ := c.entire_region v
  refine off_balance hk a (j:=i) (by simpa only [List.toFinset_cons,List.toFinset_nil,
    insert_empty_eq] using y) t ?_ (fun x m => c.inside x (c.original m)) ?_
  · intro z b h
    have w := c.left z b h
    rw [c.sites] at w
    exact List.mem_toFinset.mp w
  rw [a.2.2.2]
  exact r

open TrineW5x2 in
theorem plain5 (j : ℕ) (v : 0<j) :
    ∃ A, Optimal A (5+4*j) ∧ ShowsMode A 0 0 0 ∧ Asymmetric A := by
  obtain ⟨D,a,c⟩ := seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤5+4*j := by omega
  obtain ⟨r,b,z⟩ := c.panel hk a central_region central_size central_contacts
  have p : 0<(D.figures r).D := by rw [b];decide
  have w : CutTest layout exitAt (6,16) := by unfold CutTest;decide +kernel
  refine ⟨_,a,⟨D,rfl,D.plain_panel hk a p z⟩,simple_bar c hk a central_region w ?_⟩
  rw [show layout.length=40 by decide +kernel,(main_result.2.2 _ (by omega)).1]
  omega

open TrineW6x2 in
theorem plain6 (j : ℕ) (v : 0<j) :
    ∃ A, Optimal A (6+4*j) ∧ ShowsMode A 0 0 0 ∧ Asymmetric A := by
  obtain ⟨D,a,c⟩ := seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤6+4*j := by omega
  obtain ⟨r,b,z⟩ := c.panel hk a central_region central_size central_contacts
  have p : 0<(D.figures r).D := by rw [b];decide
  have w : CutTest layout exitAt (7,10) := by unfold CutTest;decide +kernel
  refine ⟨_,a,⟨D,rfl,D.plain_panel hk a p z⟩,simple_bar c hk a central_region w ?_⟩
  rw [show layout.length=49 by decide +kernel,(main_result.2.2 _ (by omega)).1]
  omega

end Ternary

end Hex.Honey
