import LongResult
import WideResult
import CenterHue

/-! Where the 651 joint minimizers occur among all 35,561 classes.
The groups are defined by the geometry of the two central contacts. -/
namespace Hex.Honey.Grow
open Finset Charge World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem shared_centers11 :
    Overlap Span3002x3.family Span3003x3.family class11c0p02 class11c0p03 274 377 := by
  have ne : class11c0p02 ≠ class11c0p03 :=
    fun h => (by decide +kernel : class11c0p02.east≠class11c0p03.east) (congrArg CenterCase.east h)
  refine intersection_counts case_table11 (List.mem_cons.mpr (.inr List.mem_cons_self))
    (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr List.mem_cons_self))))
    ne Span3002x3.test Span3003x3.test unique_long11 Span3002x3.size Span3003x3.size
    complete_joint11 ?_
  intro D a
  apply D.recover_span a.1 ((D.joint_sites_of heavy_tables defect_tables (by decide) a.1).mp a)
    (D.assembly11 a).2
  intro p m
  simp only [longSeats3x0,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,rfl,rfl,Span3002x3.cover⟩
  exact .inr ⟨rfl,rfl,rfl,Span3003x3.cover⟩

theorem joint_only11 (A : Finset Pt) (a : JointOptimal A 11)
    (r : CenterCase) (h : r ∈ cases11) (p : r.Family A) :
    r=class11c0p02 ∨ r=class11c0p03 := by
  rcases shared_centers11.all A a with x|x
  · exact .inl (case_table11.distinct h (List.mem_cons.mpr (.inr List.mem_cons_self)) p x)
  exact .inr (case_table11.distinct h
    (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr List.mem_cons_self)))) p x)

theorem shared_counts11 :
    (∃ f : Fin 274 → Finset Pt, Represents class11c0p02.Shared f) ∧
    ∃ f : Fin 377 → Finset Pt, Represents class11c0p03.Shared f :=
  ⟨shared_centers11.left,shared_centers11.right⟩

theorem by_hue11 :
    (∃ f : Fin 13881 → Finset Pt, Represents (HueGroup true) f) ∧
    ∃ f : Fin 21680 → Finset Pt, Represents (HueGroup false) f :=
  ⟨case_table11.hue_count true (by decide +kernel),
    case_table11.hue_count false (by decide +kernel)⟩

theorem joint_diff11 (A : Finset Pt) (a : JointOptimal A 11) : HueGroup false A := by
  apply (case_table11.hue false A).mp
  rcases shared_centers11.all A a with h|h
  · exact ⟨class11c0p02,List.mem_cons.mpr (.inr List.mem_cons_self),by decide +kernel,h⟩
  exact ⟨class11c0p03,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr List.mem_cons_self))),
    by decide +kernel,h⟩

def baseFamily11 (X : List Pt) := FilterCases cases11 (fun r => r.base == X)

theorem by_base11 :
    (∃ f : Fin 10594 → Finset Pt, Represents (baseFamily11 best3_0) f) ∧
    (∃ f : Fin 19521 → Finset Pt, Represents (baseFamily11 best3_1) f) ∧
    (∃ f : Fin 0 → Finset Pt, Represents (baseFamily11 best3_2) f) ∧
    ∃ f : Fin 5446 → Finset Pt, Represents (baseFamily11 best3_3) f :=
  ⟨case_table11.group (fun r => r.base == best3_0) (by decide +kernel),
    case_table11.group (fun r => r.base == best3_1) (by decide +kernel),
    case_table11.group (fun r => r.base == best3_2) (by decide +kernel),
    case_table11.group (fun r => r.base == best3_3) (by decide +kernel)⟩

end Hex.Honey.Grow
