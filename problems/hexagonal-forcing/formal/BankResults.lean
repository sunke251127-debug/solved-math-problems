import Rows5
import Rows7
import Bank5
import Bank7

/-! Precise conclusions on the verified families, followed by the
implications of covering every optimum. -/
namespace Hex.Honey.Grow
open Finset

theorem summary5 : Summary bank5 5 232 rows5 := summarize5 bank5_ok
theorem summary7 : Summary bank7 7 167 rows7 := summarize7 bank7_ok

theorem kinds_count : (kinds bank5).length=36 ∧ (kinds bank7).length=10 :=
  ⟨summary5.size.trans limits5.1,summary7.size.trans limits7.1⟩

theorem largest_groups :
    Witnesses (slice bank5 2516) 5 42 ∧ Witnesses (slice bank5 1040) 5 42 ∧
    Witnesses (slice bank7 65088) 7 28 :=
  ⟨(summary5.row (by decide)).1,(summary5.row (by decide)).1,(summary7.row (by decide)).1⟩

theorem minimum_groups :
    Witnesses (slice bank5 256) 5 4 ∧ Witnesses (slice bank7 26880) 7 17 :=
  ⟨(summary5.row limits5.2.1).1,(summary7.row limits7.2.1).1⟩

theorem complete5_of (c : ∀ A, Optimal A 5 → Within (stock bank5) A) :
    Catalogue (stock bank5) 5 232 ∧ J 5=256 ∧ JointCatalogue (stock (slice bank5 256)) 5 4 :=
  ⟨bank5_ok.complete c,summary5.global c limits5.2.1
    (fun w r => (limits5.2.2.2.1 w r).1) (by decide) (by decide)⟩

theorem complete7_of (c : ∀ A, Optimal A 7 → Within (stock bank7) A) :
    Catalogue (stock bank7) 7 167 ∧ J 7=26880 ∧ JointCatalogue (stock (slice bank7 26880)) 7 17 :=
  ⟨bank7_ok.complete c,summary7.global c limits7.2.1
    (fun w r => (limits7.2.2.2.1 w r).1) (by decide) (by decide)⟩

end Hex.Honey.Grow
