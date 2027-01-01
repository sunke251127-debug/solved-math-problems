import RosetteTwin
import RosettePart0
import RosettePart2
import RosettePart4
import RosettePart6
import RosettePart8
import RosettePart10
import RosettePart12
import RosettePart14
import RosettePart16
import RosettePart18
import RosettePart20

/-! A matching badge exists for every layout with all required clearances. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem double_ok : tripods.all double=true := by
  change (((tripods.drop 0).take 2) ++ ((tripods.drop 2).take 2) ++ ((tripods.drop 4).take 2) ++ ((tripods.drop 6).take 2) ++ ((tripods.drop 8).take 2) ++ ((tripods.drop 10).take 2) ++ ((tripods.drop 12).take 2) ++ ((tripods.drop 14).take 2) ++ ((tripods.drop 16).take 2) ++ ((tripods.drop 18).take 2) ++ ((tripods.drop 20).take 2)).all double=true
  simp only [List.all_append,chunk0,chunk2,chunk4,chunk6,chunk8,chunk10,chunk12,chunk14,chunk16,chunk18,chunk20,Bool.and_self]

variable {X Y : List Pt} {K : List Badge} {R : Link} {S : Triple}

theorem choose (h : K.any (kept X Y)=true) :
    ∃ b ∈ K, (∀ x ∈ b.hint, x ∈ X++Y) ∧
      (∀ x ∈ b.room, x ∈ X) ∧ (∀ x ∈ b.arms, x ∈ Y) := by
  obtain ⟨b,m,e⟩ := List.any_eq_true.mp h
  have r := Bool.and_eq_true_iff.mp e
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp r.1
  exact ⟨b,m,fun x w => of_decide_eq_true (List.all_eq_true.mp c x w),
    fun x w => of_decide_eq_true (List.all_eq_true.mp d x w),
    fun x w => of_decide_eq_true (List.all_eq_true.mp r.2 x w)⟩

theorem one (d : R ∈ bridges) (h : X ∈ stubs)
    (w : fence (X.map R.side.pose.map) R.room R.side=true) :
    short.any (kept (beyond R.room) (X.map R.side.pose.map))=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp single_ok R d) X h
  simp only [w,ite_true] at b
  exact b

theorem two (d : S ∈ tripods) (h : X ∈ stubs) (g : Y ∈ stubs)
    (w : fence (X.map S.west.pose.map) S.room S.west=true)
    (v : fence (Y.map S.east.pose.map) S.room S.east=true)
    (z : apart (X.map S.west.pose.map) (Y.map S.east.pose.map)=true) :
    long.any (kept (beyond S.room)
      (X.map S.west.pose.map ++ Y.map S.east.pose.map))=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp double_ok S d) X h) Y g
  simp only [w,v,z,Bool.and_self,ite_true] at b
  exact b

end Grow.Rosette
end Hex.Honey
