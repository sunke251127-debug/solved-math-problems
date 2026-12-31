import OutpostCheck0
import OutpostCheck1
import OutpostCheck2
import OutpostCheck3
import OutpostCheck4
import OutpostCheck5
import OutpostCheck6
import OutpostCheck7
import OutpostCheck8
import OutpostCheck9
import OutpostCheck10
/-! Small sets of forced occupied cells for the two types of terminals incident to the center. Only the implications of these finite covers are used. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
open Seat
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

theorem three_ok : tripods.all fork=true := by
  change (((tripods.drop 0).take 2) ++ ((tripods.drop 2).take 2) ++ ((tripods.drop 4).take 2) ++ ((tripods.drop 6).take 2) ++ ((tripods.drop 8).take 2) ++ ((tripods.drop 10).take 2) ++ ((tripods.drop 12).take 2) ++ ((tripods.drop 14).take 2) ++ ((tripods.drop 16).take 2) ++ ((tripods.drop 18).take 2) ++ ((tripods.drop 20).take 2)).all fork=true
  simp only [List.all_append,chunk0,chunk2,chunk4,chunk6,chunk8,chunk10,chunk12,chunk14,chunk16,chunk18,chunk20,Bool.and_self]

variable {X Y : List Pt} {T : Stock} {R : Link} {S : Triple}

theorem hit_kept {P : Pt → Prop} (v : hits T X=true) (h : ∀ x ∈ X, P x) :
    ∃ V ∈ T, ∀ x ∈ V, P x := by
  obtain ⟨V,m,e⟩ := List.any_eq_true.mp v
  exact ⟨V,m,fun x w => h x (of_decide_eq_true (List.all_eq_true.mp e x w))⟩

theorem binary (d : R ∈ bridges) (h : X ∈ stubs)
    (w : fence (X.map R.side.pose.map) R.room R.side=true) :
    hits twins (beyond R.room ++ X.map R.side.pose.map)=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp two_ok R d) X h
  simp only [w,ite_true] at b
  exact b

theorem ternary (d : S ∈ tripods) (h : X ∈ stubs) (g : Y ∈ stubs)
    (w : fence (X.map S.west.pose.map) S.room S.west=true)
    (v : fence (Y.map S.east.pose.map) S.room S.east=true)
    (z : apart (X.map S.west.pose.map) (Y.map S.east.pose.map)=true) :
    hits threes (beyond S.room ++ X.map S.west.pose.map ++ Y.map S.east.pose.map)=true := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp three_ok S d) X h) Y g
  simp only [w,v,z,Bool.and_self,ite_true] at b
  exact b

end Grow.Outpost
end Hex.Honey
