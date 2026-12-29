import SpanCover
import BandPair
import TripletTables

/-! From geometric coverage and local elimination to exact
multiplicities. Membership in a group forces its whole histogram. -/
namespace Hex.Honey.Grow
open Finset Charge World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {S T Z : Stock} {v u : List ℤ} {A : Finset Pt}
variable {k c m n d p e : ℕ}

structure SpanBook (d p e k c n : ℕ) (S : Stock) (v : List ℤ) : Prop where
  table : IdentifiesList S v k
  size : v.length=n
  count : Less c S
  cover : CoversSpan d p e S

theorem eleven_only (H : HeavyTables) (Z : DefectTables) (s : SingleSix)
    (x : SpanBook 0 0 0 11 c n S v) (a : JointOptimal A 11) :
    Within S A ∧ frequency A=readout 11 [0,0,0] := by
  obtain ⟨M,t⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,t⟩
  have b := (D.joint_sites_of H Z (by decide) a.1).mp a
  obtain ⟨d,p,e,h,_,q⟩ := D.triplet_reading (by decide) (by decide) a.1 b
  obtain ⟨rfl,rfl,rfl⟩ := (show d=0 ∧ p=0 ∧ e=0 by omega)
  exact ⟨x.cover D a.1 b q,D.reading_law s (by decide) a.1 b q⟩

theorem divide_eleven (H : HeavyTables) (Z : DefectTables) (s : SingleSix)
    (z : c≤J 11) (x : SpanBook 0 0 0 11 c n S v) (nd : v.Nodup) :
    JointCatalogue S 11 n ∧ jointMultiplicity 11 (readout 11 [0,0,0])=n := by
  have w : JointCatalogue S 11 n :=
    x.table.joint nd x.size (by decide) (x.count.weaken z)
      (fun _ a => (eleven_only H Z s x a).1)
  refine ⟨w,x.table.count_band nd x.size ?_⟩
  intro A
  rw [w.covers]
  exact ⟨fun h => ⟨h,(eleven_only H Z s x h).2⟩,And.left⟩

theorem divide_twelve (H : HeavyTables) (Z : DefectTables) (s : SingleSix)
    (z : c≤J 12) (x : SpanBook 1 0 0 12 c n S v) (y : SpanBook 0 1 0 12 c m T u)
    (nd : (v++u).Nodup) :
    TwoBands 12 S T (readout 12 [1,0,0]) (readout 12 [0,1,0]) n m := by
  refine two_bands x.table y.table nd x.size y.size (by decide)
    (x.count.weaken z) (y.count.weaken z) two_twelve ?_
  intro A a
  obtain ⟨M,t⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,t⟩
  have b := (D.joint_sites_of H Z (by decide) a.1).mp a
  obtain ⟨d,p,e,h,l,q⟩ := D.triplet_reading (by decide) (by decide) a.1 b
  have o : d=1 ∧ p=0 ∧ e=0 ∨ d=0 ∧ p=1 ∧ e=0 := by omega
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨x.cover D a.1 b q,D.reading_law s (by decide) a.1 b q⟩
  exact .inr ⟨y.cover D a.1 b q,D.reading_law s (by decide) a.1 b q⟩

end Hex.Honey.Grow
