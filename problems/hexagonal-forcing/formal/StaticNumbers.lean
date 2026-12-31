import RouteEquiv
import LightSignals

/-! Per-region geometry and slack do not change when we change the matching. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 120000
variable (D E : World)

theorem tag_raw (i : D.Area) (t : D.Gate) (p : Pt) :
    t ∈ (D.sector i).tags p ↔ 0 < degreeA (D.terminals.set t) p :=
  (D.sector i).tag

theorem intrinsic_tags (e : D.A=E.A) (i : D.Area) (p : Pt) :
    ((E.sector (D.areaEquiv E e i)).tags p).card=((D.sector i).tags p).card := by
  symm
  refine card_equiv (D.gateEquiv E e) (fun t => ?_)
  rw [D.tag_raw,E.tag_raw,D.intrinsic_rooms]

theorem inside_raw (i : D.Area) (p : Pt) (n : ℕ) :
    p ∈ (D.sector i).layer n ↔ p ∈ i.val ∧ ((D.sector i).tags p).card=n :=
  (D.sector i).at_layer

theorem intrinsic_layer (e : D.A=E.A) (i : D.Area) (n : ℕ) :
    (E.sector (D.areaEquiv E e i)).layer n=(D.sector i).layer n := by
  ext p
  rw [D.inside_raw,E.inside_raw,D.intrinsic_tags,D.area_fixed]

theorem intrinsic_q (e : D.A=E.A) (i : D.Area) :
    (E.sector (D.areaEquiv E e i)).qnum=(D.sector i).qnum :=
  (card_equiv (D.gateEquiv E e) (fun t => (D.near_equiv E e i t).symm)).symm

private theorem region_unique {a b : Region}
    (x : a.x=b.x) (y : a.y=b.y) (z : a.z=b.z) (q : a.q=b.q) : a=b := by
  cases a; cases b; rw [Region.mk.injEq]
  exact ⟨x,y,z,q⟩

theorem intrinsic_figures (e : D.A=E.A) (i : D.Area) :
    E.figures (D.areaEquiv E e i)=D.figures i := by
  apply region_unique
  · exact congrArg Finset.card (D.intrinsic_layer E e i 1)
  · exact congrArg Finset.card (D.intrinsic_layer E e i 2)
  · exact congrArg Finset.card (D.intrinsic_layer E e i 0)
  exact D.intrinsic_q E e i

theorem intrinsic_hubs (e : D.A=E.A) (i : D.Area) :
    D.areaEquiv E e i ∈ E.hubs ↔ i ∈ D.hubs := by
  rw [E.atHub,D.atHub,D.intrinsic_figures]

theorem intrinsic_gap (e : D.A=E.A) (i : D.Area) :
    E.gap (D.areaEquiv E e i)=D.gap i := by
  rw [gap,gap,D.intrinsic_figures,D.intrinsic_target]

theorem intrinsic_fee (e : D.A=E.A) (i : D.Area) :
    E.fee (D.areaEquiv E e i)=D.fee i :=
  congrArg Int.toNat (D.intrinsic_gap E e i)

end Hex.Honey.World
