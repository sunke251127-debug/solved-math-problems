import ContactEquiv
import LightSignals

/-! Intrinsic retraction, signed mass and local charges.
Use two-valued tests to eliminate all choices of representatives. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 120000
variable (D E : World)

theorem variation_transfer (e : D.A=E.A) (i : D.Area) {f g : E.Block → Bool}
    (v : E.Variation f g (D.areaEquiv E e i)) :
    D.Variation (f ∘ D.blockEquiv E e) (g ∘ D.blockEquiv E e) i := by
  constructor
  · exact fun b m => v.1 _ ((D.sites_equiv E e i b).mpr m)
  intro j n b m u h
  exact v.2 _ ((D.areaEquiv E e).injective.ne n)
    _ ((D.sites_equiv E e j b).mpr m) _ ((D.sites_equiv E e j u).mpr h)

theorem intrinsic_route (e : D.A=E.A) (i : D.Area) (x : D.Block) :
    D.blockEquiv E e (D.route i x)=E.route (D.areaEquiv E e i) (D.blockEquiv E e x) := by
  let y := E.route (D.areaEquiv E e i) (D.blockEquiv E e x)
  let f := fun b : E.Block => decide (b=y)
  have h : f y=f (D.blockEquiv E e (D.route i x)) :=
    D.via_site (D.variation_transfer E e i (E.retract _ f)) x
  exact of_decide_eq_true (h.symm.trans (decide_eq_true (rfl : y=y)))

theorem routed_count (e : D.A=E.A) (i : D.Area) (b : D.Block) (c : Bool) :
    (∑ x ∈ D.starts c, if D.route i x=b then (1:ℤ) else 0)=
      ∑ x ∈ E.starts c, if E.route (D.areaEquiv E e i) x=D.blockEquiv E e b then (1:ℤ) else 0 := by
  refine sum_equiv (D.blockEquiv E e) (fun x => (D.starts_equiv E e c x).symm) ?_
  intro x _
  simp only [← D.intrinsic_route,(D.blockEquiv E e).injective.eq_iff]

theorem intrinsic_flux (e : D.A=E.A) (i : D.Area) (b : D.Block) :
    E.flux (D.areaEquiv E e i) (D.blockEquiv E e b)=D.flux i b := by
  rw [flux,flux,D.routed_count E e i b true,D.routed_count E e i b false]

theorem intrinsic_weight (e : D.A=E.A) (c : Bool) (i : D.Area) (b : D.Block) :
    E.weight c (D.areaEquiv E e i) (D.blockEquiv E e b)=D.weight c i b := by
  rw [weight,weight,D.intrinsic_flux]

theorem intrinsic_target (e : D.A=E.A) (i : D.Area) :
    E.target (D.areaEquiv E e i)=D.target i := by
  symm
  exact sum_equiv (D.blockEquiv E e) (fun b => (D.ports_equiv E e true i b).symm)
    (fun b _ => (D.intrinsic_weight E e true i b).symm)

end Hex.Honey.World
