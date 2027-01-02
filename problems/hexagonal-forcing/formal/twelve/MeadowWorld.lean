import DeckLoss
import PollenTarget

/-! The query set is a finite subset of all natural numbers. Small certificates in the table of 32 profiles give necessary conditions even on asymmetric shapes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Meadow
open Panels Pollen Grow Grow.Saddle.Gauge
variable {A B : Finset Pt} {D E : World} {i j k m n : ℕ} {s t : Finset ℕ} {F C : Tests}

def recovers (s : Finset ℕ) :=
  ∀ D E : World, Optimal D.A 10 → Optimal E.A 10 →
    (∀ m ∈ s, readout [] D.A m=readout [] E.A m) →
    D.forkSizes=E.forkSizes

def separates (s : Finset ℕ) :=
  ∀ i ∈ cases32, ∀ j ∈ cases32,
    (∀ m ∈ s, series [] i m=series [] j m) → category i=category j

theorem codes_equal (u : i ∈ cases32) (v : j ∈ cases32)
    (a : OfTree (i+1) D.A) (b : OfTree (j+1) E.A) :
    D.forkSizes=E.forkSizes ↔ category i=category j := by
  obtain ⟨x,f⟩ := Trellis.all a.1
  have r := (linked u a).mpr f
  have q := (Trellis.observed_iff a.1).mpr f
  constructor
  · intro h
    have e := (Trellis.observed_iff b.1).mp (h.symm.trans q)
    exact r.trans ((linked v b).mpr e).symm
  intro h
  exact q.trans ((Trellis.observed_iff b.1).mpr ((linked v b).mp (h.symm.trans r))).symm

theorem exact_criterion : recovers s ↔ separates s := by
  constructor
  · intro h i u j v r
    obtain ⟨A,_,a⟩ := realized u
    obtain ⟨B,_,b⟩ := realized v
    obtain ⟨M,w⟩ := a.1.2.1
    obtain ⟨N,z⟩ := b.1.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,w⟩
    let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,z⟩
    apply (codes_equal (D:=D) (E:=E) u v a b).mp
    apply h D E a.1 b.1
    change ∀ m ∈ s, readout [] A m=readout [] B m
    rwa [on_shape a u,on_shape b v]
  intro h D E x y r
  obtain ⟨i,u,a⟩ := labels_exist x
  obtain ⟨j,v,b⟩ := labels_exist y
  apply (codes_equal u v a b).mpr
  rw [on_shape a u,on_shape b v] at r
  exact h _ u _ v r

end Books.Sections.Policy.Meadow
end Hex.Honey
