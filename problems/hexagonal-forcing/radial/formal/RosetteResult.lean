import FanMass
import RosetteNormal

/-! The rigidity conclusion applies to every realization of a conflicting complete table. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
open Grow.Rosette

theorem normal_exists (l : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameSizes D E) (s : D.forkSizes≠E.forkSizes) :
    ∃! X, Normalized D.A k X := by
  have u := least_possible l (show Ambiguous k from ⟨D,E,a,b,g,s⟩)
  have d : 3≤k := by omega
  have w := g.dull a b d d s
  obtain ⟨r,f⟩ := has_core d a w
  obtain ⟨_,_,y,_⟩ := w.pass a d
  obtain ⟨x,y,z,i,_,_,o⟩ := f.profile g b s y
  obtain ⟨c,F,e,t⟩ := f.canonical i o
  have p : Normalized D.A k (D.A.image F.inverse.f) :=
    ⟨D,r,c,F,rfl,⟨f,e,t⟩,rfl⟩
  exact ⟨_,p,fun _ q => q.unique p⟩

theorem asymmetric (l : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameSizes D E) (s : D.forkSizes≠E.forkSizes)
    {c : Bool} {G : Chart c} (w : D.A=D.A.image G.f) :
    ∀ x, G.f x=x := by
  obtain ⟨_,p,_⟩ := normal_exists l a b g s
  exact p.rigid w

theorem normal_for_record (l : 1≤k) (f : AmbiguousRecord k Z T) (a : Optimal D.A k)
    (q : ∀ m, (Shores.read D.A m).card=Radial.query m T) :
    ∃! X, Normalized D.A k X := by
  obtain ⟨B,C,b,c,g,s,_,r⟩ := f
  have u : SameSizes D B :=
    ⟨a.2.2.2.trans b.2.2.2.symm,fun m => (q m).trans (r m).symm⟩
  by_cases t : D.forkSizes=B.forkSizes
  · have v : SameSizes D C :=
      ⟨a.2.2.2.trans c.2.2.2.symm,fun m => (u.2 m).trans (g.2 m)⟩
    exact normal_exists l a c v (by rwa [t])
  exact normal_exists l a b u t

theorem every_record_rigid (l : 1≤k) (f : AmbiguousRecord k Z T) (a : Optimal D.A k)
    (q : ∀ m, (Shores.read D.A m).card=Radial.query m T)
    (g : Pose) (w : D.A=D.A.image g.map) : ∀ x, g.map x=x := by
  obtain ⟨_,p,_⟩ := normal_for_record l f a q
  rw [← funext g.action] at w ⊢
  exact p.rigid w

end Forests
end Hex.Honey
