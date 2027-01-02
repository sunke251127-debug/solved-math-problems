import ShoreExact
import CutTotals

/-! A side is uniquely determined by its incidence, and conversely. Recover its entire cell set without a decomposition. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

open Books.Sections
variable {i j : D.Area} {t u : D.Gate} {m : ℕ}

noncomputable def read (A : Finset Pt) (m : ℕ) :=
  A.powerset.filter (fun U => U.card=m ∧ ∃ p, Side A p U)

theorem mem_read : U ∈ read A m ↔ U.card=m ∧ ∃ p, Side A p U := by
  rw [read,mem_filter,mem_powerset]
  exact ⟨And.right,fun w => ⟨w.2.choose_spec.sub,w⟩⟩

theorem Inc.same (hk : 3≤k) (a : Optimal D.A k)
    (b : Inc D i t p U) (e : Inc D i t q V) : p=q ∧ U=V := by
  obtain ⟨x,m,f⟩ := b.2.1
  obtain ⟨y,l,g⟩ := e.2.1
  have d := (D.sector i).unique_touch (i:=t) (D.optimal_compact hk a i)
    (in_contact.mpr ⟨b.1,x,m,f⟩) (in_contact.mpr ⟨e.1,y,l,g⟩)
  subst q
  have u := b.side hk a
  have v := e.side hk a
  obtain ⟨_,_,R,S,c,rfl⟩ := b
  obtain ⟨_,_,W,Z,w,rfl⟩ := e
  exact ⟨rfl,u.equal v (D.shore_ends c m) (D.shore_ends w m)⟩

theorem Inc.exists_at (h : i ∈ D.adjacentAreas t) (l : Holds D i t m) :
    ∃ p U, Inc D i t p U ∧ U.card=m := by
  obtain ⟨R,S,b,z⟩ := l
  obtain ⟨p,n,x,e,d⟩ := (D.split.adj i t).mp ((D.split.at_i i t).mp (D.at_area.mp h))
  exact ⟨p,_,⟨n,⟨x,e,d⟩,R,S,b,rfl⟩,z⟩

def Fits (D : World) (i : D.Area) (t : D.Gate) (U : Finset Pt) := ∃ p, Inc D i t p U

theorem Fits.unique (hk : 3≤k) (a : Optimal D.A k)
    (b : Fits D i t U) (e : Fits D j u U) : i=j ∧ t=u := by
  obtain ⟨p,g⟩ := b
  obtain ⟨q,h⟩ := e
  have v := (g.side hk a).pin_eq (h.side hk a)
  subst q
  exact g.unique h

theorem Fits.holds (b : Fits D i t U) (s : U.card=m) : Holds D i t m := by
  obtain ⟨_,_,_,R,S,h,rfl⟩ := b
  exact ⟨R,S,h,s⟩

theorem Fits.one (hk : 3≤k) (a : Optimal D.A k) (r : U ∈ read D.A m) :
    (∑ t, ∑ i ∈ D.adjacentAreas t, if Fits D i t U then 1 else 0)=1 := by
  obtain ⟨_,p,s⟩ := mem_read.mp r
  obtain ⟨i,t,e⟩ := (side_iff hk a).mp s
  have h : Fits D i t U := ⟨_,e⟩
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rw [sum_eq_single_of_mem i e.member,if_pos h]
    exact fun j _ d => if_neg (fun m => d (Fits.unique hk a m h).1)
  intro u _ d
  exact sum_eq_zero fun j _ => if_neg (fun m => d (Fits.unique hk a m h).2)

end Shores

end Hex.Honey
