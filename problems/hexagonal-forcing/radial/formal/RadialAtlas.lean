import RadialDouble
import RadialExcess
import CinderOrder

/-! Classify the pairs of triples from actual drawings and identify the actual completions of a four-entry record having no residue 22. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Five.Hearth
variable {U V : Multiset ℕ} {q : ℕ}

def Occurs (k : ℕ) (F : Multiset (Multiset ℕ)) :=
  ∃ D : World, Optimal D.A k ∧ D.forkSizes=F

def Recorded (k : ℕ) (Z : Multiset ℕ) (F : Multiset (Multiset ℕ)) :=
  ∃ D : World, Optimal D.A k ∧ Seen D.A Z ∧ D.forkSizes=F

theorem Report.occurs {A : Finset Pt} (a : Report A k T F) : Occurs k F := by
  obtain ⟨D,_,p,e⟩ := a.witness
  exact ⟨D,p,e⟩

theorem pairs_iff (d : 1≤k) (c : F.card=2) :
    Occurs k F ↔ ∃ n q U V, k=degree n ∧ Profile (cells n) n q U V ∧ F=U ::ₘ V ::ₘ 0 := by
  constructor
  · rintro ⟨D,o,rfl⟩
    have h : (D.forks 3).card=2 := by
      rw [forkSizes,Multiset.card_map] at c
      exact c
    have l : 3≤k := by
      by_contra! r
      rw [(D.low_forks o d (by omega)).1,card_empty] at h
      contradiction
    obtain ⟨t,s,m,r⟩ := Finset.card_eq_two.mp h
    have v : t ∈ D.forks 3 := by rw [r];simp
    have w : s ∈ D.forks 3 := by rw [r];simp
    obtain ⟨n,j,e,_,_,p⟩ := actual l o v w m
    refine ⟨n,_,_,_,e,p,?_⟩
    rw [forkSizes,r,insert_val_of_notMem (show t ∉ ({s} : Finset D.Gate) by simp [m])]
    rfl
  rintro ⟨n,q,U,V,rfl,p,rfl⟩
  obtain ⟨A,T,a⟩ := realize_pair p
  exact a.occurs

theorem realize_fits (p : Shores.Five.Fits n x y z) :
    Recorded (degree n) (Shores.Five.trace (cells n) x y z) (signature (cells n) x y z) := by
  have m : Many n x y (x+y) z := by
    unfold Many
    unfold Shores.Five.Fits at p
    omega
  obtain ⟨A,T,a⟩ := many_rays m
  obtain ⟨D,_,o,g⟩ := a.witness
  have l : D.A.card=cells n := o.2.2.2.trans
    (Shores.Five.area (by unfold Shores.Five.Fits at p;omega))
  have s : D.forkSizes=signature D.A.card x y z := by rw [l];exact g
  refine ⟨D,o,?_,g⟩
  rw [← l]
  exact trace_seen a.low o p l s

theorem listing_iff (d : 3≤k) (c : Z.card=4) (e : ∀ i ∈ Z, i%35≠22) :
    Recorded k Z F ↔ ∃ n, k=degree n ∧ Listing n Z F := by
  constructor
  · rintro ⟨D,o,z,rfl⟩
    have b : D.Dull := by
      refine ⟨z.total.trans c,?_⟩
      rintro ⟨m,h,r⟩
      rw [z m] at h
      exact e m (Multiset.count_pos.mp h) r
    obtain ⟨n,w,l,_⟩ := observed_form d o b
    exact ⟨n,w,compatible d b l z ⟨rfl,fun _ => rfl⟩ o⟩
  rintro ⟨n,rfl,x,y,z,p,rfl,rfl⟩
  exact realize_fits p

end Radial
end Hex.Honey
