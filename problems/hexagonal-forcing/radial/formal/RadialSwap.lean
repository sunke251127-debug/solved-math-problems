import RadialFive
import RadialExcess

/-! Every admissible positive triple gives a pair of actual optimal systems, with the predicted complete histogram, opposite-size excesses and distinct ternary groups. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}

theorem realization (a : 0<x) (b : 0<y) (c : 0<z)
    (s : k=degree (total x y z)) (l : h=cells (total x y z)) :
    ∃ A, Report A k (measurements h x y z) (signature h x y z) := by
  have p : x+y+(x+y)+z+(x+z)=total x y z := by unfold total;omega
  obtain ⟨A,f⟩ := five_rays a b (u:=x+y) (by omega) c (w:=x+z) (by omega)
    (s.trans (congrArg degree p.symm)) (l.trans (congrArg cells p.symm))
  unfold fiveMass at f
  rw [p] at f
  exact ⟨A,f⟩

theorem Report.agree {L : Multiset (Multiset ℕ)} (c : Report D.A k T F)
    (b : Report E.A k T L) : SameSizes D E := by
  exact ⟨c.opt.2.2.2.trans b.opt.2.2.2.symm,fun m => (c.sides m).trans (b.sides m).symm⟩

def Conflict (k : ℕ) (Z : Multiset ℕ) :=
  ∃ D E : World, Optimal D.A k ∧ Optimal E.A k ∧ SameSizes D E ∧
    D.forkSizes≠E.forkSizes ∧ Seen D.A Z

theorem make_conflict (p : Possible k Z) : Conflict k Z := by
  obtain ⟨x,y,z,r,rfl,rfl⟩ := p
  have a : 0<z := lt_trans r.2.1 r.2.2
  have b : 1≤total x y z := by unfold total;omega
  have l := Shores.Five.area b
  obtain ⟨A,f⟩ := realization r.1 r.2.1 a rfl l
  obtain ⟨B,g⟩ := realization r.1 a r.2.1 (congrArg degree flip_total.symm)
    (l.trans (congrArg cells flip_total.symm))
  obtain ⟨D,rfl,_⟩ := f.good.world
  obtain ⟨E,rfl,_⟩ := g.good.world
  rw [table_swap _ x z y] at g
  refine ⟨D,E,f.opt,g.opt,f.agree g,?_,?_⟩
  · rw [f.grouped,g.grouped]
    exact not_equal r l
  have q : Shores.Five.Fits (total x y z) x y z := by
    unfold Shores.Five.Fits total
    unfold Shores.Five.Valid at r
    omega
  rw [← f.opt.2.2.2]
  exact trace_seen f.low f.opt q (f.opt.2.2.2.trans l) (by rw [f.opt.2.2.2];exact f.grouped)

theorem conflict_iff (d : 1≤k) : Conflict k Z ↔ Possible k Z := by
  refine ⟨?_,make_conflict⟩
  rintro ⟨D,E,a,b,g,s,w⟩
  obtain ⟨L,c,t⟩ := parameter d a b g s
  rwa [w.unique c]

theorem orders_iff (d : 1≤k) :
    Ambiguous k ↔ k=38 ∨ (46≤k ∧ k%4=2) := by
  refine ⟨necessary_order d,?_⟩
  intro h
  obtain ⟨x,y,z,v,e⟩ := parameters_iff.mpr h
  obtain ⟨D,E,a,b,g,n,_⟩ := make_conflict
    (show Possible k (Shores.Five.trace (H k) x y z) from ⟨x,y,z,v,e,rfl⟩)
  exact ⟨D,E,a,b,g,n⟩

theorem conflict_count (d : 9≤n) (b : n≠10) :
    (choices n).card=qcount n ∧ ∀ Z, Z ∈ choices n ↔ Conflict (degree n) Z := by
  obtain ⟨c,m⟩ := choices_count d b
  exact ⟨c,fun Z => (m Z).trans (conflict_iff (by unfold degree;omega)).symm⟩

end Radial
end Hex.Honey
