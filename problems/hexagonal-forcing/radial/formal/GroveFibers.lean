import GroveCounts
import FanChoices

/-! The excess is uniquely determined by the entire record. Bound each separate fibre and sum without overlap. -/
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
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

theorem AmbiguousRecord.delta (p : AmbiguousRecord k Z T) (j : ℕ) :
    Z.count j=if 0<j ∧ j<H k then T.count j-T.count (H k-j) else 0 := by
  obtain ⟨D,E,a,_,_,_,d,r⟩ := p
  rw [← d,Shores.Delta.excess,r,r,query_shift,query_shift,a.2.2.2]

theorem AmbiguousRecord.unique (p : AmbiguousRecord k Z T)
    (q : AmbiguousRecord k M T) : Z=M := by
  ext j
  rw [p.delta,q.delta]

noncomputable def fiber (n : ℕ) (Z : Multiset ℕ) :=
  (census n).filter (AmbiguousRecord (degree n) Z)

theorem fiber_in : T ∈ fiber n Z ↔ AmbiguousRecord (degree n) Z T := by
  rw [fiber,mem_filter]
  exact ⟨And.right,fun p => ⟨census_in.mpr ⟨Z,p⟩,p⟩⟩

theorem fiber_bound (r : Shores.Five.Valid x y z) (e : n=total x y z) :
    (x+z+1)/2≤(fiber n (Shores.Five.trace (cells n) x y z)).card := by
  rw [← family_size n x y z]
  exact card_le_card (fun _ m => fiber_in.mpr (family_in r e m))

theorem fiber_floor (g : Radial.Conflict (degree n) Z) :
    2≤(fiber n Z).card ∧ (n+7)/8≤(fiber n Z).card := by
  obtain ⟨x,y,z,v,s,rfl⟩ := (Radial.conflict_iff (by unfold degree;omega)).mp g
  have e : n=total x y z := by unfold degree at s;omega
  have p := v
  unfold Shores.Five.Valid at p
  have t := e
  unfold total at t
  rw [Shores.Five.area (by omega)]
  have := fiber_bound v e
  omega

theorem fiber_disjoint (n : ℕ) (s : Z≠M) : Disjoint (fiber n Z) (fiber n M) := by
  apply disjoint_left.mpr
  intro t u v
  exact s ((fiber_in.mp u).unique (fiber_in.mp v))

theorem census_sum (p : 9≤n) (g : n≠10) :
    (census n).card=∑ Z ∈ choices n, (fiber n Z).card := by
  have f := (Radial.conflict_count p g).2
  have e : census n=(choices n).biUnion (fiber n) := by
    ext T
    rw [census_in,mem_biUnion]
    constructor
    · rintro ⟨Z,h⟩
      exact ⟨Z,(f _).mpr h.conflict,fiber_in.mpr h⟩
    rintro ⟨Z,_,h⟩
    exact ⟨Z,fiber_in.mp h⟩
  rw [e,card_biUnion]
  exact fun _ _ _ _ m => fiber_disjoint n m

theorem census_floor (p : 9≤n) (g : n≠10) :
    qcount n*max 2 ((n+7)/8)≤(census n).card := by
  obtain ⟨f,z⟩ := Radial.conflict_count p g
  rw [census_sum p g,← f,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u v
  exact max_le_iff.mpr (fiber_floor ((z _).mp v))

end Forests
end Hex.Honey
