import CrestState

/-! Counting arities and bounding the root valency by its exact defect and available fee. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {v n q : ℕ}

theorem crest_bounds (hk : 3≤k) (a : Optimal D.A k) (e : Crest D q) :
    RootChoice k q ∧ (∑ i,(D.figures i).D)=debt q := by
  rcases e with ⟨rfl,f⟩|⟨i,d,rfl⟩
  · exact ⟨.inl rfl,(sum_eq_zero (fun i _ => f i)).trans (by decide)⟩
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  have w := D.root_cost hk a d
  have r := D.demand_pos hk a i
  rw [demand,← D.fee_cast hk a] at r
  refine ⟨?_,?_⟩
  · unfold RootChoice
    omega
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · unfold debt
    split_ifs <;> omega
  exact fun j _ h => Nat.eq_zero_of_not_pos (fun p => h (D.positive_unique hk a d p))

theorem empty_root (hk : 3≤k) (a : Optimal D.A k) (z : ∀ i, (D.figures i).D=0) :
    Census D 0 0 0 := by
  have f : D.forks 3=∅ := by
    by_contra n
    obtain ⟨t,m⟩ := nonempty_iff_ne_empty.mpr n
    obtain ⟨i,p,_⟩ := D.ternary_root hk a m
    exact p.ne' (z i)
  have b := D.no_trine_mode (by omega) a f
  exact ⟨b.1,b.2.1,.inl ⟨rfl,z⟩⟩

theorem census_must (hk : 3≤k) (h : RealCensus k v n q) : CensusRule k v n q := by
  unfold CensusRule
  split
  next t =>
    subst v
    obtain ⟨D,a,g⟩ := h
    have j := D.no_trine_mode (by omega) a (card_eq_zero.mp g.1)
    exact ⟨g.2.1.symm.trans j.2.1,(crest_bounds hk a g.2.2).1⟩
  next t => exact (via_junction hk (Nat.pos_of_ne_zero t)).mp h

theorem census_arities (hk : 3≤k) (a : Optimal D.A k) (h : Census D v n q) :
    (D.forks 1).card+2*((k-3)/4)+debt q=2*k+v ∧
    (D.forks 2).card+2*v=2*((k-3)/4)+debt q := by
  have := D.end_tally hk a
  have := (crest_bounds hk a h.2.2).2
  have := h.1
  omega

end Grow.Rooms

end Hex.Honey
