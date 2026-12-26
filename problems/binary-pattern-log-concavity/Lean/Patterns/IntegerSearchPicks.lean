import Patterns.IntegerSearchStep

/-!
# A finite list of possible minimizing lengths

Beyond the starting length, a minimum forces opposite weak signs
on consecutive differences. Thus a real root lies in [n-1,n].
A root on the boundary may be relevant to two integer lengths.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LastShift Polynomial Set

variable {P K n : ℕ} {c : Center} {z y x : ℝ}

def marks (c : Center) (z : ℝ) : Set ℝ :=
  (step c z).rootSet ℝ ∩ Ici (start c : ℝ)

def picks (c : Center) (z : ℝ) : Set ℕ :=
  Icc 1 (start c) ∪
    ((fun x : ℝ => ⌊x⌋₊) '' marks c z ∪ (fun x : ℝ => ⌊x⌋₊+1) '' marks c z)

theorem marked (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hy : y ≤ reference P K z) (hv : Lower c z y)
    (hn : start c ≤ n) (he : trial c z (n+1) = y) :
    ∃ x ∈ marks c z, (n:ℝ) ≤ x ∧ x ≤ ((n+1:ℕ):ℝ) := by
  have hm := hn.trans (Nat.le_succ n)
  have hh := nonzero_at_minimum hp hk hc hz hy hv hm he
  have hs := bracket hz hv hn he
  have hi : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
  have hq : Continuous fun x => (step c z).eval x := (step c z).continuous
  obtain ⟨x,hx,hr⟩ := intermediate_value_Icc hi hq.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from hs)
  exact ⟨x,⟨(mem_rootSet_of_ne hh).mpr hr,(Nat.cast_le.mpr hn).trans hx.1⟩,hx⟩

theorem floor_pair (hl : (n:ℝ) ≤ x) (hu : x ≤ ((n+1:ℕ):ℝ)) :
    n+1 = ⌊x⌋₊ ∨ n+1 = ⌊x⌋₊+1 := by
  have hn : 0 ≤ x := (Nat.cast_nonneg n).trans hl
  have h₀ := (Nat.le_floor hl)
  have h₁ : ⌊x⌋₊ ≤ n+1 := Nat.cast_le.mp ((Nat.floor_le hn).trans hu)
  omega

theorem picked (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hy : y ≤ reference P K z) (hv : Lower c z y)
    (he : n ∈ lengths c z y) : n ∈ picks c z := by
  rcases le_or_gt n (start c) with hn|hn
  · exact .inl ⟨he.1,hn⟩
  right
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨x,hx,hl,hu⟩ := marked hp hk hc hz hy hv (show start c ≤ m by omega) he.2.2
  exact (floor_pair hl hu).imp (fun h => ⟨x,hx,h.symm⟩) (fun h => ⟨x,hx,h.symm⟩)

theorem marks_finite (c : Center) (z : ℝ) : (marks c z).Finite :=
  (rootSet_finite _ _).inter_of_left _

theorem marks_count (c : Center) (z : ℝ) :
    (marks c z).ncard ≤ 4*(c.k+degreeShift c)-2 :=
  (ncard_le_ncard inter_subset_left (rootSet_finite _ _)).trans
    ((ncard_rootSet_le _ _).trans (step_degree c z))

theorem picks_finite (c : Center) (z : ℝ) : (picks c z).Finite :=
  (finite_Icc _ _).union (((marks_finite c z).image _).union ((marks_finite c z).image _))

theorem picks_count (c : Center) (z : ℝ) :
    (picks c z).ncard ≤ start c + 2*(4*(c.k+degreeShift c)-2) := by
  refine (ncard_union_le _ _).trans (Nat.add_le_add ?_ ((ncard_union_le _ _).trans ?_))
  · rw [← Finset.coe_Icc,ncard_coe_finset,Nat.card_Icc]
    omega
  rw [two_mul]
  exact Nat.add_le_add
    ((ncard_image_le (marks_finite c z)).trans (marks_count c z))
    ((ncard_image_le (marks_finite c z)).trans (marks_count c z))

end Patterns.Weighted.IntegerSearch
