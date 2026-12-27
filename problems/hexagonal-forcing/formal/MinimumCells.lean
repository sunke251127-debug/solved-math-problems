import JointTree
import MenuResult

/-! Shape test in the original cell lattice. Isolating one region
retains each incident terminal once. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

open Grow Charge Frontier
variable {n k : ℕ}

theorem count_row_key {L : List Pt} {m : ℕ} {R : Matrix m}
    {r : ℕ} {B : List Tag} {P : List (Fin m × Bool)}
    (y : (D.sector i).Compact) (a : Verified L R r B P)
    (g : Congruent L.toFinset (D.clip i)) : (D.rows i).card=B.length := by
  obtain ⟨c,F,h⟩ := g
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key y C F h.symm
  exact a.size K

set_option maxRecDepth 6000 in
theorem six_cells_iff (hk : 3 ≤ k) (a : Optimal D.A k) (s : D.StandardSix i) :
    (D.rows i).card=64 ↔ Congruent best3_0.toFinset (D.clip i) := by
  have y := D.optimal_compact hk a i
  refine ⟨fun b => ?_,fun e => (D.count_row_key y Menu3A.checked e).trans (by decide)⟩
  obtain ⟨L,w,e⟩ := coverage3 remaining3 (D.six_optimal hk a s)
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact e
  · exact (show Menu3B.tags.length ≠ 64 by decide)
      ((D.count_row_key y Menu3B.checked e).symm.trans b) |>.elim
  · exact (show Menu3C.tags.length ≠ 64 by decide)
      ((D.count_row_key y Menu3C.checked e).symm.trans b) |>.elim
  exact (show Menu3D.tags.length ≠ 64 by decide)
    ((D.count_row_key y Menu3D.checked e).symm.trans b) |>.elim

theorem four_cells (hk : 3 ≤ k) (a : Optimal D.A k) (m : i ∈ D.hubs) :
    Congruent best2_0.toFinset (D.clip i) := by
  obtain ⟨t,p,v⟩ := D.joint_colours hk a m true
  obtain ⟨u,q,w⟩ := D.joint_colours hk a m false
  obtain ⟨_,c,F,_,e,_⟩ := D.hub_form hk a m (D.at_joint.mp p).1 (D.at_joint.mp q).1
    (by rw [v,w];decide)
  exact hub_alignment.trans ⟨c,F,e⟩

def MinimumCells : Prop :=
  ∀ i, D.DistinctHues i ∧ (if i ∈ D.hubs then Congruent best2_0.toFinset (D.clip i)
    else Congruent best3_0.toFinset (D.clip i))

theorem minimum_cells (p : 0<n) (a : Optimal D.A (4*n+3)) :
    D.MinimalOn univ ↔ D.MinimumCells := by
  have z := (D.regular p a).1.toAlternates
  constructor
  · intro g i
    refine ⟨(D.minimal_degree z g i).1,?_⟩
    split
    · exact D.four_cells (by omega) a ‹_›
    · exact (D.six_cells_iff (by omega) a (z.six ‹_›)).mp (g i (mem_univ _) ‹_›).1
  intro g i _ m
  obtain ⟨h,r⟩ := g i
  rw [if_neg m] at r
  exact ⟨(D.six_cells_iff (by omega) a (z.six m)).mpr r,h⟩

end Hex.Honey.World
