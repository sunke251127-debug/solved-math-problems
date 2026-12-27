import ExtraAlternation
import RootDone
import AreaPath

/-! Test by the actual cell sets, with either admissible eight-end
clip allowed anywhere on the alternating path. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

open Grow

def ExtraCells (r : D.Area) :=
  (D.figures r).q=8 ∧ D.EightCells r ∧ D.DistinctHues r ∧
    ∀ i, i ≠ r → D.DistinctHues i ∧
      (if i ∈ D.hubs then Congruent best2_0.toFinset (D.clip i)
        else Congruent best3_0.toFinset (D.clip i))

theorem extra_cells (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    D.SingleMinimum r ↔ D.ExtraCells r := by
  obtain ⟨s,y,_,_,d,_⟩ := D.one_root p a g
  have hk : 3 ≤ 4*n+4 := by omega
  have h := D.joint_exists (by omega) r
  constructor
  · rintro ⟨⟨q,b,w⟩,m⟩
    refine ⟨q,(D.eight_iff hk a g q d h).mp b,w,?_⟩
    intro i v
    by_cases u : i ∈ D.hubs
    · rw [if_pos u]
      exact ⟨fun _ f => (D.standard_slot s.sep (s.hub v u) f).2,D.four_cells hk a u⟩
    rw [if_neg u]
    obtain ⟨c,o⟩ := m i (mem_univ _) v u
    exact ⟨o,(D.six_cells_iff hk a (s.six v u)).mp c⟩
  rintro ⟨q,b,w,m⟩
  refine ⟨⟨q,(D.eight_iff hk a g q d h).mpr b,w⟩,?_⟩
  intro i _ v u
  obtain ⟨z,c⟩ := m _ v
  rw [if_neg u] at c
  exact ⟨(D.six_cells_iff hk a (s.six v u)).mpr c,z⟩

theorem extra_hues (w : D.ExtraCells r) (i : D.Area) : D.DistinctHues i := by
  by_cases u : i=r
  · exact u.symm ▸ w.2.2.1
  exact (w.2.2.2 i u).1

def ExtraPath (n : ℕ) (r : D.Area) :=
  D.TwoKinds ∧ D.hubs.card=n ∧ D.ExtraCells r ∧
    ∃ b, ∃ L : List D.Area, L.Nodup ∧ L.toFinset=(univ : Finset D.Area) ∧
      L.length=2*n+1 ∧ D.Route b L

theorem extra_path_iff (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    D.ExtraCells r ↔ D.ExtraPath n r := by
  refine ⟨?_,fun e => e.2.2.1⟩
  intro v
  obtain ⟨s,u,w,_⟩ := D.one_root p a g
  obtain ⟨y,h⟩ := D.extra_alternation p a g v.1
  obtain ⟨i,m,_,t,l⟩ := D.pick_except w (by rw [card_univ];omega) r
  obtain ⟨L,e,c,b⟩ := D.trace_binary s.binary (D.extra_hues v)
    w.linked m (D.hue t.val) (by rw [l];simp)
  refine ⟨y,h,v,_,_,e,c,?_,b⟩
  rw [← List.toFinset_card_of_nodup e,c,card_univ,u]

end Hex.Honey.World
