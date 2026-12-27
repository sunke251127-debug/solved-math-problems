import MatchScreen
import OneRoot
import MinimumCells
import Mid3A
import Mid3B
import Mid3C
import Mid3D
import Mid3E
import Menu4A
import Menu4B
import Menu4C
import Menu4D
import Menu4E
import Menu4F
import Menu4G
import Menu4H

/-! The three alternatives for the exceptional region, and the two
eight-terminal clips that can give equality inside a larger tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

open Grow Charge
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

theorem middle_rows (hk : 3 ≤ k) (a : Optimal D.A k) (s : D.Separated)
    (q : (D.figures i).q=6) (d : (D.figures i).D=0) : D.MiddleRows i := by
  have h := D.optimal_compact hk a i
  obtain ⟨L,w,e⟩ := match_six h q d
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact Mid3A.result h s e
  · exact Mid3B.result h s e
  · exact Mid3C.result h s e
  · exact Mid3D.result h s e
  · exact Mid3E.result h s e

theorem optimal_eight (hk : 3 ≤ k) (a : Optimal D.A k) (g : D.gap i=1)
    (q : (D.figures i).q=8) (d : (D.figures i).D=0) :
    D.target i=4 ∧ Optimal (D.clip i) 4 := by
  unfold gap at g
  refine ⟨by omega,D.clipped_optimal hk a (by decide) (by omega) ?_⟩
  rw [(D.clip_card (D.optimal_compact hk a i)).2,formula,show sizeFormula 4=31 by decide]
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  omega

theorem eight_rows (hk : 3 ≤ k) (a : Optimal D.A k) (g : D.gap i=1)
    (q : (D.figures i).q=8) (d : (D.figures i).D=0) (p : (D.joint i).Nonempty) :
    D.ShortEight i ∨ D.WideEight i := by
  obtain ⟨z,h⟩ := D.optimal_eight hk a g q d
  obtain ⟨L,w,e⟩ := coverage4 remaining4 h
  simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Menu4A.result hk a z p e
  · exact Menu4B.result hk a z p e
  · exact Menu4C.result hk a z p e
  · exact Menu4D.result hk a z p e
  · exact Menu4E.result hk a z p e
  · exact Menu4F.result hk a z p e
  · exact Menu4G.result hk a z p e
  · exact Menu4H.result hk a z p e

def EightCells (i : D.Area) :=
  Congruent best4_0.toFinset (D.clip i) ∨ Congruent best4_2.toFinset (D.clip i)

theorem eight_iff (hk : 3 ≤ k) (a : Optimal D.A k) (g : D.gap i=1)
    (q : (D.figures i).q=8) (d : (D.figures i).D=0) (p : (D.joint i).Nonempty) :
    (D.rows i).card=128 ↔ D.EightCells i := by
  have u := D.optimal_compact hk a i
  obtain ⟨z,h⟩ := D.optimal_eight hk a g q d
  refine ⟨fun b => ?_,?_⟩
  · obtain ⟨L,w,e⟩ := coverage4 remaining4 h
    simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl e
    · exact (show Menu4B.tags.length ≠ 128 by decide)
        ((D.count_row_key u Menu4B.checked e).symm.trans b) |>.elim
    · exact .inr e
    · obtain ⟨_,F,y⟩ := e
      obtain ⟨C⟩ := Menu4D.checked.key
      obtain ⟨K⟩ := D.region_key u C F y.symm
      obtain ⟨t,m⟩ := p
      exact (List.not_mem_nil (Menu4D.checked.flag K hk a (by omega) m)).elim
    · exact (show Menu4E.tags.length ≠ 128 by decide)
        ((D.count_row_key u Menu4E.checked e).symm.trans b) |>.elim
    · exact (show Menu4F.tags.length ≠ 128 by decide)
        ((D.count_row_key u Menu4F.checked e).symm.trans b) |>.elim
    · exact (show Menu4G.tags.length ≠ 128 by decide)
        ((D.count_row_key u Menu4G.checked e).symm.trans b) |>.elim
    · exact (show Menu4H.tags.length ≠ 128 by decide)
        ((D.count_row_key u Menu4H.checked e).symm.trans b) |>.elim
  rintro (e|e)
  · exact (D.count_row_key u Menu4A.checked e).trans (by decide)
  exact (D.count_row_key u Menu4C.checked e).trans (by decide)

end Hex.Honey.World
