import JointMinimum
import Coverage3
import Coverage4
import SpecBest2A
import SpecBest3A
import SpecBest3B
import SpecBest3C
import SpecBest3D
import SpecOther3A
import SpecBest4A
import SpecBest4B
import SpecBest4C
import SpecBest4D
import SpecBest4E
import SpecBest4F
import SpecBest4G
import SpecBest4H
import SpecOther4A
import SpecOther4B
import SpecOther4C
import SpecOther4D
import SpecOther4E
import SpecOther4F
import SpecOther4G
import SpecOther4H
import SpecOther4I
import SpecOther4J
import SpecOther4K
import SpecOther4L

/-! Complete classification up to translation and the dihedral group. -/
namespace Hex.Honey.Grow
open Finset Frontier

theorem remaining3 : ∀ L ∈ others3, ¬ Optimal L.toFinset 3 := by
  intro L h
  have e : L=other3_0 := List.mem_singleton.mp h
  exact e.symm ▸ other3_0_checked.reject (by decide)

theorem remaining4 : ∀ L ∈ others4, ¬ Optimal L.toFinset 4 := by
  intro L h
  simp only [others4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact other4_0_checked.reject (by decide)
  · exact other4_1_checked.reject (by decide)
  · exact other4_2_checked.reject (by decide)
  · exact other4_3_checked.reject (by decide)
  · exact other4_4_checked.reject (by decide)
  · exact other4_5_checked.reject (by decide)
  · exact other4_6_checked.reject (by decide)
  · exact other4_7_checked.reject (by decide)
  · exact other4_8_checked.reject (by decide)
  · exact other4_9_checked.reject (by decide)
  · exact other4_10_checked.reject (by decide)
  · exact other4_11_checked.reject (by decide)

theorem catalogue3 : Catalogue bests3 3 4 := by
  apply catalogue_of rfl _ (coverage3 remaining3) distinct3
  have z : 22=H 3 := ((main_result.2.2 3 (by decide)).1).symm
  intro L h
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact best3_0_checked.best z rfl
  · exact best3_1_checked.best z rfl
  · exact best3_2_checked.best z rfl
  · exact best3_3_checked.best z rfl

theorem catalogue4 : Catalogue bests4 4 8 := by
  apply catalogue_of rfl _ (coverage4 remaining4) distinct4
  have z : 31=H 4 := ((main_result.2.2 4 (by decide)).1).symm
  intro L h
  simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact best4_0_checked.best z rfl
  · exact best4_1_checked.best z rfl
  · exact best4_2_checked.best z rfl
  · exact best4_3_checked.best z rfl
  · exact best4_4_checked.best z rfl
  · exact best4_5_checked.best z rfl
  · exact best4_6_checked.best z rfl
  · exact best4_7_checked.best z rfl

theorem first_four : Catalogue bests1 1 1 ∧ Catalogue bests2 2 1 ∧
    Catalogue bests3 3 4 ∧ Catalogue bests4 4 8 := ⟨catalogue1,catalogue2,catalogue3,catalogue4⟩

end Hex.Honey.Grow
