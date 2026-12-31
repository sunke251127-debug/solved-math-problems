import PivotMarks
import NonaResult

/-! The four occupied core layouts at order nine split into three terminal classes. The last two have congruent terminals. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

open PivotList

abbrev one := Cards9c1p01.family
abbrev two := Cards9c2p01.family
abbrev rest := Cards9c3p01.family++Cards9c4p01.family

theorem trace_cover (z : m ∈ sixMarks) (h : Traced m A) :
    (m=168 ∧ Within one A) ∨ (m=136 ∧ Within two A) ∨ (m=94 ∧ Within rest A) := by
  obtain ⟨L,b,g⟩ := coverage A h.1 (has_three z h)
  rw [family,List.append_assoc (_ ++ _) _ _,List.mem_append,List.mem_append] at b
  rcases b with (b|b)|b
  · exact .inl ⟨one_mark z (by decide : (168:ℤ) ∈ sixMarks) h
      (traced_move g (shape1 _ b)),_,b,g⟩
  · exact .inr (.inl ⟨one_mark z (by decide : (136:ℤ) ∈ sixMarks) h
      (traced_move g (shape2 _ b)),_,b,g⟩)
  exact .inr (.inr ⟨one_mark z (by decide : (94:ℤ) ∈ sixMarks) h
      (traced_move g (shape34 _ b)),_,b,g⟩)

theorem three_counts :
    CountsClasses (Traced 168) 1022 ∧ CountsClasses (Traced 136) 1694 ∧
      CountsClasses (Traced 94) 2845 := by
  have d := Buck.check all_rows.route unique
  rw [keys,List.append_assoc (_ ++ _) _ _] at d
  obtain ⟨r,s,_⟩ := List.nodup_append.mp d
  obtain ⟨p,q,_⟩ := List.nodup_append.mp r
  refine ⟨extend_count Cards9c1p01.witness p shape1 ?_,
    extend_count Cards9c2p01.witness q shape2 ?_,
    extend_count (Cards9c3p01.witness.add Cards9c4p01.witness) s shape34 ?_⟩
  · intro A t
    rcases trace_cover (by decide) t with ⟨_,y⟩|⟨v,_⟩|⟨v,_⟩
    · exact y
    · omega
    · omega
  · intro A t
    rcases trace_cover (by decide) t with ⟨v,_⟩|⟨_,y⟩|⟨v,_⟩
    · omega
    · exact y
    · omega
  intro A t
  rcases trace_cover (by decide) t with ⟨v,_⟩|⟨v,_⟩|⟨_,y⟩
  · omega
  · omega
  · exact y

end Grow.Rooms

end Hex.Honey
