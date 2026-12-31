import DegreeAmbiguity
import ThirtyNinePairs

/-! These three failures of the size and degree test occur in actual optimal graphs, even when both shapes are required to be asymmetric. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

variable {E : World}

theorem confusion_iff (h : Exhibits D.A x) (l : Exhibits E.A y) :
    (¬CommonTree D E ∧ profiles D=profiles E) ↔
    (x,y) ∈ ambiguities ∨ (y,x) ∈ ambiguities := by
  rw [← three_doubles x h.2.1 y l.2.1,same_tree_iff h l]
  have w : plainKey x=profiles D := congrArg Prod.fst (key_read h.1 (h.2.2 D rfl))
  have u : plainKey y=profiles E := congrArg Prod.fst (key_read l.1 (l.2.2 E rfl))
  rw [w,u]

theorem asymmetric_world (v : x ∈ shelf) :
    ∃ W : World, Exhibits W.A x ∧ Asymmetric W.A := by
  obtain ⟨A,h,s⟩ := unrestricted examples_checked v
  obtain ⟨M,m⟩ := h.1.2.1
  exact ⟨⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩,h,s⟩

theorem all_three (w : (x,y) ∈ ambiguities) :
    ∃ D E : World, Exhibits D.A x ∧ Exhibits E.A y ∧
      Asymmetric D.A ∧ Asymmetric E.A ∧ profiles D=profiles E ∧
      ¬CommonTree D E ∧ ¬Congruent D.A E.A := by
  have g : ∀ r ∈ ambiguities, r.1 ∈ shelf ∧ r.2 ∈ shelf := by decide +kernel
  obtain ⟨D,h,s⟩ := asymmetric_world (g _ w).1
  obtain ⟨E,l,t⟩ := asymmetric_world (g _ w).2
  obtain ⟨n,p⟩ := (confusion_iff h l).mpr (.inl w)
  exact ⟨D,E,h,l,s,t,p,n,fun e => n (tree_is_intrinsic h.1 l.1 e)⟩

theorem profile_count : ∃ S : Finset (Multiset (ℕ × ℕ)), S.card=29 ∧
    ∀ z, z ∈ S ↔ ∃ D : World, Optimal D.A 10 ∧ profiles D=z := by
  refine ⟨(shelf.map plainKey).toFinset,twenty_nine,fun z => ?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨D,h,_⟩ := asymmetric_world m
    exact ⟨_,h.1,(congrArg Prod.fst (key_read h.1 (h.2.2 D rfl))).symm⟩
  rintro ⟨D,a,rfl⟩
  obtain ⟨x,m,d⟩ := cover_shelf D a
  exact ⟨x,m,congrArg Prod.fst (key_read a d)⟩

end Hex.Honey.Books
