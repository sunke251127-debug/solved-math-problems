import PairMenu16

/-! General consequences of any matching list of fifteen witnesses. Every cell shape has one pair. Equal pairs alone need not imply congruence. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open PointGroup
namespace Census16
variable {r : ℕ} {b s e : Bool} {u : PointGroup.Label}

open World
variable {t : Branch16} {P : List Pair} {X : List (List Pt)}

def Shown (x : Pair) (L : List Pt) := IsPair L.toFinset x

theorem IsPair.transport {x : Pair} (p : IsPair A x) (e : Congruent A B) :
    IsPair B x := ⟨e.row16 p.1, GridType.move p.2 e⟩

theorem IsPair.compare {x y : Pair} (p : IsPair A x) (b : IsPair B y)
    (e : Congruent A B) : x=y := (p.transport e).only b

theorem lookup_left (w : List.Forall₂ Shown P X) {x : Pair} (l : x ∈ P) :
    ∃ L ∈ X, IsPair L.toFinset x := by
  induction w with
  | nil => simp at l
  | @cons p L ps ls v _ ih =>
    rcases List.mem_cons.mp l with rfl|l
    · exact ⟨_,List.mem_cons_self ..,v⟩
    obtain ⟨K,z,k⟩ := ih l
    exact ⟨_,List.mem_cons_of_mem _ z,k⟩

theorem lookup_right (w : List.Forall₂ Shown P X) {L : List Pt} (l : L ∈ X) :
    ∃ x ∈ P, IsPair L.toFinset x := by
  induction w with
  | nil => simp at l
  | @cons p U ps ls v _ ih =>
    rcases List.mem_cons.mp l with rfl|l
    · exact ⟨_,List.mem_cons_self ..,v⟩
    obtain ⟨x,z,k⟩ := ih l
    exact ⟨_,List.mem_cons_of_mem _ z,k⟩

theorem separated_lists (w : List.Forall₂ Shown P X) (h : P.Nodup) :
    X.Pairwise (fun L M => ¬Congruent L.toFinset M.toFinset) := by
  induction w with
  | nil => exact .nil
  | @cons p U ps ls v y ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih b⟩
    intro M m e
    obtain ⟨x,u,o⟩ := lookup_right y m
    have z := IsPair.compare v o e
    exact a (z.symm ▸ u)

theorem exact_menu (w : List.Forall₂ Shown listedPairs X) (t : Branch16)
    (v : Label) :
    (∃ A, Presented A t ∧ HasLabel A v) ↔
      v=plain ∨ (t=.evenSix ∨ t=.starSix) ∧ (v=rotation ∨ v=reflection) := by
  rw [← possible]
  constructor
  · rintro ⟨A,a,b⟩
    exact (show IsPair A (t,v) from ⟨(presented_iff ..).mp a,b⟩).legal
  intro l
  obtain ⟨L,_,p⟩ := lookup_left w l
  exact ⟨_,(presented_iff ..).mpr p.1,p.2⟩

theorem exact_rows (w : List.Forall₂ Shown listedPairs X) (v : RootData) :
    (∃ A, HasRow16 A v) ↔ v ∈ rows16 := by
  refine ⟨fun ⟨_,a⟩ => a.member,fun h => ?_⟩
  have read (t : Branch16) : ∃ A, HasRow16 A t.code := by
    obtain ⟨A,a,_⟩ := (exact_menu w t plain).mpr (.inl rfl)
    exact ⟨_,(presented_iff ..).mp a⟩
  simp only [rows16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst v
  · exact read .four
  · exact read .evenSix
  · exact read .chainSix
  · exact read .forkSix
  · exact read .directSix
  · exact read .indirectSix
  · exact read .starSix
  · exact read .chainEight
  · exact read .forkEight
  · exact read .pairEight
  exact read .starEight

end Census16

end Hex.Honey
