import Patterns.DimerBoundary

/-! Expose one chosen quadratic factor or a common pair.
Unused ordinary factors are collected into a single remainder. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open PathSpectrum

inductive Remainder (p : ℕ) : Coeffs → Prop
  | empty : Remainder p (parts unitPart 0)
  | more {a X} (ha : Interval a) (hx : Remainder p X) : Remainder p (pair p a ⊛ X)

def Related (p h : ℕ) (us : List Grid.Corner) (X Y : Coeffs) :=
  ∃ U V Z, Lifted p h us U ∧ Lifted p h us V ∧ Remainder p Z ∧
    X=U ⊛ Z ∧ Y=V ⊛ Z

variable {p h : ℕ} {us : List Grid.Corner} {z a b : ℝ}
  {s : List ℝ} {X Y : Coeffs}

theorem Related.symm (ht : Related p h us X Y) : Related p h us Y X := by
  obtain ⟨U,V,Z,hu,hv,hz,rfl,rfl⟩ := ht
  exact ⟨V,U,Z,hv,hu,hz,rfl,rfl⟩

theorem Related.extend (ht : Related p h us X Y) (ha : Interval a) :
    Related p h us (pair p a ⊛ X) (pair p a ⊛ Y) := by
  obtain ⟨U,V,Z,hu,hv,hz,rfl,rfl⟩ := ht
  exact ⟨U,V,_,hu,hv,.more ha hz,Length.swap _ _ _,Length.swap _ _ _⟩

def Bounded (z : ℝ) (s : List ℝ) := ∀ a ∈ s, Interval (a*z)

theorem bounded {m : Model} (hs : InRange s) : Bounded m.z s := by
  intro a ha
  obtain ⟨hu,hv⟩ := hs a ha
  exact ⟨mul_nonneg hu m.hz,(mul_le_of_le_one_right hu m.hz').trans hv⟩

theorem Bounded.tail (hs : Bounded z (a::s)) : Bounded z s :=
  fun _ h => hs _ (List.mem_cons_of_mem _ h)

theorem Bounded.head (hs : Bounded z (a::s)) : Interval (a*z) := hs a (by simp)

theorem Bounded.all (hs : Bounded z s) : Remainder p (batch p z s) := by
  induction s with
  | nil => rw [batch]; exact .empty
  | cons a s ih => rw [batch]; exact .more hs.head (ih hs.tail)

theorem Pick.expose (hx : Pick p z s X) (hs : Bounded z s) :
    ∃ a Z, Interval a ∧ Remainder p Z ∧ batch p z s=pair p a ⊛ Z ∧ X=raised p a ⊛ Z := by
  induction hx with
  | here a s => exact ⟨a*z,_,hs.head,hs.tail.all,rfl,rfl⟩
  | later a h ih =>
    obtain ⟨b,Z,hb,hz,he,hf⟩ := ih hs.tail
    refine ⟨b,_,hb,.more hs.head hz,?_,?_⟩
    · rw [batch,he,Length.swap]
    rw [hf,Length.swap]

theorem first_later (hs : Bounded z (a::s)) (hy : Pick p z s Y) :
    Related p 4 Grid.fourEdge (raised p (a*z) ⊛ batch p z s) (pair p (a*z) ⊛ Y) := by
  obtain ⟨b,Z,hb,hz,he,rfl⟩ := hy.expose hs.tail
  refine ⟨_,_,Z,lift_raised p hb hs.head,lift_raised p hs.head hb,hz,?_,(Length.assoc _ _ _).symm⟩
  rw [he,Length.assoc,Length.swap]

theorem first_first (hs : Bounded z (a::b::s)) :
    Related p 4 Grid.fourEdge (raised p (a*z) ⊛ batch p z (b::s))
      (raised p (a*z) ⊛ batch p z (b::s)) := by
  have ht := lift_raised p hs.tail.head hs.head
  exact ⟨_,_,_,ht,ht,hs.tail.tail.all,by rw [batch,Length.assoc,Length.swap],
    by rw [batch,Length.assoc,Length.swap]⟩

theorem Pick.pairwise (hx : Pick p z s X) (hy : Pick p z s Y)
    (hs : Bounded z s) (hl : 2 ≤ s.length) : Related p 4 Grid.fourEdge X Y := by
  induction s generalizing X Y with
  | nil => simp at hl
  | cons a s ih =>
    obtain _|⟨b,s⟩ := s
    · simp at hl
    cases hx with
    | here =>
      cases hy with
      | here => exact first_first hs
      | later _ hy => exact first_later hs hy
    | later _ hx =>
      cases hy with
      | here => exact (first_later hs hx).symm
      | later _ hy =>
        cases s with
        | nil =>
          have hh (T : Coeffs) (h : Pick p z [b] T) :
              T=raised p (b*z) ⊛ batch p z [] := by
            cases h with
            | here => rfl
            | later _ h => cases h
          rw [hh _ hx,hh _ hy]
          have ht := lift_raised p hs.head hs.tail.head
          exact ⟨_,_,_,ht,ht,hs.tail.tail.all,(Length.assoc _ _ _).symm,(Length.assoc _ _ _).symm⟩
        | cons c s => exact (ih hx hy hs.tail (by simp)).extend hs.head

end Patterns.Weighted.Dimer
