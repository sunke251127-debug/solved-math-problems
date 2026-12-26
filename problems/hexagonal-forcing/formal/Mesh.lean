import Shell
import Grow

namespace Hex.Honey

structure Mesh (h n : ℕ) extends Layout h where
  pt : Fin n → Bool → Pt
  index : V → Fin n
  idAt : Fin h → Fin 6 → Bool → Fin n
  mc : Fin n → Fin h
  md : Fin n → Fin 6

namespace Mesh
variable {h n : ℕ} (T : Mesh h n)

/-- The finite checks are all equalities on actual coordinates or finite indices. -/
def Verified : Prop :=
  (∀ i, ∀ b, T.index (b,T.pt i b) = i) ∧
  (∀ j d, T.pt (T.idAt j d true) true = T.cell j + (offsets d).1 ∧
          T.pt (T.idAt j d false) false = T.cell j + (offsets d).2) ∧
  (∀ i, T.idAt (T.mc i) (T.md i) true = i ∧ T.idAt (T.mc i) (T.md i) false = i)

def patch : Patch :=
  ⟨T.inside,fun p q => ∃ i, T.pt i true=p ∧ T.pt i false=q⟩

def Monotone (g : Fin n → Bool) := ∀ j d,
  g (T.idAt j d true) = true → g (T.idAt j d false) = true

theorem exists_pair (w : T.Verified) (i : Fin n) :
    Edge T.inside (T.pt i true) (T.pt i false) := by
  obtain ⟨u,v⟩ := w.2.2 i
  have H := w.2.1 (T.mc i) (T.md i)
  rw [u,v] at H
  exact ⟨_,⟨T.mc i,rfl⟩,T.md i,H⟩

theorem physical (w : T.Verified) : Perfect T.patch := by
  constructor
  · rintro p q ⟨i,rfl,rfl⟩
    exact T.exists_pair w i
  · rintro p q ⟨a,⟨j,rfl⟩,d,rfl,rfl⟩
    obtain ⟨u,v⟩ := w.2.1 j d
    exact ⟨⟨_,T.idAt j d true,u,rfl⟩,⟨_,T.idAt j d false,rfl,v⟩⟩
  · rintro p q q' ⟨i,rfl,rfl⟩ ⟨j,a,rfl⟩
    have e := (w.1 j true).symm.trans
      ((congrArg (fun x => T.index (true,x)) a).trans (w.1 i true))
    rw [e]
  · rintro p p' q ⟨i,rfl,rfl⟩ ⟨j,rfl,b⟩
    have e := (w.1 j false).symm.trans
      ((congrArg (fun x => T.index (false,x)) b).trans (w.1 i false))
    rw [e]

theorem read (w : T.Verified) (f : State) (a : Legal T.patch f) :
    ∃ g, T.Monotone g ∧ ∀ v, Live T.inside v → f v=g (T.index v) := by
  let g := fun i => f (B (T.pt i true))
  have eq (i : Fin n) : g i = f (W (T.pt i false)) :=
    a.2 _ _ ⟨i,rfl,rfl⟩
  refine ⟨g,?_,?_⟩
  · intro j d
    rw [eq (T.idAt j d false)]
    exact a.1 _ _ ⟨_,⟨j,rfl⟩,d,w.2.1 j d⟩
  · rintro v ⟨p,q,⟨c,⟨j,rfl⟩,d,rfl,rfl⟩,rfl|rfl⟩
    · rw [← (w.2.1 j d).1]
      unfold B
      rw [w.1]
      rfl
    · rw [← (w.2.1 j d).2]
      unfold W
      rw [w.1]
      exact (eq _).symm

theorem write (w : T.Verified) {g : Fin n → Bool} (a : T.Monotone g) :
    Legal T.patch (g ∘ T.index) := by
  constructor
  · rintro p q ⟨_,⟨j,rfl⟩,d,rfl,rfl⟩
    rw [← (w.2.1 j d).1,← (w.2.1 j d).2]
    simp only [B,W,Function.comp_apply,w.1]
    exact a j d
  · rintro p q ⟨i,rfl,rfl⟩
    simp only [B,W,Function.comp_apply,w.1]
end Mesh
end Hex.Honey
