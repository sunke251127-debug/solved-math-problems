import LocalOrder
namespace Hex.Honey

/-! A local change uses symbols 0 and 1 for the two constants. Symbol
j+2 copies input j. Two changes in a slot must disagree somewhere in it.
No enumeration of the assignments to the remaining slots is required. -/
structure Moves (m d k : ℕ) where
  slot : Fin m → ℕ
  new : Bool → Fin m → ℕ
  a : Fin k → Fin m
  b : Fin k → Fin m
  path : Fin 4 → Fin d

namespace Moves
variable {m d k : ℕ} (A : Moves m d k) (E : Links m d)

def change (i : Fin k) (b : Bool) (v : Fin m) :=
  if A.slot v = i.val then A.new b v else v.val+2

def readVal (f : Fin m → Bool) (z : ℕ) : Bool :=
  if z=0 then false else if z=1 then true else
    if h : z-2 < m then f ⟨z-2,h⟩ else false
@[simp] theorem zero (f : Fin m → Bool) : readVal f 0 = false := rfl
@[simp] theorem one (f : Fin m → Bool) : readVal f 1 = true := rfl
@[simp] theorem copy (f : Fin m → Bool) (v : Fin m) : readVal f (v.val+2)=f v := by
  unfold readVal
  rw [if_neg (by omega),if_neg (by omega),dif_pos (by omega)]
  congr

def PathOK :=
  E.dst (A.path 0) = E.src (A.path 1) ∧ E.dst (A.path 1) = E.src (A.path 2) ∧
  E.dst (A.path 2) = E.src (A.path 3)

def ChangesOK := ∀ i b j,
  let s := E.src j
  let t := E.dst j
  let x := A.change i b s
  let y := A.change i b t
  x=0 ∨ y=1 ∨ x=y ∨ (x=s.val+2 ∧ y=t.val+2) ∨
    (x=(E.src (A.path 0)).val+2 ∧ y=(E.dst (A.path 3)).val+2)

def Separated := ∀ i : Fin k,
  A.change i false (A.a i)=0 ∧ A.change i true (A.b i)=1 ∧
  (A.a i=A.b i ∨ A.change i true (A.a i) = A.change i false (A.b i))

def Weak (outlet : Fin m) := ∀ i b, A.change i b outlet=0 ∨ A.change i b outlet=outlet.val+2

structure Verified (outlet : Fin m) : Prop where
  pathok : A.PathOK E
  safe : A.ChangesOK E
  diff : A.Separated
  out : A.Weak outlet

def update (i : Fin k) (b : Bool) (g : Fin m → Bool) (v : Fin m) :=
  readVal g (A.change i b v)

variable {A E} {u : Fin m} {g : Fin m → Bool}
theorem valid (p : A.Verified E u) (v : E.Valid g) (i : Fin k) (b : Bool) :
    E.Valid (A.update i b g) := by
  intro j
  unfold update
  rcases p.safe i b j with a|a|a|⟨a,c⟩|⟨a,c⟩
  · simp only [a,zero,Bool.false_eq_true,false_implies]
  · simp [a]
  · rw [a];exact id
  · rw [a,c,copy,copy]
    exact v j
  · rw [a,c,copy,copy]
    intro h
    have h1 := v _ h
    rw [p.pathok.1] at h1
    have h2 := v _ h1
    rw [p.pathok.2.1] at h2
    have h3 := v _ h2
    rw [p.pathok.2.2] at h3
    exact v _ h3

theorem distinct (p : A.Verified E u) (g : Fin m → Bool) (i : Fin k) :
    A.update i false g ≠ A.update i true g := by
  intro eq
  obtain ⟨a,b,h⟩ := p.diff i
  have e := congrFun eq (A.a i)
  have r := congrFun eq (A.b i)
  unfold update at e r
  rw [a,zero] at e
  rw [b,one] at r
  rcases h with q|q
  · rw [q,b,one] at e
    contradiction
  · rw [q,r] at e
    contradiction

open Finset
theorem vary (p : A.Verified E u) (v : E.Valid g) (S : Finset (Fin m))
    (sz : S.card < k) :
    ∃ f, E.Valid f ∧ (∀ x ∈ S, f x=g x) ∧ (∃ x, f x ≠ g x) ∧
      (f u=true → g u=true) ∧ ∀ x, k ≤ A.slot x → f x=g x := by
  have gap : ∃ i : Fin k, i.val ∉ S.image A.slot := by
    by_contra! h
    have sub : range k ⊆ S.image A.slot :=
      fun n hn => h ⟨n,mem_range.mp hn⟩
    have := (card_le_card sub).trans card_image_le
    rw [card_range] at this
    omega
  obtain ⟨i,miss⟩ := gap
  obtain ⟨b,ne⟩ : ∃ b, A.update i b g ≠ g := by
    by_contra! h
    exact distinct p g i ((h false).trans (h true).symm)
  have same (x) (hx : A.slot x ≠ i.val) : A.update i b g x=g x := by
    simp [update,change,hx]
  refine ⟨_,valid p v i b,?_,?_,?_,fun x h => same x (by omega)⟩
  · exact fun x hx => same x (fun he => miss (mem_image.mpr ⟨x,hx,he⟩))
  · by_contra! h
    exact ne (funext h)
  · unfold update
    rcases p.out i b with a|a
    · simp [a]
    · simp [a]
end Moves
end Hex.Honey
