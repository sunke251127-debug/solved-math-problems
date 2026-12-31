import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Labelled arcs, finite reachability and component representatives.
No acyclicity or absence of parallel arcs is assumed. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}

variable {r : ι → ι}

/-- A set closed under all arcs and containing x must contain y. -/
def Walk (E : Finset σ) (f g : σ → ι) (x y : ι) : Prop :=
  ∀ S : ι → Prop, (∀ a ∈ E, S (f a) → S (g a)) → S x → S y

def Tied (E : Finset σ) (f g : σ → ι) (x y : ι) : Prop :=
  Walk E f g x y ∧ Walk E f g y x

def InRange (E : Finset σ) (V : Finset ι) (f g : σ → ι) : Prop :=
  ∀ a ∈ E, f a ∈ V ∧ g a ∈ V

def Needed [DecidableEq σ] (E : Finset σ) (f g : σ → ι) : Prop :=
  ∀ a ∈ E, ¬ Walk (E.erase a) f g (f a) (g a)

theorem Walk.self (x : ι) : Walk E f g x x := fun _ _ h => h

theorem Walk.arc (h : e ∈ E) : Walk E f g (f e) (g e) :=
  fun _ c => c _ h

theorem Walk.trans (h : Walk E f g x y) (k : Walk E f g y z) :
    Walk E f g x z := fun S c a => k S c (h S c a)

theorem Walk.mono (h : Walk E f g x y) (k : E ⊆ F) :
    Walk F f g x y := fun S c => h S (fun a h' => c a (k h'))

theorem Walk.flip (h : Walk E f g x y) : Walk E g f y x := by
  intro S c a
  by_contra b
  exact h (fun i => ¬S i) (fun e he hs t => hs (c e he t)) b a

theorem Tied.self (x : ι) : Tied E f g x x := ⟨Walk.self x,Walk.self x⟩

theorem Tied.swap (h : Tied E f g x y) : Tied E f g y x := h.symm

theorem Tied.trans (h : Tied E f g x y) (k : Tied E f g y z) :
    Tied E f g x z := ⟨h.1.trans k.1,k.2.trans h.2⟩

/-- Deleting an external arc leaves every strong component intact. -/
theorem Tied.delete [DecidableEq σ] (h : Tied E f g x y) (ext : ¬ Tied E f g (f e) (g e)) :
    Walk (E.erase e) f g x y := by
  intro S c hx
  have cl : ∀ a ∈ E,
      (Walk E f g x (f a) ∧ (Walk E f g (f a) x → S (f a))) →
      (Walk E f g x (g a) ∧ (Walk E f g (g a) x → S (g a))) := by
    rintro a ha ⟨u,v⟩
    have w : Walk E f g (f a) (g a) := Walk.arc ha
    refine ⟨u.trans w, fun q => ?_⟩
    have ne : a ≠ e := by
      intro eq
      subst a
      exact ext ⟨w,q.trans u⟩
    exact c a (mem_erase.mpr ⟨ne,ha⟩) (v (w.trans q))
  exact (h.1 (fun i => Walk E f g x i ∧ (Walk E f g i x → S i)) cl
    ⟨Walk.self x,fun _ => hx⟩).2 h.2

/-- Class representatives for vertices in V. -/
structure Roots (E : Finset σ) (V : Finset ι) (f g : σ → ι) (r : ι → ι) : Prop where
  mem : ∀ i ∈ V, r i ∈ V
  tie : ∀ i ∈ V, Tied E f g i (r i)
  same : ∀ i ∈ V, ∀ j ∈ V, Tied E f g i j → r i = r j

theorem Roots.iff (h : Roots E V f g r) (a : x ∈ V) (b : y ∈ V) :
    r x = r y ↔ Tied E f g x y := by
  refine ⟨?_,h.same x a y b⟩
  intro eq
  have u := h.tie x a
  rw [eq] at u
  exact u.trans (h.tie y b).swap

theorem Roots.idem (h : Roots E V f g r) (a : x ∈ V) :
    r (r x) = r x := h.same _ (h.mem _ a) _ a (h.tie _ a).swap

theorem Roots.flip (h : Roots E V f g r) : Roots E V g f r where
  mem := h.mem
  tie i m := ⟨(h.tie i m).2.flip,(h.tie i m).1.flip⟩
  same i m j n u := h.same i m j n ⟨u.2.flip,u.1.flip⟩

theorem roots_exist (E : Finset σ) (V : Finset ι) (f g : σ → ι) :
    ∃ r, Roots E V f g r := by
  classical
  let C := fun i => V.filter (Tied E f g i)
  have ok (i) (h : i ∈ V) : (C i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨h,Tied.self i⟩⟩
  let pick := fun (S : Finset ι) (i : ι) => if h : S.Nonempty then h.choose else i
  let r := fun i => pick (C i) i
  have valid (i) (h : i ∈ V) : r i ∈ C i := by
    simp only [r,pick,dif_pos (ok i h)]
    exact (ok i h).choose_spec
  refine ⟨r,fun i h => (mem_filter.mp (valid i h)).1,
    fun i h => (mem_filter.mp (valid i h)).2,?_⟩
  intro i hi j hj t
  have eq : C i = C j := by
    ext a
    simp only [C,mem_filter]
    exact and_congr_right fun _ => ⟨t.swap.trans,t.trans⟩
  simp only [r,pick,eq,dif_pos (ok j hj)]

end Screening.Layers
