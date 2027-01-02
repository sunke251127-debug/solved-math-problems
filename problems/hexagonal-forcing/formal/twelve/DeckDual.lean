import CutDetect

/-! A complete certificate for a monotone function: each leaf of a finite case split certifies a positive or a negative subpattern. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}

def Contained (s : Finset ℕ) (C : Tests) := ∃ r ∈ C, ∀ i ∈ r, i ∈ s

def Minimal (P : Finset ℕ → Prop) (s : Finset ℕ) :=
  P s ∧ ∀ t, P t → t ⊆ s → t=s

def Blocks (s : Finset ℕ) := ¬∃ t : Finset ℕ, Resolves t ∧ Disjoint s t

abbrev Bundle := List Tests

def checkAt (C : Bundle) (i j : ℕ) (u : List ℕ) : Bool :=
  match C[i]? with
  | none => false
  | some part =>
    match part[j]? with
    | none => false
    | some row => row.all fun x => u.contains x

theorem checked {C : Bundle} {i j : ℕ} (a : checkAt C i j u=true) :
    ∃ r ∈ C.flatten, ∀ x ∈ r, x ∈ u := by
  unfold checkAt at a
  split at a
  · contradiction
  next p h =>
    split at a
    · contradiction
    next r e =>
      exact ⟨r,List.mem_flatten.mpr ⟨p,List.mem_of_getElem? h,List.mem_of_getElem? e⟩,
        fun x m => List.contains_iff_mem.mp (List.all_eq_true.mp a x m)⟩

inductive Diagram where
  | keep (i j : ℕ)
  | drop (i j : ℕ)
  | branch (m : ℕ) (yes no : Diagram)

variable {U V : Bundle}

def Diagram.run (U V : Bundle) : Diagram → List ℕ → List ℕ → Bool
  | .keep i j, u, _ => checkAt V i j u
  | .drop i j, _, v => checkAt U i j v
  | .branch m y n, u, v => y.run U V (m::u) v && n.run U V u (m::v)

theorem Diagram.sufficient {a : Diagram} (h : a.run U V u v=true)
    (l : ∀ i ∈ u, i ∈ s) (r : ∀ i ∈ v, i ∉ s) (q : Meets s U.flatten) :
    Contained s V.flatten := by
  induction a generalizing u v with
  | keep i j =>
    obtain ⟨b,e,p⟩ := checked (show checkAt V i j u=true from h)
    exact ⟨_,e,fun i m => l i (p i m)⟩
  | drop i j =>
    obtain ⟨b,e,p⟩ := checked (show checkAt U i j v=true from h)
    obtain ⟨x,t,f⟩ := q _ e
    exact (r x (p x t) f).elim
  | branch i y n iy ino =>
    rw [run,Bool.and_eq_true] at h
    by_cases m : i ∈ s
    · apply iy h.1 _ r
      intro j z
      rcases List.mem_cons.mp z with rfl|e
      · exact m
      exact l j e
    apply ino h.2 l
    intro j z
    rcases List.mem_cons.mp z with rfl|e
    · exact m
    exact r j e

theorem covered {a : Diagram} (h : a.run U V [] []=true) (q : Meets s U.flatten) :
    Contained s V.flatten :=
  Diagram.sufficient h (by simp) (by simp) q

theorem resolves_up (p : Resolves s) (h : s ⊆ t) : Resolves t :=
  fun _ _ a b v => p a b (fun m z => v m (h z))

end Books.Sections.Panels

end Hex.Honey
