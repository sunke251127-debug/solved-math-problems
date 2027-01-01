import TreeMask

namespace Screening.TreeTests
open Finset
open scoped Classical

variable {ι : Type} {D : Test ι} {F : Finset ι} {s x y : ι → Bool}

def fits (F : Finset ι) (s x : ι → Bool) := ∀ i ∉ F, x i=s i

def steady (D : Test ι) (F : Finset ι) (s : ι → Bool) :=
  ∀ z t : State ι, fits F s z.1 → fits F s t.1 → (hit D z ↔ hit D t)

theorem differ_free (p : fits F s x) (q : fits F s y) {i : ι}
    (d : x i ≠ y i) : i ∈ F := by
  by_contra j
  exact d ((p i j).trans (q i j).symm)

theorem constant_or_exclude (h : ¬detects D) (F : Finset ι) (s : ι → Bool) :
    steady D F s ∨ ∃ i ∈ F, ∃ a, ∀ z : State ι, z.1 i=a → ¬hit D z := by
  by_cases p : ∃ z : State ι, fits F s z.1 ∧ hit D z
  · obtain ⟨⟨x,b⟩,u,v⟩ := p
    by_cases k : ∀ z : State ι, fits F s z.1 → hit D z
    · exact .inl (fun z t hz ht => iff_of_true (k z hz) (k t ht))
    right
    obtain ⟨⟨y,c⟩,q,g⟩ := show ∃ z : State ι, fits F s z.1 ∧ ¬hit D z from by
      by_contra n
      exact k fun z hz => Classical.byContradiction (fun j => n ⟨z,hz,j⟩)
    have a : ¬hit D (y,b) := mt (insensitive h y b c).mp g
    by_contra bad
    apply a
    constructor
    · by_cases ll : D.left=true
      · exact .inl ll
      rcases v.1 with l|⟨r,j,e⟩
      · exact .inl l
      refine .inr ⟨r,j,?_⟩
      intro i
      change (i,y i) ∈ D.slots
      by_contra d
      have ne : x i ≠ y i := by intro l; rw [← l] at d; exact d (e i)
      apply bad
      refine ⟨i,differ_free u q ne,y i,?_⟩
      intro z hz j
      rcases j.1 with f|⟨_,_,t⟩
      · exact ll f
      rw [← hz] at d
      exact d (t i)
    by_cases rr : D.right=true
    · exact .inl rr
    rcases v.2 with l|⟨j,e⟩
    · exact .inl l
    refine .inr ⟨j,?_⟩
    intro i
    change (i,!y i) ∈ D.slots
    by_contra d
    have ne : x i ≠ y i := by intro l; rw [← l] at d; exact d (e i)
    apply bad
    refine ⟨i,differ_free u q ne,y i,?_⟩
    intro z hz j
    rcases j.2 with f|⟨_,t⟩
    · exact rr f
    rw [← hz] at d
    exact d (t i)
  left
  exact fun z t u v => iff_of_false (fun g => p ⟨z,u,g⟩) (fun g => p ⟨t,v,g⟩)

end Screening.TreeTests
