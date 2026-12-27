import MoveUnion
import TreeAmount

/-! A strict comparison at an exposed bit. Removing an active bit
preserves feasibility, but the reverse injection misses a constant
assignment because every used terminal has a local opposite. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

theorem reverse_twice (b : D.Block) (f : D.Block → Bool) :
    reverseAt b (reverseAt b f)=f := by
  funext y
  by_cases p : y=b
  · subst y
    simp only [reverse_eq,Bool.not_not]
  rw [reverse_other p,reverse_other p]

theorem turn_off (a : D.Separated) (m : t.val ∈ D.scope S) (p : s ∈ D.forms S)
    (b : D.activeAt t s=true) :
    reverseAt t.val s ∈ D.forms S ∧ D.activeAt t (reverseAt t.val s)=false := by
  have c : s t.val=D.hue t.val := D.when_active.mp b
  refine ⟨(D.can_move.mp ((D.on_set p).mpr ⟨m,?_⟩)).2,?_⟩
  · intro i e u g v w r z
    have d := mem_minima.mp (D.hue_side a t)
    by_cases j : u=t.val
    · subst u
      rw [reverse_eq,c] at z
      have l : D.hue t.val=false := by simpa using z
      rw [l] at d
      rw [show v=t.val from d v r,reverse_eq,c,z]
    rw [reverse_other j] at z
    have h := (D.in_forms.mp p).1 i e u g v w r z
    by_cases k : v=t.val
    · subst v
      rw [← c,h] at d
      exact (j (d u r)).elim
    rw [reverse_other k,h]
  simp only [D.when_cold,lit,reverse_eq,c]
  cases D.hue t.val <;> decide

theorem missed_off (a : D.Separated) (m : t ∈ D.freeEnds S) :
    ∃ s ∈ D.forms S, D.activeAt t s=false ∧ reverseAt t.val s ∉ D.forms S := by
  letI : Nonempty D.Area := ⟨(D.end_in.mp m).choose⟩
  let c := !D.hue t.val
  let g := fun _ : D.Block => c
  have p : g ∈ D.forms univ := D.global_form.mpr fun _ _ _ => id
  have v := D.end_label m
  have r := D.trim_agree S g
  refine ⟨_,D.trim_form p (subset_univ S),?_,?_⟩
  · rw [← D.same_active.mpr (r _ v)]
    simp [lit,g,c]
  obtain ⟨i,e,w,_⟩ := D.end_in.mp m
  have u := D.hue_port a (D.at_area.mpr (D.at_joint.mp w).1)
  obtain ⟨b,l,h⟩ := D.local_source (i:=i) (b:=t.val) c (.inr (by simpa [c] using u))
  have j := (D.atPort.mp l).1
  have k := (D.atPort.mp u).1
  have n : b ≠ t.val := by
    intro e
    subst b
    exact D.not_both a (D.hue_side a t) (D.atPort.mp l).2
  have y : reverseAt t.val (D.trimRow S g) b=c :=
    (reverse_other n _).trans (r _ (D.in_scope.mpr ⟨i,e,j⟩)).symm
  have z : reverseAt t.val (D.trimRow S g) t.val=(!c) := by
    rw [reverse_eq,← r _ v]
  intro f
  have d := (D.in_forms.mp f).1 i e
  cases q : c
  · rw [q] at y z h
    have := d _ k _ j h z
    simp [y] at this
  rw [q] at y z h
  have := d _ j _ k h y
  simp [z] at this

end Hex.Honey.World
