import StepNumber
import ShortSteps

/-! Uniform gap and multiplicity functions with the zero convention for a singleton range. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}
open Low
open scoped Classical
variable {x y u v d : ℕ}

def firstStep (k : ℕ) : ℕ :=
    match k with
    | 4 => 34
    | 9 => 72
    | 10 => 216
    | 12 => 224
    | 13 => 480
    | 14 => 448
    | _ => 0

def smallestStep (k : ℕ) := if 15≤k then stepValue ((k-3)/4) ((k-3)%4) else firstStep k

def closestCount (k : ℕ) : ℕ :=
  if smallestStep k=0 then 0 else if 18≤k ∧ k%8=2 then 2 else 1

theorem step_zero (p : 1≤k) :
    smallestStep k=0 ↔ k=1 ∨ k=2 ∨ k=3 ∨ k=5 ∨ k=6 ∨ k=8 ∨ (7≤k ∧ k%4=3) := by
  by_cases f : 15≤k
  · rw [smallestStep,if_pos f]
    by_cases z : (k-3)%4=0
    · rw [z,stepValue,show stepSize ((k-3)/4) 0=0 by rfl,mul_zero]
      omega
    have s := step_pos ((k-3)/4) (show 1≤(k-3)%4 by omega) (by omega)
    omega
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨
      k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem no_steps (e : ∀ x ∈ bottoms k, ∀ y ∈ bottoms k, x=y) :
    bottomSteps k=∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨x,y⟩,a,b,g,_⟩
  exact g.ne (e x a y b)

theorem single_range (p : T k=1) : bottomSteps k=∅ := by
  obtain ⟨v,h⟩ := Set.ncard_eq_one.mp p
  apply no_steps
  rw [bottoms_image,h,Set.image_singleton]
  simp

theorem single_word (h : Family k n r) (p : 0<n) (z : central n r=peak n r) :
    bottomSteps k=∅ := by
  apply no_steps
  intro x a y b
  have u := h.bottom_bound p a
  have v := h.bottom_bound p b
  rw [z] at u v
  omega

theorem empty_steps (g : CompleteLaw) (v : T 6=1) (p : 1≤k)
    (s : smallestStep k=0) : bottomSteps k=∅ := by
  obtain ⟨a,b,c,_,e⟩ := T_initial
  rcases (step_zero p).mp s with rfl|rfl|rfl|rfl|rfl|rfl|⟨u,j⟩
  · exact single_range a
  · exact single_range b
  · exact single_range c
  · exact single_range e
  · exact single_range v
  · exact single_word (g _ (by decide)) (by decide) rfl
  apply single_word (g _ u) (by omega)
  rw [show (k-3)%4=0 by omega]
  rfl

theorem small_steps (g : CompleteLaw) (p : 1≤k) (b : k<15) (s : smallestStep k≠0) :
    IsLeast (bottomSteps k) (smallestStep k) ∧
    (bottomPairs k (smallestStep k)).ncard=closestCount k := by
  obtain ⟨a,c,d,e,f⟩ := short_cases g
  have h : k=4 ∨ k=9 ∨ k=10 ∨ k=12 ∨ k=13 ∨ k=14 := by
    have := (step_zero p).not.mp s
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact short_four.number
  · exact a.number
  · exact c.number
  · exact d.number
  · exact e.number
  exact f.number

theorem least_step (g : CompleteLaw) (p : 1≤k) (s : smallestStep k≠0) :
    IsLeast (bottomSteps k) (smallestStep k) ∧
    (bottomPairs k (smallestStep k)).ncard=closestCount k := by
  by_cases b : 15≤k
  · have h := g k (by omega)
    have u : 1≤(k-3)%4 := by have := (step_zero p).not.mp s;omega
    have y : 3≤(k-3)/4 := by omega
    rw [closestCount,if_neg s,smallestStep,if_pos b,h.shortest_eq y u,
      shortest_count _ y u h.small]
    refine ⟨h.least_bottom y u,?_⟩
    split_ifs <;> omega
  exact small_steps g p (by omega) s

theorem steps_iff (g : CompleteLaw) (v : T 6=1) (p : 1≤k) :
    bottomSteps k=∅ ↔ smallestStep k=0 := by
  refine ⟨fun e => ?_,empty_steps g v p⟩
  by_contra h
  have u := (least_step g p h).1.1
  rw [e] at u
  contradiction

theorem closest_total (g : CompleteLaw) (v : T 6=1) (p : 1≤k) :
    (bottomPairs k (smallestStep k)).ncard=closestCount k := by
  by_cases z : smallestStep k=0
  · have h : bottomPairs k (smallestStep k)=∅ := by
      by_contra e
      have a : smallestStep k ∈ bottomSteps k := Set.nonempty_iff_ne_empty.mpr e
      rw [empty_steps g v p z] at a
      contradiction
    rw [h,Set.ncard_empty,closestCount,if_pos z]
  exact (least_step g p z).2

end Hex.Honey.Radial
