import Patterns.ConvDownPhase

/-! Consequences for literal weighted counts. The two downward extra
patterns may split their common length in different ways. -/

noncomputable section
open Filter Topology
namespace Patterns.Conv.TwoDown
open Weighted

structure Match (a b : Family) : Prop where
  base₁ : a.base = false
  start₁ : a.start = true
  base₂ : b.base = false
  start₂ : b.start = true
  same : a.a+a.b = b.a+b.b
  weight : a.z = b.z
  pos : 0 < a.z

def combined (a b : Family) (n : ℕ) := convolve (a.words n) (b.words n)

def refMass (a : Family) := squareMass (Weighted.mass a.model)

def over (a b : Family) (k : ℕ) : Prop :=
  ∀ᶠ n in atTop, 0 < combined a b n k ∧ 1 < Conv.gap 0 (combined a b n) k

def under (a b : Family) (k : ℕ) : Prop :=
  ∀ᶠ n in atTop, 0 < combined a b n k ∧ Conv.gap 0 (combined a b n) k < 1

namespace Match
variable {a b : Family} (h : Match a b)
include h

theorem leading : Leading 0 (combined a b) (refMass a) := by
  have ha := Leading.words a
  have hb := Leading.words b
  have hm : b.model = a.model := by
    have hs : (a.a:ℝ)+a.b=(b.a:ℝ)+b.b := by exact_mod_cast h.same
    simp [Family.model, h.base₁,h.start₁,h.base₂,h.start₂,hs,h.weight]
  have h₁ : a.model.rowShift = 0 := by simp [Family.model, h.base₁]
  have h₂ : a.model.degreeShift = 0 := by simp [Family.model, h.base₁]
  rw [hm] at hb
  simp only [h₁,h₂,Nat.add_zero] at ha hb
  exact ha.product hb

theorem limit (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => Conv.gap 0 (combined a b n) k) atTop (𝓝 (gapLimit 0 (refMass a) k)) :=
  by simpa only [Nat.cast_zero] using h.leading.gap_tendsto k hk

theorem over_of_neg (k : ℕ) (hk : 1 ≤ k) (ht : turan (refMass a) k < 0) :
    over a b k := by
  simpa only [Nat.cast_zero, over] using h.leading.above k hk ht

theorem under_of_pos (k : ℕ) (hk : 1 ≤ k) (ht : 0 < turan (refMass a) k) :
    under a b k := by
  simpa only [Nat.cast_zero, under] using h.leading.below k hk ht

private theorem roots :
    ∃ r : Roots, r.d-r.h = a.model.p ∧ r.d*r.h = a.z ∧
      refMass a = squareMass r.coeff := by
  obtain ⟨r,hp,hz⟩ := Roots.exists_of_weight a.model.hp h.pos a.hz'
  have ht : a.model.boundary = 1 := by simp [Family.model, h.base₁,h.start₁]
  exact ⟨r,hp,hz,congrArg squareMass (r.mass_eq a.model hp.symm hz.symm ht)⟩

theorem even (j : ℕ) : over a b (2*j+2) := by
  apply h.over_of_neg _ (by omega)
  obtain ⟨r,_,_,hr⟩ := h.roots
  rw [hr]
  exact r.even_column j

theorem low (hw : 4*a.z ≤ 3*a.model.p^2) (j : ℕ) :
    over a b (2*j+1) := by
  apply h.over_of_neg _ (by omega)
  obtain ⟨r,hp,hz,hr⟩ := h.roots
  rw [hr]
  exact r.below_critical (by rwa [hp,hz]) j

theorem high (hw : 3*a.model.p^2 < 4*a.z) :
    ∀ᶠ j : ℕ in atTop, under a b (2*j+1) := by
  obtain ⟨r,hp,hz,hr⟩ := h.roots
  filter_upwards [r.above_critical (by rwa [hp,hz])] with j hj
  apply h.under_of_pos _ (by omega)
  rwa [hr]

/-- Exact criterion, including the boundary case. The length threshold
may depend on the score. -/
theorem criterion :
    (∀ᶠ j : ℕ in atTop, under a b (2*j+1)) ↔ 3*a.model.p^2 < 4*a.z := by
  refine ⟨fun hw => lt_of_not_ge fun he => ?_, h.high⟩
  obtain ⟨j,hj⟩ := hw.exists
  obtain ⟨n,hn,hm⟩ := (Filter.Eventually.and hj (h.low he j)).exists
  exact (lt_asymm hn.2 hm.2)

theorem length_three :
    (∀ᶠ j : ℕ in atTop, under a b (2*j+1)) ↔ a.a+a.b = 1 ∧ 3/4 < a.z := by
  rw [h.criterion]
  have hp : a.model.p = ((a.a+a.b:ℕ):ℝ) := by simp [Family.model]
  rw [hp]
  by_cases h1 : a.a+a.b = 1
  · rw [h1, Nat.cast_one]
    constructor
    · intro hw
      exact ⟨rfl, by linarith⟩
    · intro hw
      linarith [hw.2]
  · have h2 : (2:ℝ) ≤ ((a.a+a.b:ℕ):ℝ) := by
      exact_mod_cast (show 2 ≤ a.a+a.b by have := a.hp; omega)
    simp only [h1, false_and, iff_false]
    nlinarith [a.hz']

/-- The first nonpositive excess propagates strictly to larger odd scores. -/
theorem after {i j : ℕ} (hij : i < j) (hi : 0 ≤ turan (refMass a) (2*i+1)) :
    under a b (2*j+1) := by
  apply h.under_of_pos _ (by omega)
  obtain ⟨r,_,_,hr⟩ := h.roots
  rw [hr] at hi ⊢
  exact r.persists hij hi

end Match
end Patterns.Conv.TwoDown
