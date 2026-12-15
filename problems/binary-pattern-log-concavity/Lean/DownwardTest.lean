import Patterns

/-! Read all assertions from the public entry point. -/

noncomputable section
open Patterns Patterns.Conv Patterns.Conv.TwoDown Filter Topology

-- The proof allows independently chosen splits 100 and 110.
example : 1 < gap 0 (words false true 246126) 7 :=
  ((seven false true 246126 (by decide)).2.1).mpr (by decide)

example : gap 0 (words true false 246127) 7 < 1 :=
  ((seven true false 246127 (by decide)).2.2).mpr le_rfl

example (n : ℕ) (h : 178726 ≤ n) (h' : n < 246127) :
    1 < gap 0 (words false false n) 7 ∧ gap 0 (words false false n) 9 < 1 :=
  ⟨(seven false false n (by omega)).2.1.mpr h', (nine false false n (by omega)).2.2.mpr h⟩

example (x y : Bool) (j : ℕ) :
    (∀ᶠ n in atTop, 0 < words x y n (2*j+1) ∧ gap 0 (words x y n) (2*j+1) < 1) ↔
    3 ≤ j := by
  rw [odd_iff]
  omega

example : Tendsto (fun n => gap 0 (words true false n) 7)
    atTop (𝓝 ((6486985:ℝ)/6487209)) := seven_limit true false

private def down (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) : Weighted.Family :=
  ⟨false,true,0,1,by decide,z,hz.le,hu⟩

private theorem hits (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    Match (down z hz hu) (down z hz hu) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,hz⟩

-- Here under and over each include eventual positive support.
example (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    (∀ᶠ j : ℕ in atTop, under (down z hz hu) (down z hz hu) (2*j+1)) ↔ 3/4 < z := by
  rw [(hits z hz hu).length_three]
  exact and_iff_right rfl

example (j : ℕ) :
    over (down (3/4) (by norm_num) (by norm_num))
      (down (3/4) (by norm_num) (by norm_num)) (2*j+1) := by
  apply (hits _ _ _).low _ j
  norm_num [down, Weighted.Family.model]

example (j : ℕ) :
    over (family false) (family true) (2*j+2) :=
  (match_unit false true).even j

-- Two unit shifts combine to a double shift.
example {a b : ℕ → ℕ → ℝ} {A B : ℕ → ℝ} (ha : Leading 1 a A) (hb : Leading 1 b B) :
    Leading 2 (fun n => convolve (a n) (b n)) (massProduct 1 1 A B) :=
  ha.product hb
