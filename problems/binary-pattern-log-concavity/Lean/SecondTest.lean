import Patterns.SecondEndpoints

/-! Root certificates, split invariance and the full validity set. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Second
open Filter Set Topology Asymptotics

-- The general formula covers all four orientations and z = 0.
example {Z : ℝ} (w : Family Z) (k : ℕ) (hk : 1 ≤ k) :
    let g := column w.model (w.correction false) k
    let M := (k:ℝ)+1-g
    (fun n : ℕ => w.gap false n k - g - M*Eventual.bend w k/n -
        M*(Second.correction w k - Eventual.bend w k^2/2)/n^2)
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)^3) :=
  gap_error w k hk

example {Z : ℝ} (w v : Family Z) (hb : w.base = v.base) (hs : w.start = v.start)
    (hp : w.a+w.b = v.a+v.b) (hz : w.z = v.z) (n : ℕ) (hn : 1 ≤ n) :
    w.words n = v.words n := Axis.words_eq w v hb hs hp hz n hn

-- Changing just the sign or shifting the bracket invalidates the certificate.
example : Bounds.Check 1 11 1034007434738700 (10^14) false := by decide +kernel
example : ¬Bounds.Check 1 11 1034007434738700 (10^14) true := by decide +kernel
example : ¬Bounds.Check 1 11 1034007434738701 (10^14) false := by decide +kernel

-- Last entry of the triangular table and first entry of the continuation.
example : Bounds.Check 30 31 (Bounds.lower 30 31) (10^14) true :=
  Bounds.small_check (by decide) (by decide) (by decide) (by decide)
example : Bounds.Check 2 33 (Bounds.twoLower 33) (10^14) true :=
  Bounds.two_check (by decide) (by decide) (by decide)

-- The first odd score is 59 for both cutoffs.
example {K : ℕ} (hk : K = 58 ∨ K = 59) :
    ∃ t b : ℝ, 0 < t ∧ firstCoeff 2 59 t = 0 ∧
      1 ≤ b ∧ b < t ∧ IsGreatest (valid 2 K) b := by
  obtain ⟨t,⟨ht,he,⟨b,hb,hg⟩,_⟩,_⟩ := strict_endpoint
    (P:=2) (K:=K) (by unfold negativeCases; omega)
  rw [show firstOddAtLeast K = 59 by rcases hk with rfl|rfl <;> rfl] at he
  exact ⟨t,b,ht,he,hb.1,hb.2,hg⟩

-- The comparison at 691 holds simultaneously for all four splits.
example : ∃ t : ℝ, 0 < t ∧ firstCoeff 3 691 t = 0 ∧ t ∉ valid 3 690 ∧
    ∀ᶠ n in atTop, ∀ w : Family t, w.base = true → w.start = true →
      w.a+w.b = 3 → w.z = t → 0 < w.words n 691 ∧
      w.gap false n 691 < reference 3 690 t := by
  obtain ⟨t,⟨ht,he,⟨b,hb,hg⟩,hu⟩,_⟩ := strict_endpoint
    (P:=3) (K:=690) (by unfold negativeCases; decide)
  exact ⟨t,ht,he,fun h => hb.2.not_ge (hg.2 h),hu⟩

-- On the other side we only conclude strictness for sufficiently long words.
example : ∃ t : ℝ, 0 < t ∧ firstCoeff 2 57 t = 0 ∧
    ∀ᶠ n in atTop, ∀ w : Family t, w.base = true → w.start = true →
      w.a+w.b = 2 → w.z = t → 0 < w.words n 57 ∧
      reference 2 56 t < w.gap false n 57 :=
  (above_endpoint (P:=2) (K:=56) (by unfold positiveCases firstOddAtLeast; decide)).exists
