import Patterns.WordModel

namespace Patterns

/-- Pascal's binomial coefficient on nonnegative indices. -/
def runChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => runChoose n k + runChoose n (k+1)

/-- Extension by zero whenever either index is negative. -/
def runBin : Int → Int → Nat
  | .ofNat n, .ofNat k => runChoose n k
  | _, _ => 0

theorem runBin_top_neg {a : Int} (ha : a < 0) (b : Int) : runBin a b = 0 := by
  cases a with
  | ofNat n => change (n : Int) < 0 at ha; omega
  | negSucc n => rfl

theorem runBin_low_neg (a : Int) {b : Int} (hb : b < 0) : runBin a b = 0 := by
  cases b with
  | ofNat n => change (n : Int) < 0 at hb; omega
  | negSucc n => cases a <;> rfl

theorem runBin_zero (k : Int) : runBin 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | ofNat k => cases k <;> rfl
  | negSucc k => rfl

theorem runBin_one (k : Int) : runBin 1 k = if k = 0 ∨ k = 1 then 1 else 0 := by
  cases k with
  | ofNat k => cases k with
               | zero => rfl
               | succ k => cases k <;> rfl
  | negSucc k => rfl

theorem runBin_pascal (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    runBin a b = runBin (a-1) (b-1) + runBin (a-1) b := by
  have pred (j : Nat) : Int.ofNat (j+1) - 1 = Int.ofNat j := by
    change ((j+1 : Nat) : Int) - 1 = (j : Int)
    omega
  cases a with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero =>
      cases b with
      | ofNat k => cases k with
                   | zero => exact False.elim ((by decide : ¬(Int.ofNat 0 ≠ 0 ∨ Int.ofNat 0 ≠ 0)) h)
                   | succ k => rfl
      | negSucc k => rfl
    | succ n =>
      rw [pred]
      cases b with
      | negSucc k => cases n <;> rfl
      | ofNat k => cases k with
                   | zero => cases n <;> rfl
                   | succ k => rw [pred]; rfl

private def runFormula (n : Int) : PrefixPhase → Int → Int → Nat
  | .zero, q, k => runBin q (k+1-q) * runBin (n-q) k
  | .shortOne, q, k => runBin q (k-q) * runBin (n-q-1) (k-1)
  | .longOne, q, k => runBin q (k-q) * runBin (n-q-1) k

private theorem zero_step (n q k : Int) (hn : 1 ≤ n) :
    runFormula (n+1) .zero q k =
    runFormula n .zero q k + runFormula n .shortOne (q-1) k +
    runFormula n .longOne (q-1) (k-1) := by
  simp only [runFormula]
  rw [show k-(q-1) = k+1-q by omega, show n-(q-1)-1=n-q by omega,
      show k-1-(q-1)=k-q by omega]
  by_cases p : q = 0 ∧ k+1-q=0
  · obtain ⟨e,f⟩ := p
    have kneg : k < 0 := by omega
    rw [runBin_low_neg _ kneg, runBin_low_neg _ kneg, runBin_low_neg _ (show k-1<0 by omega)]
    simp
  by_cases p' : n+1-q=0 ∧ k=0
  · have hz : k+1-q<0 := by omega
    simp [runBin_low_neg _ hz, runBin_low_neg _ (show k-q<0 by omega)]
  have h₁ := runBin_pascal q (k+1-q) (by omega)
  have h₂ := runBin_pascal (n+1-q) k (by omega)
  rw [show k+1-q-1 = k-q by omega] at h₁
  rw [show n+1-q-1 = n-q by omega] at h₂
  rw [h₂, Nat.mul_add, h₁]
  simp only [Nat.add_mul]
  omega

private theorem short_step (n q k : Int) :
    runFormula (n+1) .shortOne q k = runFormula n .zero q (k-1) := by
  simp only [runFormula]
  rw [show n+1-q-1=n-q by omega, show k-1+1-q=k-q by omega]

private theorem long_step (n q k : Int) (hn : 1 ≤ n) :
    runFormula (n+1) .longOne q k =
    runFormula n .shortOne q k + runFormula n .longOne q k := by
  simp only [runFormula]
  rw [show n+1-q-1=n-q by omega, ← Nat.mul_add]
  by_cases p : n-q=0 ∧ k=0
  · simp [runBin_low_neg _ (show k-q<0 by omega)]
  rw [runBin_pascal (n-q) k (by omega)]

private theorem runFormula_base (a : PrefixPhase) (q k : Int) :
    refinedWords 1 a q k = runFormula 1 a q k := by
  have hneg : ∀ i : Int, i < 0 → ∀ j, runBin i j = 0 := fun i hi j => runBin_top_neg hi j
  by_cases q0 : q = 0
  · subst q
    cases a <;> simp [refinedWords, wordSum, wordIndicator, prefixPhase, patternScore, zeroRuns,
      runFormula, runBin_zero, runBin_one] <;> (repeat' split) <;> omega
  by_cases q1 : q = 1
  · subst q
    cases a <;> simp [refinedWords, wordSum, wordIndicator, prefixPhase, patternScore, zeroRuns,
      runFormula, runBin_zero, runBin_one, hneg (-1) (by decide)] <;> (repeat' split) <;> omega
  by_cases qneg : q < 0
  · cases a <;> simp [refinedWords, wordSum, wordIndicator, prefixPhase, patternScore, zeroRuns,
      runFormula, hneg q qneg, Ne.symm q0, Ne.symm q1]
  · have hh : 1-q<0 := by omega
    cases a <;> simp [refinedWords, wordSum, wordIndicator, prefixPhase, patternScore, zeroRuns,
      runFormula, hneg _ hh, hneg _ (show 1-q-1<0 by omega), Ne.symm q0, Ne.symm q1]

private theorem refined_formula (n : Nat) (a : PrefixPhase) (q k : Int) :
    refinedWords (n+1) a q k = runFormula (n+1) a q k := by
  induction n generalizing a q k with
  | zero => exact runFormula_base a q k
  | succ n ih =>
    cases a with
    | zero => rw [refined_zero_succ, ih, ih, ih, ← zero_step _ _ _ (by omega)]; rfl
    | shortOne => rw [refined_short_succ, ih, ← short_step]; rfl
    | longOne => rw [refined_long_succ, ih, ih, ← long_step _ _ _ (by omega)]; rfl

/-- Contribution of exactly q zero runs, summed over all three initial phases. -/
theorem word_run_class (n : Nat) (q k : Int) :
    refinedWords n .zero q k + refinedWords n .shortOne q k + refinedWords n .longOne q k =
    runBin (q+1) (k+1-q) * runBin (n-q) k := by
  rw [Nat.add_assoc, ← refined_long_succ, refined_formula n]
  simp only [runFormula, show (n : Int)+1-q-1=n-q by omega]
  have hzero : refinedWords n .zero q k = runBin q (k+1-q) * runBin (n-q) k := by
    cases n with
    | succ n => exact refined_formula n .zero q k
    | zero =>
      simp [refinedWords, wordSum, wordIndicator, prefixPhase]
      by_cases h : q < 0
      · simp [runBin_top_neg h]
      by_cases h' : 0 < q
      · simp [runBin_top_neg (show -q<0 by omega)]
      have hq : q=0 := by omega
      subst q
      simp [runBin_zero]
      (repeat' split) <;> omega
  rw [hzero, ← Nat.add_mul]
  by_cases h : q+1=0 ∧ k+1-q=0
  · have hk : k < 0 := by omega
    simp [runBin_low_neg _ hk]
  have hp := runBin_pascal (q+1) (k+1-q) (by omega)
  rw [show q+1-1=q by omega, show k+1-q-1=k-q by omega] at hp
  rw [hp, Nat.add_comm]

/-- Sum of the terms with 0 ≤ index < N. -/
def runSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => runSum n f + f n

private theorem wordSum_runSum (n N : Nat) (f : Nat → List Bool → Nat) :
    wordSum n (fun p => runSum N (fun q => f q p)) = runSum N (fun q => wordSum n (f q)) := by
  induction N with
  | zero =>
    simp only [runSum]
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ N ih => simp only [runSum, wordSum_add, ih]

private theorem runSum_delta (N i c : Nat) :
    runSum N (fun q => if i=q then c else 0) = if i<N then c else 0 := by
  induction N with
  | zero => simp [runSum]
  | succ n ih => simp only [runSum, ih]; (repeat' split) <;> omega

/-- Closed formula from the literal count of overlapping factors, for all lengths n+1. -/
theorem wordCount_eq_runSum (n k : Nat) :
    wordCount (n+1) k = runSum (n+1) (fun q =>
      runBin ((q:Int)+1) ((k:Int)+1-q) * runBin ((n:Int)-q) k) := by
  have hformula : (fun q : Nat => runBin ((q:Int)+1) ((k:Int)+1-q) * runBin ((n:Int)-q) k) =
      (fun q : Nat => refinedWords n .zero q k + refinedWords n .shortOne q k + refinedWords n .longOne q k) :=
    funext fun q => (word_run_class n q k).symm
  rw [hformula]
  unfold wordCount refinedWords
  simp only [← wordSum_add]
  rw [← wordSum_runSum]
  apply wordSum_congr_length
  intro p hp
  have hq : zeroRuns p < n+1 := by have := zeroRuns_le_length p; omega
  have h (q : Nat) :
      wordIndicator .zero q k p + wordIndicator .shortOne q k p + wordIndicator .longOne q k p =
        if zeroRuns p=q then (if patternScore (p++[true])=k then 1 else 0) else 0 := by
    cases e : prefixPhase p <;> simp [wordIndicator, e] <;> (repeat' split) <;> omega
  simp only [h, runSum_delta, if_pos hq]

end Patterns
