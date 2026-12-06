import EditCode.Model

namespace EditCode

/-- The ends of a six-digit base-three numeral, with leading zeroes. -/
def firstSymbol (w : Word) : Fin 3 := ⟨w.val / 243, by have := w.isLt; omega⟩
def lastSymbol (w : Word) : Fin 3 := ⟨w.val % 3, by omega⟩

def symbolSection {α : Type} (xs : List α) (label : α → Fin 3) (i : Fin 3) : List α :=
  xs.filter (fun x => label x == i)

def symbolCount {α : Type} (xs : List α) (label : α → Fin 3) (i : Fin 3) : Nat :=
  (symbolSection xs label i).length

private theorem cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem symbolCount_sum {α : Type} (xs : List α) (label : α → Fin 3) :
    symbolCount xs label 0 + symbolCount xs label 1 + symbolCount xs label 2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases cases3 (label x) with h | h | h <;>
      simp [symbolCount, symbolSection, h] at ih ⊢ <;> omega

theorem balanced_of_cap {α : Type} {xs : List α} (label : α → Fin 3) (ht : xs.length = 36)
    (hc : ∀ i, symbolCount xs label i ≤ 12) : ∀ i, symbolCount xs label i = 12 := by
  have hs := symbolCount_sum xs label
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  intro i
  rcases cases3 i with rfl | rfl | rfl <;> omega

abbrev Matrix3 := Fin 3 → Fin 3 → Nat

def endMatrix (xs : List Word) : Matrix3 :=
  fun i j => symbolCount (symbolSection xs firstSymbol i) lastSymbol j

def RowSum (m : Matrix3) (i : Fin 3) := m i 0 + m i 1 + m i 2
def ColSum (m : Matrix3) (j : Fin 3) := m 0 j + m 1 j + m 2 j
def Balanced (m : Matrix3) : Prop := (∀ i, RowSum m i = 12) ∧ (∀ j, ColSum m j = 12)

theorem endMatrix_row (xs : List Word) (i : Fin 3) :
    RowSum (endMatrix xs) i = symbolCount xs firstSymbol i :=
  symbolCount_sum _ _

private theorem section_comm {α : Type} (xs : List α) (f g : α → Fin 3) (i j : Fin 3) :
    symbolSection (symbolSection xs f i) g j = symbolSection (symbolSection xs g j) f i := by
  simp [symbolSection, List.filter_filter, Bool.and_comm]

theorem endMatrix_col (xs : List Word) (j : Fin 3) :
    ColSum (endMatrix xs) j = symbolCount xs lastSymbol j := by
  simpa only [ColSum, endMatrix, symbolCount, section_comm xs firstSymbol lastSymbol] using
    (symbolCount_sum (symbolSection xs lastSymbol j) firstSymbol)

theorem balanced_ends {xs : List Word} (ht : xs.length = 36)
    (hf : ∀ i, symbolCount xs firstSymbol i ≤ 12)
    (hl : ∀ j, symbolCount xs lastSymbol j ≤ 12) : Balanced (endMatrix xs) :=
  ⟨fun i => (endMatrix_row xs i).trans (balanced_of_cap _ ht hf i),
   fun j => (endMatrix_col xs j).trans (balanced_of_cap _ ht hl j)⟩

/-- Four upper-left entries determine a matrix with all margins equal to 12. -/
structure Corners where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Corners.matrix (p : Corners) (i j : Fin 3) : Nat :=
  match i.val, j.val with
  | 0, 0 => p.a
  | 0, 1 => p.b
  | 0, _ => 12 - (p.a + p.b)
  | 1, 0 => p.c
  | 1, 1 => p.d
  | 1, _ => 12 - (p.c + p.d)
  | _, 0 => 12 - (p.a + p.c)
  | _, 1 => 12 - (p.b + p.d)
  | _, _ => p.a + p.b + p.c + p.d - 12

def cornersOf (m : Matrix3) : Corners := ⟨m 0 0, m 0 1, m 1 0, m 1 1⟩

theorem recover_matrix {m : Matrix3} (hm : Balanced m) : (cornersOf m).matrix = m := by
  obtain ⟨hr, hc⟩ := hm
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have c0 := hc 0
  have c1 := hc 1
  dsimp [RowSum, ColSum] at r0 r1 r2 c0 c1
  funext i j
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;>
    dsimp [cornersOf, Corners.matrix] <;> omega

def max3 (a b c : Nat) := max a (max b c)

def matrixPeak (m : Matrix3) : Nat :=
  max3 (max3 (m 0 0) (m 0 1) (m 0 2))
       (max3 (m 1 0) (m 1 1) (m 1 2))
       (max3 (m 2 0) (m 2 1) (m 2 2))

theorem matrixPeak_range {m : Matrix3} (hm : Balanced m) (bound : ∀ i j, m i j ≤ 7) :
    4 ≤ matrixPeak m ∧ matrixPeak m ≤ 7 := by
  have row := hm.1 0
  dsimp [RowSum] at row
  have h00 := bound 0 0
  have h01 := bound 0 1
  have h02 := bound 0 2
  have h10 := bound 1 0
  have h11 := bound 1 1
  have h12 := bound 1 2
  have h20 := bound 2 0
  have h21 := bound 2 1
  have h22 := bound 2 2
  unfold matrixPeak max3
  omega

/-- All nine cells must have size four when none has more than four. -/
theorem all_four_of_cap_four {m : Matrix3} (hm : Balanced m) (h : ∀ i j, m i j ≤ 4) :
    ∀ i j, m i j = 4 := by
  intro i j
  have hr := hm.1 i
  dsimp [RowSum] at hr
  have h0 := h i 0
  have h1 := h i 1
  have h2 := h i 2
  rcases cases3 j with rfl | rfl | rfl <;> omega

theorem bound_iff_no36 :
    (∀ xs : List Word, ValidCode xs → xs.length ≤ 35) ↔
      ¬ ∃ xs : List Word, ValidCode xs ∧ xs.length = 36 := by
  constructor
  · rintro h ⟨xs, hc, hn⟩
    have := h xs hc
    omega
  · intro h xs hc
    by_cases ok : xs.length ≤ 35
    · exact ok
    · have enough : 36 ≤ xs.length := by omega
      exact (h ⟨xs.take 36, hc.take 36, by simp [List.length_take, Nat.min_eq_left enough]⟩).elim

def cornerUniverse : List Corners :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b =>
    (List.range 8).flatMap fun c => (List.range 8).map fun d => ⟨a, b, c, d⟩

theorem corners_mem {m : Matrix3} (h : ∀ i j, m i j ≤ 7) :
    cornersOf m ∈ cornerUniverse := by
  simp only [cornerUniverse, cornersOf, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨m 0 0, by have := h 0 0; omega, m 0 1, by have := h 0 1; omega,
    m 1 0, by have := h 1 0; omega, m 1 1, by have := h 1 1; omega, rfl⟩

def EnumeratedMatrix (xs : List Word) (p : Corners) : Prop :=
  endMatrix xs = p.matrix ∧ Balanced p.matrix ∧ 4 ≤ matrixPeak p.matrix ∧ matrixPeak p.matrix ≤ 7

/-- Upper bound given the finite branch obligations; this theorem makes every premise explicit. -/
theorem upper_from_branches
    (firstCap : ∀ xs : List Word, ValidCode xs → xs.length = 36 →
      ∀ i, symbolCount xs firstSymbol i ≤ 12)
    (lastCap : ∀ xs : List Word, ValidCode xs → xs.length = 36 →
      ∀ i, symbolCount xs lastSymbol i ≤ 12)
    (cellCap : ∀ xs : List Word, ValidCode xs → ∀ i j, endMatrix xs i j ≤ 7)
    (noMatrix : ∀ p ∈ cornerUniverse,
      ¬ ∃ xs : List Word, ValidCode xs ∧ xs.length = 36 ∧ EnumeratedMatrix xs p) :
    ∀ xs : List Word, ValidCode xs → xs.length ≤ 35 := by
  apply bound_iff_no36.mpr
  rintro ⟨xs,hc,hn⟩
  have hm := balanced_ends hn (firstCap xs hc hn) (lastCap xs hc hn)
  have bound := cellCap xs hc
  have hp := matrixPeak_range hm bound
  have he := recover_matrix hm
  apply noMatrix (cornersOf (endMatrix xs)) (corners_mem bound)
  refine ⟨xs, hc, hn, he.symm, ?_⟩
  rw [he]
  exact ⟨hm, hp⟩

end EditCode
