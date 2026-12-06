import EditCode.CatalogueSearch
import EditCode.Cell
import EditCode.PackedAdjNative

namespace EditCode.CatalogueData

open CatalogueSearch (Slot Domains)
abbrev Mid := Four.Vertex

def ends (s : Slot) : Digit × Digit := (⟨s.val / 3,by omega⟩,⟨s.val % 3,by omega⟩)
def makeWord (s : Slot) (v : Mid) : Word :=
  ⟨243*(ends s).1.val + 3*v.val + (ends s).2.val,by have := (ends s).1.isLt; have := (ends s).2.isLt; omega⟩
def slot (w : Word) : Slot := ⟨3*(firstSymbol w).val+(lastSymbol w).val,by omega⟩

set_option maxRecDepth 20000 in
private theorem word_spec : ∀ w : Word, makeWord (slot w) (middleIndex w) = w := by decide
theorem restore (w : Word) : makeWord (slot w) (middleIndex w) = w := word_spec w

def signature {α : Type} (pred : α → Bool) (xs : List α) : Nat :=
  xs.foldr (fun x n => (n <<< 1) ||| (pred x).toNat) 0

theorem signature_at {α : Type} (pred : α → Bool) (xs : List α) (i : Nat) (hi : i < xs.length) :
    (signature pred xs).testBit i = pred xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => cases h : pred x <;> simp [signature,h]
    | succ i =>
      have lt : i < xs.length := by simpa using hi
      have rest := ih i lt
      change (((signature pred xs <<< 1) ||| (pred x).toNat).testBit (i+1)) = pred xs[i]
      have one : (1 : Nat).testBit (i+1) = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
        omega
      cases h : pred x <;> simp [Nat.testBit_shiftLeft,h,rest,one]

structure Catalog where
  entries : Array (List Mid)
  marks : Vector Nat 81
  marks_spec : ∀ v : Mid, ∀ i, (h : i < entries.size) →
    marks[v.val].testBit i = (entries[i]).contains v

def buildCatalog (entries : Array (List Mid)) : Catalog where
  entries := entries
  marks := Vector.ofFn fun v => signature (fun xs : List Mid => xs.contains v) entries.toList
  marks_spec := by
    intro v i hi
    simp only [Vector.getElem_ofFn]
    simpa using signature_at (fun xs : List Mid => xs.contains v) entries.toList i (by simpa using hi)

abbrev Bank := Vector Catalog 8
abbrev Quota := Slot → Fin 8

def forbidden (cat : Catalog) (w : Word) (s : Slot) : List Mid → Nat
  | [] => 0
  | v::vs =>
    if (PackedAdj.adj w).testBit (makeWord s v).val then forbidden cat w s vs
    else cat.marks[v.val] ||| forbidden cat w s vs

def allowed (cat : Catalog) (w : Word) (s : Slot) : Nat :=
  let full := 2^cat.entries.size - 1
  let bad := forbidden cat w s (List.finRange 81)
  full ^^^ (full &&& bad)

theorem allowed_bit (cat : Catalog) (w : Word) (s : Slot) (i : Nat) (hi : i < cat.entries.size)
    (h : ∀ v ∈ cat.entries[i], Compatible w (makeWord s v)) : (allowed cat w s).testBit i = true := by
  have no (vs : List Mid) : (forbidden cat w s vs).testBit i = false := by
    induction vs with
    | nil => simp [forbidden]
    | cons v vs ih =>
      by_cases feasible : (PackedAdj.adj w).testBit (makeWord s v).val = true
      · simp [forbidden,feasible,ih]
      · have noMem : v ∉ cat.entries[i] := fun hv => feasible (PackedAdj.Native.sound (h v hv))
        simp [forbidden,feasible,ih,cat.marks_spec v i hi,noMem]
  simp [allowed,no,Nat.testBit_two_pow_sub_one,hi]

def tables (bank : Bank) (q : Quota) : Vector (Vector Nat 9) 729 :=
  Vector.ofFn fun w => Vector.ofFn fun s => allowed bank[(q s).val] w s

def problem (bank : Bank) (q : Quota) : CatalogueSearch.Problem :=
  let tbl := tables bank q
  { words := fun s i => ((bank[(q s).val].entries[i]?).getD []).map (makeWord s)
    accepted := fun w s => tbl[w.val][s.val] }

def initial (bank : Bank) (q : Quota) : Domains :=
  Vector.ofFn fun s => 2^(bank[(q s).val].entries.size)-1

theorem selected {bank : Bank} {q : Quota} {s : Slot} {i : Nat}
    (hi : i < bank[(q s).val].entries.size) :
    (problem bank q).words s i = bank[(q s).val].entries[i].map (makeWord s) := by
  simp [problem,hi]

theorem accepted {bank : Bank} {q : Quota} {w : Word} {s : Slot} {i : Nat}
    (hi : i < bank[(q s).val].entries.size)
    (h : ∀ v ∈ bank[(q s).val].entries[i], Compatible w (makeWord s v)) :
    ((problem bank q).accepted w s).testBit i = true := by
  simpa only [problem,tables,Vector.getElem_ofFn] using allowed_bit _ _ _ _ hi h

theorem live {bank : Bank} {q : Quota} {s : Slot} {i : Nat}
    (hi : i < bank[(q s).val].entries.size) : ((initial bank q)[s.val]).testBit i = true := by
  simp [initial,Nat.testBit_two_pow_sub_one,hi]

end EditCode.CatalogueData
