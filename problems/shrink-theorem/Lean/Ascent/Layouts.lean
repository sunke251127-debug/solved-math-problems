import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace Ascent.Layout

abbrev Mark := Bool ⊕ ((Bool × Bool) × Bool)

def runEnds : Nat → List Bool
  | 0 => []
  | 1 => [true]
  | k+2 => false :: runEnds (k+1)

def readRuns : List Bool → List Nat
  | [] => []
  | true::s => 1 :: readRuns s
  | false::s => match readRuns s with
    | [] => []
    | k::ks => (k+1)::ks

theorem runEnds_length (k : Nat) : (runEnds k).length = k := by
  induction k using runEnds.induct <;> simp_all [runEnds]

theorem read_run (k : Nat) (s : List Bool) :
    readRuns (runEnds (k+1) ++ s) = (k+1)::readRuns s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runEnds,readRuns,ih]

theorem read_all (rs : List Nat) (hr : ∀ k ∈ rs, 0 < k) :
    readRuns (rs.flatMap runEnds) = rs := by
  induction rs with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | zero => simpa using hr 0 (by simp)
    | succ k =>
      simp only [List.flatMap_cons, read_run, List.cons.injEq, true_and]
      exact ih (by aesop)

theorem ends_length (rs : List Nat) : (rs.flatMap runEnds).length = rs.sum := by
  induction rs <;> simp_all [runEnds_length]

def encode (p : List Nat) (bits : List (Bool × Bool)) (rs : List Nat) : List Mark :=
  p.map (fun x => Sum.inl (decide (x = 1))) ++ (bits.zip (rs.flatMap runEnds)).map Sum.inr

def head (ms : List Mark) : List Nat :=
  ms.filterMap (fun m => match m with | .inl b => some b.toNat | .inr _ => none)

def tailMarks (ms : List Mark) := ms.filterMap Sum.getRight?

theorem head_encode (p : List Nat) (bits : List (Bool × Bool)) (rs : List Nat)
    (hp : ∀ x ∈ p, x ≤ 1) : head (encode p bits rs) = p := by
  induction p with
  | nil => simp [head,encode,List.filterMap_map,Function.comp_def]
  | cons x p ih =>
    have hx := hp x (by simp)
    have h := ih (by aesop)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
    · simpa [head,encode] using congrArg (List.cons 0) h
    · simpa [head,encode] using congrArg (List.cons 1) h

theorem tailMarks_encode (p : List Nat) (bits : List (Bool × Bool)) (rs : List Nat) :
    tailMarks (encode p bits rs) = bits.zip (rs.flatMap runEnds) := by
  simp [tailMarks,encode,List.filterMap_map,Function.comp_def]

theorem encode_length (p : List Nat) (bits : List (Bool × Bool)) (rs : List Nat)
    (h : bits.length = rs.sum) : (encode p bits rs).length = p.length + bits.length := by
  simp only [encode,List.length_append,List.length_map,List.length_zip,ends_length,h,min_self]

theorem encode_inj {p p' rs rs' : List Nat} {b b' : List (Bool × Bool)}
    (hp : ∀ x ∈ p, x ≤ 1) (hp' : ∀ x ∈ p', x ≤ 1)
    (hr : ∀ L ∈ rs, 0 < L) (hr' : ∀ L ∈ rs', 0 < L)
    (hl : b.length = rs.sum) (hl' : b'.length = rs'.sum)
    (h : encode p b rs = encode p' b' rs') : p = p' ∧ b = b' ∧ rs = rs' := by
  have hh := congrArg head h
  rw [head_encode _ _ _ hp,head_encode _ _ _ hp'] at hh
  have ht := congrArg tailMarks h
  rw [tailMarks_encode,tailMarks_encode] at ht
  have eql : b.length = (rs.flatMap runEnds).length := hl.trans (ends_length _).symm
  have eqr : b'.length = (rs'.flatMap runEnds).length := hl'.trans (ends_length _).symm
  have hz := congrArg List.unzip ht
  rw [List.unzip_zip eql, List.unzip_zip eqr] at hz
  refine ⟨hh, congrArg Prod.fst hz, ?_⟩
  simpa only [read_all rs hr,read_all rs' hr'] using congrArg readRuns (congrArg Prod.snd hz)

/-- The finite universe of layouts encodes all binary prefix positions, first
    and last visits to later symbols, and increasing-run boundaries. -/
def layouts (n : Nat) : Finset (List Mark) :=
  Finset.univ.image (fun f : Fin n → Mark => List.ofFn f)

theorem universe_card (n : Nat) : (layouts n).card ≤ 2^(4*n) := by
  calc
    _ ≤ Fintype.card (Fin n → Mark) := (Finset.card_image_le.trans_eq Finset.card_univ)
    _ = (10:Nat)^n := by simp [Mark]
    _ ≤ (2^4)^n := Nat.pow_le_pow_left (by decide) n
    _ = _ := (Nat.pow_mul _ _ _).symm

theorem mem_universe (ms : List Mark) (n : Nat) (h : ms.length = n) : ms ∈ layouts n := by
  subst n
  exact Finset.mem_image.mpr ⟨ms.get, Finset.mem_univ _, List.ofFn_get ms⟩

end Ascent.Layout
