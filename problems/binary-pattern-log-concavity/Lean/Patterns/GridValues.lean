import Patterns.GridDegree

/-! A local block is a linear combination of five monomials
in U and the delay x^p. Compute its coefficients by an integer recurrence. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

structure Corner where
  edge : ℤ
  single : ℤ
  mixed : ℤ
  double : ℤ

def falling (n : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun i acc => Nat.mul (Nat.sub n i) acc)

def fact : ℕ → ℕ := Nat.rec 1 (fun i acc => Nat.mul (i+1) acc)

theorem falling_eq (n k : ℕ) : falling n k=n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (n-k)*falling n k=_
    rw [ih,Nat.descFactorial_succ]

theorem fact_eq (k : ℕ) : fact k=k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((k+1)*·) ih

def bin (p t i k : ℕ) : ℤ :=
  if Nat.ble t (Nat.mul i p) then 0
  else Int.ofNat (Nat.div (falling (Nat.sub (Nat.sub t 1) (Nat.mul i p)) k) (fact k))

theorem bin_eq (p t i k : ℕ) : bin p t i k=chooseAt p t i k := by
  simp only [bin,chooseAt,Nat.ble_eq,falling_eq,fact_eq,Nat.choose_eq_descFactorial_div_factorial]
  change (if t ≤ i*p then (0:ℤ) else ((t-1-i*p).descFactorial k/k.factorial:ℕ))=_
  split_ifs <;> first | rfl | omega

def piece (p t k : ℕ) : ℕ → ℕ → ℤ :=
  Nat.rec (fun i => bin p t i k) (fun _ f i => f i-f (i+1))

theorem piece_zero (p t k i : ℕ) : piece p t k 0 i=chooseAt p t i k :=
  bin_eq p t i k

theorem piece_step (p t k m i : ℕ) :
    piece p t k (m+1) i=piece p t k m i-piece p t k m (i+1) := rfl

def atom (p t l m i : ℕ) := piece p t (l+m-1) m i

def value (h l : ℕ) (u : Corner) (p t : ℕ) : ℤ :=
  atom p t l h 0 + u.edge*atom p t l (h-1) 0 + u.single*atom p t l (h-2) 1 +
    u.mixed*atom p t l (h-3) 1 + u.double*atom p t l 0 2

theorem Line.piece_degree {h : ℕ} {p t : ℕ → ℕ} (hl : Line h p t) {m i δ : ℕ}
    (hi : i+m ≤ h) (hd : δ ≤ 2) (k : ℕ) :
    Degree k (fun n => piece (p n) (t n+δ) k m i) := by
  induction m generalizing i with
  | zero =>
    simp only [piece_zero]
    exact hl.choose hi hd _
  | succ m ih =>
    simp only [piece_step]
    exact subtract (ih (by omega)) (ih (by omega))

theorem Line.value_degree {h : ℕ} {p t : ℕ → ℕ} (hl : Line h p t) (hh : 2 ≤ h)
    {δ : ℕ} (hd : δ ≤ 2) (l : ℕ) (u : Corner) :
    Degree (l+h-1) (fun n => value h l u (p n) (t n+δ)) := by
  have ha (m i : ℕ) (hi : i+m ≤ h) :
      Degree (l+h-1) (fun n => atom (p n) (t n+δ) l m i) :=
    enlarge (hl.piece_degree hi hd (l+m-1)) (by omega)
  exact ((((ha h 0 (by omega)).add ((ha _ _ (by omega)).scale u.edge)).add
    ((ha _ _ (by omega)).scale u.single)).add
    ((ha _ _ (by omega)).scale u.mixed)).add ((ha _ _ (by omega)).scale u.double)

end Patterns.Grid
