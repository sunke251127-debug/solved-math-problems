import TrineRetract

/-! Bounded pieces of a row check. Each part sees the same full
suffix for its references. The final proof certifies that no row
was skipped. -/
namespace Hex.Frontier.Matrix
variable {m : ℕ} (R : Matrix m)

def portion : ℕ → List (Row m) → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,p::t => R.test p t && portion n t

theorem valid_of_portion {n : ℕ} {L : List (Row m)} (p : R.portion n L=true)
    (q : R.valid (L.drop n)=true) : R.valid L=true := by
  induction n generalizing L with
  | zero => simpa using q
  | succ i ih =>
    cases L with
    | nil => rfl
    | cons x t =>
      rw [portion,Bool.and_eq_true] at p
      rw [valid,Bool.and_eq_true]
      exact ⟨p.1,ih p.2 (by simpa using q)⟩

theorem gather {n j : ℕ} {L : List (Row m)} (p : R.portion n (L.drop j)=true)
    (q : R.valid (L.drop (j+n))=true) : R.valid (L.drop j)=true := by
  apply R.valid_of_portion p
  rwa [List.drop_drop]

def initial (L : List (Row m)) (p : Poly) :=
  match L with
  | [] => false
  | u::_ => decide (u.free=fullMask m ∧ u.pending=fullMask m ∧ u.answer=p)

def initialCut (L : List (Row m)) (a b k : ℕ) :=
  match L with
  | [] => false
  | u::_ => decide (u.free=a ∧ u.pending=b ∧ k ≤ Poly.first u.answer)

theorem certify_assembled {L : List (Row m)} {P : Poly}
    (p : initial L P=true) (q : R.valid L=true) : R.certify P L=true := by
  cases L with
  | nil => contradiction
  | cons _ _ => exact Bool.and_eq_true_iff.mpr ⟨p,q⟩

theorem floor_assembled {L : List (Row m)} {a b k : ℕ}
    (p : initialCut L a b k=true) (q : R.valid L=true) : Floor R a b k L=true := by
  cases L with
  | nil => contradiction
  | cons _ _ => exact Bool.and_eq_true_iff.mpr ⟨p,q⟩

end Hex.Frontier.Matrix
