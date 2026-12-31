import Mathlib.Data.Nat.Find
import Game
/-!
A mask is any choice of paid blocks in the first round.  A root need not
be paid before its children.  remH is the height surviving after positive
answers, allowing positive skips. Every restriction to a subtree must still
allow enough budget for its residual copy. This file proves that this relaxed necessary test
already forces the full cost of querying an initial tree of heavy vertices.
The interpretations of copies in the path game are proved in the paper.
-/
namespace Screening.Universal
open scoped Classical
abbrev Mask := List Bool → Bool
abbrev Region := ℕ → ℕ → Prop
def side (f : Mask) (b : Bool) : Mask := fun l => f (b :: l)

def paid : ℕ → ℕ → Mask → ℕ
  | _, 0, _ => 0
  | 0, _+1, _ => 0
  | k+1,n+1,f => (if f [] then 1 else 0) + paid (k+1) n (side f true) +
      paid k n (side f false)

def remH : ℕ → ℕ → Mask → ℕ
  | _, 0, _ => 0
  | 0, _+1, _ => 0
  | k+1,n+1,f =>
    let y := remH (k+1) n (side f true)
    let z := if k=0 then n else remH k n (side f false)
    if f [] then y else max y (min y z + 1)

noncomputable def heavy (P : Region) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _+1 => 0
  | k+1,n+1 => if P (k+1) (n+1) then 0 else
    1 + heavy P (k+1) n + heavy P k n

def Good (P : Region) : ℕ → ℕ → Mask → Prop
  | _, 0, _ => True
  | 0, _+1, _ => True
  | k+1,n+1,f => P (k+1) (remH (k+1) (n+1) f) ∧
      Good P (k+1) n (side f true) ∧ Good P k n (side f false)

def Nested (P : Region) := ∀ k h, P (k+1) h → P k h
variable {P : Region} {k n : ℕ} {f : Mask}

theorem rem_le (k n : ℕ) (f : Mask) : remH k n f ≤ n := by
  induction n generalizing k f with
  | zero => simp [remH]
  | succ n ih =>
    cases k with
    | zero => simp [remH]
    | succ k =>
      have := ih (k+1) (side f true)
      rw [remH]
      split <;> omega

theorem count_mono (a : Nested P) (k n : ℕ) :
    heavy P k n ≤ heavy P (k+1) n := by
  induction n generalizing k with
  | zero => simp [heavy]
  | succ n ih =>
    cases k with
    | zero => simp [heavy]
    | succ k =>
      have b := a (k+1) (n+1)
      have c := ih k
      have d := ih (k+1)
      rw [heavy]
      conv_rhs => rw [heavy]
      split_ifs <;> first | omega | solve_by_elim [False.elim]

noncomputable def cap (P : Region) (k n : ℕ) := Nat.findGreatest (P k) n

def Down (P : Region) := ∀ k h, P k (h+1) → P k h

theorem potential (a : Nested P) (d : Down P) (pos : 0<k) (ok : Good P k n f) :
    heavy P k n + cap P k n ≤ paid k n f + remH k n f := by
  induction n generalizing k f with
  | zero => simp [heavy,cap,paid,remH]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Good] at ok
      obtain ⟨_,Y,Z⟩ := ok
      have y := ih (k:=k+1) (by omega) Y
      have z : heavy P k n + cap P (k+1) n ≤
          paid k n (side f false) + (if k=0 then n else remH k n (side f false)) := by
        split
        · subst k
          have := Nat.findGreatest_le (P:=P (0+1)) n
          have e : heavy P 0 n = 0 := by cases n <;> simp [heavy]
          unfold cap
          omega
        · have hz := ih (k:=k) (by omega) Z
          have mono : cap P (k+1) n ≤ cap P k n :=
            Nat.findGreatest_mono_left (a k) n
          omega
      have lowY : heavy P (k+1) n ≤ paid (k+1) n (side f true) := by
        cases n with
        | zero => simp [heavy]
        | succ j =>
          rw [Good] at Y
          have t : remH (k+1) (j+1) (side f true) ≤ cap P (k+1) (j+1) :=
            Nat.le_findGreatest (rem_le ..) Y.1
          omega
      have lowZ : heavy P k n ≤ paid k n (side f false) := by
        cases k with
        | zero => cases n <;> simp [heavy]
        | succ j =>
          have h := ih (k:=j+1) (by omega) Z
          cases n with
          | zero => simp [heavy]
          | succ l =>
            rw [Good] at Z
            have t : remH (j+1) (l+1) (side f false) ≤ cap P (j+1) (l+1) :=
              Nat.le_findGreatest (rem_le ..) Z.1
            omega
      have goal : heavy P (k+1) (n+1) + cap P (k+1) (n+1) ≤
          1 + heavy P (k+1) n + heavy P k n + cap P (k+1) n := by
        rw [heavy]
        by_cases e : P (k+1) (n+1)
        · have he : cap P (k+1) (n+1) = n+1 := Nat.findGreatest_eq e
          have hn : cap P (k+1) n = n := Nat.findGreatest_eq (d _ _ e)
          rw [if_pos e,he]
          omega
        · have he : cap P (k+1) (n+1) = cap P (k+1) n :=
            Nat.findGreatest_of_not e
          rw [if_neg e,he]
      rw [paid,remH]
      split <;> omega

theorem forceHeavy (a : Nested P) (d : Down P) (ok : Good P k n f) :
    heavy P k n ≤ paid k n f := by
  cases n with
  | zero => simp [heavy]
  | succ n =>
    cases k with
    | zero => simp [heavy]
    | succ k =>
      have g := potential a d (by omega) ok
      rw [Good] at ok
      have t : remH (k+1) (n+1) f ≤ cap P (k+1) (n+1) :=
        Nat.le_findGreatest (rem_le ..) ok.1
      omega

theorem height_mono (d : Down P) (k n : ℕ) :
    heavy P k n ≤ heavy P k (n+1) := by
  cases k with
  | zero => cases n <;> simp [heavy]
  | succ k =>
    conv_rhs => rw [heavy]
    split
    · rename_i h
      have y := d _ _ h
      cases n <;> simp [heavy,y]
    · omega

/-- Budget-first form of the heavy-subtree recurrence. -/
def Canonical : ℕ → ℕ → Region
  | 0,_ => fun k n => k=0 ∨ n=0
  | p+1,b => fun k n => ∃ q, heavy (Canonical p q) k n + q ≤ b

theorem regular (p b : ℕ) : Nested (Canonical p b) ∧ Down (Canonical p b) := by
  induction p generalizing b with
  | zero => simp [Canonical,Nested,Down]; exact fun _ _ h => Or.inl h
  | succ p ih =>
    constructor
    · intro k h e
      rw [Canonical] at e ⊢
      obtain ⟨q,hq⟩ := e
      exact ⟨q,le_trans (Nat.add_le_add_right (count_mono (ih q).1 k h) _) hq⟩
    · intro k h e
      rw [Canonical] at e ⊢
      obtain ⟨q,hq⟩ := e
      exact ⟨q,le_trans (Nat.add_le_add_right (height_mono (ih q).2 k h) _) hq⟩

/-- Necessary relaxation: any set is allowed in batch one. In each restricted
subtree only the all-positive embedded copy is required to fit the next budget. -/
def Relaxed : ℕ → ℕ → Region
  | 0,_ => fun k n => k=0 ∨ n=0
  | p+1,b => fun k n => ∃ q f, paid k n f + q ≤ b ∧ Good (Relaxed p q) k n f

theorem liftGood {Q : Region} (h : ∀ j t, Q j t → P j t) (ok : Good Q k n f) :
    Good P k n f := by
  induction n generalizing k f with
  | zero => simp [Good]
  | succ n ih =>
    cases k with
    | zero => simp [Good]
    | succ k =>
      rw [Good] at ok ⊢
      exact ⟨h _ _ ok.1,ih ok.2.1,ih ok.2.2⟩

theorem noSpeculationGain (p b k n : ℕ) (h : Relaxed p b k n) :
    Canonical p b k n := by
  induction p generalizing b k n with
  | zero => exact h
  | succ p ih =>
    rw [Relaxed] at h
    obtain ⟨q,f,hq,ok⟩ := h
    have g := liftGood (P:=Canonical p q) (ih q) ok
    have hle := forceHeavy (regular p q).1 (regular p q).2 g
    rw [Canonical]
    exact ⟨q,le_trans (Nat.add_le_add_right hle _) hq⟩

end Screening.Universal
