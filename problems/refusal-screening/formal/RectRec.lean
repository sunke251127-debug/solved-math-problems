import Mathlib.Data.Nat.Find

namespace Screening.Rect
open scoped Classical
abbrev Zone := ℕ → ℕ → Prop

def size : ℕ → ℕ → ℕ
  | 0,_ => 0
  | _+1,0 => 0
  | k+1,h+1 => 1 + size k (h+1) + size (k+1) h

noncomputable def heavy (P : Zone) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | _+1,0 => 0
  | k+1,h+1 => (if P (k+1) (h+1) then 0 else 1) +
    heavy P k (h+1) + heavy P (k+1) h

def Rec : ℕ → ℕ → Zone
  | 0,_ => fun i h => i=0 ∨ h=0
  | p+1,b => fun i h => ∃ q, heavy (Rec p q) i h + q ≤ b

structure Lower (P : Zone) : Prop where
  empty : ∀ i, P i 0
  base : ∀ h, P 0 h
  down : ∀ i h, P i (h+1) → P i h
  prev : ∀ i h, P (i+1) h → P i h

variable {P : Zone} {i j h t : ℕ}

theorem regular (p b : ℕ) : Lower (Rec p b) := by
  cases p with
  | zero =>
    constructor <;> simp [Rec]
    exact fun _ _ h => Or.inl h
  | succ p =>
    constructor
    · intro i
      exact ⟨0,by cases i <;> simp [heavy]⟩
    · intro h
      exact ⟨0,by simp [heavy]⟩
    · rintro i h ⟨q,u⟩
      refine ⟨q,?_⟩
      cases i with
      | zero => simp [heavy] at u ⊢; omega
      | succ i => rw [heavy] at u; omega
    · rintro i h ⟨q,u⟩
      refine ⟨q,?_⟩
      cases h with
      | zero => rw [heavy] at u; cases i <;> simp [heavy] <;> omega
      | succ h => rw [heavy] at u; omega

noncomputable def cap (P : Zone) (i h : ℕ) := Nat.findGreatest (P i) h
noncomputable def width (P : Zone) (i t : ℕ) := Nat.findGreatest (fun j => P j t) i

theorem cap_mono (l : Lower P) (i h : ℕ) : cap P (i+1) h ≤ cap P i h :=
  Nat.findGreatest_mono_left (l.prev i) h

theorem cap_le (P : Zone) (i h : ℕ) : cap P i h ≤ h := Nat.findGreatest_le _

theorem at_cap (l : Lower P) (i h : ℕ) : P i (cap P i h) :=
  Nat.findGreatest_spec (Nat.zero_le _) (l.empty i)

theorem cap_iff (l : Lower P) (u : t ≤ h) : t ≤ cap P i h ↔ P i t := by
  constructor
  · intro v
    have a : ∀ z, t ≤ z → P i z → P i t := by
      intro z b
      induction z, b using Nat.le_induction with
      | base => exact id
      | succ n hn ih => exact fun g => ih (l.down i n g)
    exact a _ v (at_cap l i h)
  · exact fun a => Nat.le_findGreatest u a

theorem cap_step (P : Zone) (i h : ℕ) :
    cap P i (h+1) = if P i (h+1) then h+1 else cap P i h := by
  split
  · exact Nat.findGreatest_eq ‹_›
  · exact Nat.findGreatest_of_not ‹_›

theorem width_step (P : Zone) (i t : ℕ) :
    width P (i+1) t = if P (i+1) t then i+1 else width P i t := by
  simp only [width]
  split
  · exact Nat.findGreatest_eq ‹_›
  · exact Nat.findGreatest_of_not ‹_›

theorem width_le (P : Zone) (i t : ℕ) : width P i t ≤ i := Nat.findGreatest_le _

theorem count_le (P : Zone) (i h : ℕ) : heavy P i h ≤ size i h := by
  induction i generalizing h with
  | zero => simp [heavy,size]
  | succ i di =>
    induction h with
    | zero => simp [heavy,size]
    | succ h dh => have := di (h+1); rw [heavy,size]; split <;> omega

theorem light (l : Lower P) (u : t ≤ h) (v : 0 < t) :
    heavy P i h + width P i t ≤ size i h := by
  induction i generalizing h with
  | zero => simp [heavy,width,size]
  | succ i ih =>
    induction h with
    | zero => omega
    | succ h dy =>
      have a := ih u
      have w := count_le P (i+1) h
      rw [heavy,size]
      by_cases z : P (i+1) t
      · have e : width P i t = i := Nat.findGreatest_eq (l.prev i t z)
        have m := width_le P (i+1) t
        by_cases eq : t=h+1
        · subst t; rw [if_pos z]; omega
        · have b := dy (by omega)
          split <;> omega
      · rw [width_step,if_neg z]; split <;> omega

theorem one_heavy (l : Lower P) (h : ℕ) :
    heavy P 1 h + cap P 1 h = h := by
  induction h with
  | zero => simp [heavy,cap]
  | succ h ih =>
    rw [heavy,heavy,cap_step]
    simp only [Nat.zero_add]
    split
    · rename_i u
      have e : cap P 1 h = h := Nat.findGreatest_eq (l.down 1 h u)
      omega
    · omega

end Screening.Rect
