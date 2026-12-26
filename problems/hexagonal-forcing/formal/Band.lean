import Meaning
import Mathlib.Tactic.FinCases

namespace Hex.Honey
open Finset

def row (i : ℤ) : Pt := (i,0)
def upperPt (i : ℤ) : Pt := (i-1,1)
def lowerPt (i : ℤ) : Pt := (i,-1)
def line (n : ℕ) : Cells := fun p => ∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ p=row i

/-- A straight chain of n hexagons. Its left seam is matched. -/
def band (n : ℕ) : Patch := ⟨line n,fun p q =>
  (p=0 ∧ q=0) ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧
    ((p=row i ∧ q=upperPt i) ∨ (p=lowerPt i ∧ q=row i))⟩

theorem line_end (h : ℕ) (pos : 0<h) : lineEnd (line h) (row h) := by
  refine ⟨⟨h,by omega,le_rfl,rfl⟩,?_⟩
  rintro _ ⟨i,_,r,rfl⟩
  exact ⟨r,fun _ => le_rfl⟩

theorem line_start (h : ℕ) (pos : 0<h) : lineStart (line h) 0 := by
  refine ⟨⟨1,le_rfl,by omega,by simp [x,row]⟩,?_⟩
  rintro _ ⟨i,r,_,rfl⟩
  simpa [row] using r

theorem line_disk {n : ℕ} (pos : 0<n) : Disk (line n) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n=0
    · subst n
      have e : line 1 = (fun p => p=row 1) := by
        funext p
        apply propext
        constructor
        · rintro ⟨i,h1,h2,rfl⟩
          rw [show i=1 by omega]
        · exact fun h => ⟨1,le_rfl,by simp,h⟩
      rw [e]
      exact Disk.one _
    · let t := row (↑n+1)
      have e : line (n+1) = union (line n) (fun p => p=t) := by
        funext p
        apply propext
        constructor
        · rintro ⟨i,h1,h2,rfl⟩
          by_cases r : i ≤ n
          · exact Or.inl ⟨i,h1,r,rfl⟩
          · exact Or.inr (congrArg row (show i=↑n+1 by omega))
        · rintro (⟨i,h,g,rfl⟩|rfl)
          · exact ⟨i,h,by omega,rfl⟩
          · exact ⟨↑n+1,by omega,by omega,rfl⟩
      rw [e]
      have a := Nat.pos_of_ne_zero eq
      refine Disk.join (ih a) (Disk.one t) (row n) (line_end _ a) ⟨?_,?_⟩
      · simp [t,row,x]
      · rintro p hp
        change p=t at hp
        subst p
        exact ⟨le_rfl,fun _ => le_rfl⟩

variable {n : ℕ}
def bandBlack (i : ℤ) (d : Fin 6) := row i + (offsets d).1
def sideW (i : ℤ) (d : Fin 6) := row i + (offsets d).2

theorem on_line {i : ℤ} (a : 1≤i) (b : i≤n) (d : Fin 6) :
    Edge (line n) (bandBlack i d) (sideW i d) := ⟨row i,⟨i,a,b,rfl⟩,d,rfl,rfl⟩

theorem bh (i : ℤ) : bandBlack i 0 = row i ∧ bandBlack i 1 = row i ∧
    bandBlack i 2 = lowerPt i ∧ bandBlack i 3 = lowerPt i ∧
    bandBlack i 4 = row (i-1) ∧ bandBlack i 5 = row (i-1) := by
  simp [bandBlack,row,offsets,lowerPt,sub_eq_add_neg]

theorem wh (i : ℤ) : sideW i 0 = upperPt i ∧ sideW i 1 = row i ∧
    sideW i 2 = row i ∧ sideW i 3 = row (i-1) ∧
    sideW i 4 = row (i-1) ∧ sideW i 5 = upperPt i := by
  simp [sideW,row,offsets,upperPt,sub_eq_add_neg]

theorem band_zero : (band n).M 0 0 := Or.inl ⟨rfl,rfl⟩

theorem band_top {i : ℤ} (a : 1≤i) (b : i≤n) : (band n).M (row i) (upperPt i) :=
  Or.inr ⟨i,a,b,Or.inl ⟨rfl,rfl⟩⟩

theorem band_bottom {i : ℤ} (a : 1≤i) (b : i≤n) : (band n).M (lowerPt i) (row i) :=
  Or.inr ⟨i,a,b,Or.inr ⟨rfl,rfl⟩⟩

theorem band_pm (pos : 0<n) : Perfect (band n) := by
  constructor
  · rintro p q (⟨rfl,rfl⟩|⟨i,a,b,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩)
    · have u := on_line (n:=n) (i:=1) le_rfl (by omega) 4
      rw [(bh _).2.2.2.2.1,(wh _).2.2.2.2.1] at u
      exact u
    · rw [← (bh i).1,← (wh i).1]
      exact on_line a b 0
    · rw [← (bh i).2.2.1,← (wh i).2.2.1]
      exact on_line a b 2
  · rintro p q ⟨_,⟨i,a,b,rfl⟩,d,rfl,rfl⟩
    have l : ∃ v, (band n).M (row (i-1)) v := by
      by_cases u : i=1
      · subst i;exact ⟨0,band_zero⟩
      exact ⟨_,band_top (by omega) (by omega)⟩
    have r : ∃ v, (band n).M v (row (i-1)) := by
      by_cases u : i=1
      · subst i;exact ⟨0,band_zero⟩
      exact ⟨_,band_bottom (by omega) (by omega)⟩
    have v := band_top a b
    have w := band_bottom a b
    have B1 : ∃ u, (band n).M (row i) u := ⟨_,v⟩
    have B2 : ∃ u, (band n).M (lowerPt i) u := ⟨_,w⟩
    have W1 : ∃ u, (band n).M u (upperPt i) := ⟨_,v⟩
    have W2 : ∃ u, (band n).M u (row i) := ⟨_,w⟩
    change (∃ u, (band n).M (bandBlack i d) u) ∧ (∃ u, (band n).M u (sideW i d))
    obtain ⟨a0,a1,a2,a3,a4,a5⟩ := bh i
    obtain ⟨b0,b1,b2,b3,b4,b5⟩ := wh i
    fin_cases d
    · exact ⟨a0.symm ▸ B1,b0.symm ▸ W1⟩
    · exact ⟨a1.symm ▸ B1,b1.symm ▸ W2⟩
    · exact ⟨a2.symm ▸ B2,b2.symm ▸ W2⟩
    · exact ⟨a3.symm ▸ B2,b3.symm ▸ r⟩
    · exact ⟨a4.symm ▸ l,b4.symm ▸ r⟩
    · exact ⟨a5.symm ▸ l,b5.symm ▸ W1⟩
  · rintro p q r a b
    unfold band at a b
    rcases a with ⟨rfl,rfl⟩|⟨i,f,g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      rcases b with ⟨u,rfl⟩|⟨j,c,d,⟨u,rfl⟩|⟨u,rfl⟩⟩ <;>
      simp [row,upperPt,lowerPt,Prod.ext_iff] at u ⊢ <;> omega
  · rintro p q r a b
    unfold band at a b
    rcases a with ⟨rfl,rfl⟩|⟨i,f,g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      rcases b with ⟨rfl,u⟩|⟨j,c,d,⟨rfl,u⟩|⟨rfl,u⟩⟩ <;>
      simp [row,upperPt,lowerPt,Prod.ext_iff] at u ⊢ <;> omega

end Hex.Honey
