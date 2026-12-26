import Direct
namespace Hex.Honey
open Finset
open scoped Classical

/-- Largest possible forcing number at a fixed size. -/
def maximumAt (h : ℕ) : ℕ :=
  if h=0 then 0 else if h<13 then 1 else if h<22 then 2 else (4*h+17)/35

theorem spectrum (k h : ℕ) :
    Realizes k h ↔ 1 ≤ k ∧ k ≤ maximumAt h := by
  rw [realizes_iff,answer]
  unfold maximumAt
  split_ifs <;> omega

theorem maximum_at (h : ℕ) (p : 1 ≤ h) :
    (∃ A : Finset Pt, A.card=h ∧ SimpleBoundary A ∧ HasPerfect A ∧ forcing A=maximumAt h) ∧
    ∀ A : Finset Pt, A.card=h → SimpleBoundary A → HasPerfect A → forcing A ≤ maximumAt h := by
  constructor
  · rw [boundary_answer,← answer,← realizes_iff,spectrum]
    exact ⟨by unfold maximumAt; split_ifs <;> omega,le_rfl⟩
  · intro A m f g
    exact ((spectrum _ _).mp ((realizes_iff ..).mpr
      ⟨A,m,flat_iff_holeFree.mp (flat_iff_simple.mpr f),g,rfl⟩)).2

theorem increments (k : ℕ) (h : 3 ≤ k) :
    H (k+1)=H k+if k%4=2 then 8 else 9 := by
  have step (i j : ℕ) (a : 35*k ≤ 4*i+17) (b : 4*i+17 < 35*k+4)
      (c : 35*(k+1) ≤ 4*j+17) (d : 4*j+17 < 35*(k+1)+4) :
      j=i+if k%4=2 then 8 else 9 := by
    have r := Nat.mod_add_div k 4
    have p : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    rcases p with p|p|p|p <;> simp [p] <;> omega
  obtain ⟨_,a,b,_⟩ := main_result.2.2 k h
  obtain ⟨_,c,d,_⟩ := main_result.2.2 (k+1) (by omega)
  exact step _ _ a b c d

theorem small_values :
    [H 1,H 2,H 3,H 4,H 5,H 6,H 7,H 8,H 9,H 10,H 11,H 12] =
    [1,13,22,31,40,49,57,66,75,84,92,101] := by
  simp only [formula]
  decide +kernel

end Hex.Honey
