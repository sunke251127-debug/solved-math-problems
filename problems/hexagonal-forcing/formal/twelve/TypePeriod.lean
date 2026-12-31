import TypeSpectrum

/-! The period of the entire set of symmetry types is exactly 48; the periodic range starts precisely at four. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

def Repeats (m p : ℕ) := ∀ k, m≤k → ∀ r b, Occurs (k+p) r b ↔ Occurs k r b

theorem period_of (m p : ℕ) (h : 4≤m) (d : 48 ∣ p) : Repeats m p := by
  intro j a r b
  rw [spectrum (by omega),spectrum (by omega)]
  have t₁ : (j+p)%16=j%16 := by omega
  have t₂ : (j+p)%12=j%12 := by omega
  have t₃ : (j+p)%24=j%24 := by omega
  have t₄ : (6≤j+p ∧ (j%12=3 ∨ j%12=6)) ↔
      (6≤j ∧ (j%12=3 ∨ j%12=6)) := by omega
  have t₅ : 4≤j := by omega
  have t₆ : 4≤j+p := by omega
  have t₇ : j≠3 ∧ j+p≠3 ∧ j≠1 ∧ j+p≠1 := by omega
  have t₈ : 3≤j ∧ 3≤j+p ∧ 2≤j ∧ 2≤j+p := by omega
  simp only [Allowed,PairOrder,t₁,t₂,t₃,t₅,t₆,t₇.1,t₇.2.1,t₇.2.2.1,t₇.2.2.2,
    t₈.1,t₈.2.1,t₈.2.2.1,t₈.2.2.2,t₄]

theorem period_required {m p : ℕ} (t : Repeats m p) (u : 0<p) :
    4≤m ∧ 48 ∣ p := by
  have q : 4≤m := by
    by_contra h
    have e := t 3 (by omega) 1 false
    rw [spectrum (by omega),spectrum (by decide)] at e
    simp [Allowed,show 4≤3+p by omega] at e
  have x : 24 ∣ p := by
    have e := t (24*m+6) (by omega) 3 true
    rw [spectrum (by omega),spectrum (by omega)] at e
    simp [Allowed] at e
    omega
  have e := t (16*m+2) (by omega) 2 true
  rw [spectrum (by omega),spectrum (by omega)] at e
  simp [Allowed,PairOrder] at e
  exact ⟨q,by omega⟩

theorem periods (m p : ℕ) (h : 0<p) : Repeats m p ↔ 4≤m ∧ 48 ∣ p :=
  ⟨fun t => period_required t h,fun e => period_of m p e.1 e.2⟩

theorem all_six (hk : 1≤k) :
    (∀ r, 1≤r → r≤3 → ∀ b, Occurs k r b) ↔ k%24=6 := by
  constructor
  · intro u
    have a := (spectrum hk).mp (u 1 (by decide) (by decide) false)
    have b := (spectrum hk).mp (u 3 (by decide) (by decide) true)
    simp [Allowed] at a b
    omega
  intro m r h t b
  rw [spectrum hk]
  have q : PairOrder k := by unfold PairOrder;omega
  rcases show r=1 ∨ r=2 ∨ r=3 by omega with rfl|rfl|rfl <;>
    cases b <;> simp [Allowed,q] <;> omega

end PointGroup

end Hex.Honey
