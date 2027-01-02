import Patterns.RecoveryZero

/-!
# The degree-zero remainder with its score factor

Keep k+2 instead of the odd threshold plus two. The
first remainder still has room in every width. At the
second remainder only width six and score at least four
need a separate calculation.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint Recovery

variable {k b v : ℕ} {c : Center}

theorem first_factor (hk : 3 ≤ k) (hb : 2 ≤ b) :
    (k+2)*(b+4)^2 ≤ (2*k-3)*Recovery.ceiling k b := by
  have h : 3 ≤ 2*k-3 := by omega
  rcases (by omega : b=2 ∨ b=3 ∨ b=4 ∨ 5 ≤ b) with rfl|rfl|rfl|h'
  · change (k+2)*36 ≤ (2*k-3)*125
    omega
  · change (k+2)*49 ≤ (2*k-3)*180
    omega
  · change (k+2)*64 ≤ (2*k-3)*(49*(k+2))
    rw [← Nat.mul_assoc,Nat.mul_comm (k+2)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hw : (b+4)^2 ≤ 3*(b+3)^2 := by
    apply le_of_lt
    apply Recovery.gap (2*b^2+10*b+11) (by positivity)
    ring
  rw [Recovery.ceiling,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  calc
    _ ≤ (k+3)*((2*k-3)*(b+3)^2) :=
      Nat.mul_le_mul (by omega) (hw.trans (Nat.mul_le_mul_right _ h))
    _ = _ := by ring

theorem flat_factor (h : Space.Strip c 0 v) (hp : 6 ≤ c.p) (hk : 3 ≤ c.k)
    (he : c.p=6 → v=1 → c.k ≤ 3) :
    Space.left c 0 v*((c.k+2)*c.p^2) ≤
      allowance c.k (total c)*Recovery.ceiling c.k (c.p-4+v) := by
  have hv := h.side
  have hb := h.room
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · have hd := first_factor hk hb
    rw [show c.p-4+0+4=c.p by omega] at hd
    calc
      _ ≤ (c.k-2)*((2*c.k-3)*Recovery.ceiling c.k (c.p-4+0)) :=
        Nat.mul_le_mul (left_first hk) hd
      _ = line c.k*Recovery.ceiling c.k (c.p-4+0) := by rw [line,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance; split <;> omega)
  apply Nat.mul_le_mul (left_second hk)
  exact second hk le_rfl (by omega) (by intro hl; exact he (by omega) rfl)
    (by intro; exact le_rfl) hb (by omega)

theorem flat_integer (h : Space.Strip c 0 v) (hp : 6 ≤ c.p)
    (he : c.p=6 → v=1 → c.k ≤ 3) :
    (c.k+1)*Space.left c 0 v*Space.right c 0 v*((c.k+2)*c.p^2) <
      4*(Space.center c 0 v)^2 := by
  let b := c.p-4+v
  have hb : 2 ≤ b := h.room
  have ht := total_cases c
  have hk := c.hk
  have hw := Space.boundary_le c
  have hh : Space.center c 0 v = ways (total c) b :=
    bracket_zero hw (by omega : 1 ≤ c.k+degreeShift c+(c.k+rowShift c)) b
  have hu : Space.right c 0 v = ways (total c+2) (b-2) := by
    rw [Space.right,Space.countAt,bracket_zero hw (by omega),
      show c.k+1+degreeShift c+(c.k+1+rowShift c)=total c+2 by unfold total; omega]
  apply compare_flat hb hh.ge hu.le
  have hr := h.slots
  have hs := (shifts c).1
  rcases (by omega : c.k=2 ∨ 3 ≤ c.k) with hu'|hu'
  · have hf : c.fits c.p 2 := ⟨le_rfl,hu'.ge⟩
    apply lt_of_le_of_lt _ (tiny h hf hu')
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (bound_of (by rw [hu']; decide) le_rfl)))
  exact combined hu' hb ht (flat_factor h hp hu' he)

end Patterns.Weighted.FixedRate
