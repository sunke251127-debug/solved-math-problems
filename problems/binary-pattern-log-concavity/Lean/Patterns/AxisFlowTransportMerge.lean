import Patterns.AxisFlowTransportSlice

/-!
# Splitting a literal row into the two choices at the first boundary

Subtracting a marked site changes the number of slots in all three
scores but leaves the length offset untouched. The preceding central
count uses the same choice of boundary as the high-index column.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def rawSlice (p s n r i a : ℕ) : ScoreSlice :=
  ⟨Space.core p (s-1) n (r-1) i a,Space.core p s n r i a,
   Space.core p (s+1) n (r+1) i a,Space.core p s n r (i-1) a⟩

def centerSlice (c : Center) (i : ℕ) : ScoreSlice :=
  ⟨hitCoeff c (c.k-1) i,hitCoeff c c.k i,hitCoeff c (c.k+1) i,hitCoeff c c.k (i-1)⟩

def cutSlice (c : Center) (e i : ℕ) : ScoreSlice :=
  rawSlice c.p (orderAt c) c.n (slotsAt c-e) i (offset c)

theorem center_lo (c : Center) (i : ℕ) :
    hitCoeff c (c.k-1) i = Space.term c.p (boundary c) (orderAt c-1) c.n
      (slotsAt c-1) i (offset c) := by
  have hk := c.hk
  rw [hitCoeff,orderAt,slotsAt,show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega]

theorem center_hi (c : Center) (i : ℕ) :
    hitCoeff c (c.k+1) i = Space.term c.p (boundary c) (orderAt c+1) c.n
      (slotsAt c+1) i (offset c) := by
  rw [hitCoeff,orderAt,slotsAt,show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega]

theorem center_split (hk : 2 ≤ c.k) (i : ℕ) :
    centerSlice c i = ScoreSlice.merge (boundary c) (cutSlice c 0 i) (cutSlice c 1 i) := by
  have hr := hk.trans (slot_range c).1
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2] at ha
  rw [centerSlice,center_lo,center_hi]
  change (⟨_, Space.term c.p (boundary c) (orderAt c) c.n (slotsAt c) i (offset c),
    _, Space.term c.p (boundary c) (orderAt c) c.n (slotsAt c) (i-1) (offset c)⟩ : ScoreSlice) = _
  unfold cutSlice rawSlice ScoreSlice.merge
  rw [ha] <;> rfl

theorem off_of_center (hh : ∀ i j, j < i →
    ScoreSlice.Pays c.k i j A B (centerSlice c i) (centerSlice c j)) : OffHits c A B := by
  intro i j hij
  have he := (ScoreSlice.pays_iff (by omega : 1 ≤ i)).mp (hh i j hij)
  simp only [centerSlice,ScoreSlice.excess] at he
  rw [hitMinor,mul_comm (hitCoeff c (c.k-1) j)]
  exact he

end Patterns.Weighted.AxisFlow
