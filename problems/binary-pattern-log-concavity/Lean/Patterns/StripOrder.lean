import Patterns.DimerRegular

/-! At fixed vertical index, every delayed monomer lies between
the two extreme translations. Carry both comparisons through the recurrence. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {X Y : Coeffs} {p : ℕ}

def Bracket (p : ℕ) (X Y : Coeffs) :=
  Precedes X Y ∧ Precedes Y (delay X p)

theorem bounded (h : Kernel X) : Bracket p X (capped p ⊛ X) := by
  constructor
  · intro i j hij
    rw [bounded_sum _ _ h.zero,bounded_sum _ _ h.zero,mul_sum,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [show i-1-a=i-(a+1) by omega,show j-1-a=j-(a+1) by omega]
    exact h.to_delay (a+1) i j hij
  intro i j hij
  rw [bounded_sum _ _ h.zero,bounded_sum _ _ h.zero,sum_mul,sum_mul]
  refine sum_le_sum fun a ha => ?_
  have := mem_range.mp ha
  rw [show i-1-a=i-(a+1) by omega,show j-1-a=j-(a+1) by omega,mul_comm]
  exact h.translate (by omega) hij

theorem begin_order (h : Kernel X) {e : ℝ} (he : 0 ≤ e) :
    Bracket p X (capped p ⊛ X + e • X) :=
  ⟨mix_right (bounded h).1 (fun _ _ _ => le_of_eq (mul_comm _ _)) he,
    mix_left (bounded h).2 (h.to_delay _) he⟩

theorem Bracket.next (h : Bracket p X Y) (hy : Kernel Y) {z : ℝ} (hz : 0 ≤ z) :
    Bracket p Y (capped p ⊛ Y + z • delay X p) :=
  ⟨mix_right (bounded hy).1 h.2 hz,
    mix_left (bounded hy).2 (fun _ _ hij => h.1 _ _ (Nat.sub_le_sub_right hij p)) hz⟩

variable (m : Model) (p s : ℕ)

theorem track_top (i : ℕ) :
    track m p (i+2) s=capped p ⊛ track m p (i+1) s + m.z • delay (track m p i s) p := by
  rw [← tiled_track,polynomial,Length.add_left,scale_product,Length.assoc,Length.assoc,
    tiled_track,tiled_track,point_shift _ (by rfl)]

theorem track_first :
    track m p 1 s=capped p ⊛ track m p 0 s + m.boundary • track m p 0 s := by
  rw [← tiled_track,polynomial,Length.add_left,scale_product,← tiled_track _ _ _ 0,
    polynomial,Length.comm (parts unitPart 0),identity_right]

theorem track_kernel (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (i : ℕ) (hi : i ≤ s+1) : Kernel (track m p i s) := by
  have ht := (regular m p hp hb (s+1-i) i (by omega)).1
  rwa [expansion,Nat.sub_add_cancel hi,tiled_track] at ht

theorem bracket (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (i : ℕ) (hi : i ≤ s+1) :
    Bracket p (track m p i s) (track m p (i+1) s) := by
  induction i with
  | zero =>
    rw [track_first]
    exact begin_order (track_kernel m p s hp hb 0 (by omega)) m.hb
  | succ i ih =>
    rw [track_top]
    exact (ih (by omega)).next (track_kernel m p s hp hb _ hi) m.hz

end Patterns.Weighted.Strip
