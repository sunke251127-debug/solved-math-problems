import Patterns.StripMinor

/-! Delay is an integer variable. A first difference removes
one free factor, so the second difference is again nonnegative. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

variable (m : Model) (p s n : ℕ)

theorem track_free (i : ℕ) : Free (s+1) (track m p i s) :=
  ⟨_,polynomial_nn m p i,(tiled_track m p s i).symm⟩

theorem nn (i a : ℕ) : 0 ≤ row m p s n i a := by
  rw [← track_at]
  exact (track_free m p s i).nn _

theorem antitone (i : ℕ) : Antitone (row m p s n i) := by
  intro a b hab
  rw [← track_at,← track_at]
  exact (track_free m p s i).monotone (by omega) (by omega)

theorem first_difference (i a : ℕ) :
    row m p (s+1) n i a = row m p (s+1) n i (a+1)+row m p s n i (a+1) := by
  simp only [← track_at,← raise m p s]
  by_cases h : a ≤ n
  · rw [show n+1-a=n+1-(a+1)+1 by omega,unit_step]
  simp [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a),
    Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a+1),track]

theorem difference (hs : 1 ≤ s) (i a b d : ℕ) (hab : a ≤ b) :
    row m p s n i b-row m p s n i (b+d) ≤
    row m p s n i a-row m p s n i (a+d) := by
  obtain _|s := s
  · omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    linarith only [ih,first_difference m p s n i (a+d),first_difference m p s n i (b+d),
      antitone m p s n i (by omega : a+d+1 ≤ b+d+1)]

theorem reflect (hs : 1 ≤ s) (i a b t : ℕ) (hab : a+b=2*t) :
    2*row m p s n i t ≤ row m p s n i a+row m p s n i b := by
  rcases le_total a b with h|h
  · have ht := difference m p s n hs i a t (t-a) (by omega)
    rw [show t+(t-a)=b by omega,show a+(t-a)=t by omega] at ht
    linarith
  have ht := difference m p s n hs i b t (t-b) (by omega)
  rw [show t+(t-b)=a by omega,show b+(t-b)=t by omega] at ht
  linarith

end Patterns.Weighted.Strip
