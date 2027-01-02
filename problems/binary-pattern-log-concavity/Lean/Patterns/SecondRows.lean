import Patterns.SecondMoments

/-!
# Second-order expansion of every entry of the shifted recursion

All shifts and the score are fixed. The estimates hold as the word
length tends to infinity. The monomer and dimer recurrences preserve
the existence of a limit after multiplication of the error by n³.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Eventual Finset Filter

theorem shift (s a : ℕ) :
    CountExpansion (fun n => unitScale s n * shifted n s a) s a 1 0 0 := by
  simp only [CountExpansion,first,second,mul_one,mul_zero,zero_div,add_zero]
  induction s with
  | zero =>
    rw [show offsetSum 0 a = 0 by simp [offsetSum],show pairs 0 a = 0 by simp [pairs]]
    apply (Expands.const 1).congr
    filter_upwards [eventually_ge_atTop a] with n hn
    simp [unitScale,shifted,hn]
  | succ s ih =>
    have h := ih.mul (Expands.linear (a+s))
    have e : offsetSum s a + ((a:ℝ)+s) = offsetSum (s+1) a := by
      unfold offsetSum
      push_cast
      ring
    rw [one_mul,mul_one,one_mul,mul_one,mul_zero,add_zero,e,← pairs_step] at h
    apply h.congr
    filter_upwards [eventually_ge_atTop a,eventually_gt_atTop 0] with n hn hp
    exact (shift_step s n a hn (by positivity)).symm

private theorem join (p s a : ℕ) (z h m c e u v w : ℝ)
    (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ)
    (hf : ∀ b : ℕ, CountExpansion (fun n => unitScale s n * F n b) s b m c e)
    (hg : CountExpansion (fun n => unitScale s n * G n) s (a+h) u v w) :
    CountExpansion (fun n => unitScale s n *
        ((∑ i ∈ range p, F n (a+i+1))+z*G n)) s a
      (p*m+z*u) (p*c+singles p*m+z*(v+h*u))
      (p*e+2*singles p*c+squares p*m+z*(w+2*h*v+h^2*u)) := by
  have hs := CountExpansion.monomers (s:=s) (a:=a) (m:=m) (c:=c) (e:=e) p
    (fun i n => unitScale s n * F n (a+i+1)) (fun i => by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hf (a+i+1))
  have h' := hs.add (hg.translate.smul z)
  apply Expands.congr h'
  filter_upwards with n
  rw [← mul_sum]
  ring

variable {Z : ℝ} (m : Model Z)

/-- The mass, total cost and total squared cost suffice for the
constant, linear and quadratic terms for all shifts and all degrees. -/
theorem row_expansion (p : ℕ) (hp : m.p = p) (s j a : ℕ) :
    CountExpansion (fun n => unitScale s n * row m p s n j a) s a
      (mass m j) (cost m j) (costSq m j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
    match j with
    | 0 => simpa only [mass,row,cost,costSq] using shift s a
    | 1 =>
      have h := join p s a m.boundary 0 1 0 0 1 0 0
        (fun n => shifted n s) (fun n => shifted n s a) (shift s)
        (by simpa only [add_zero] using shift s a)
      simpa [row,mass,cost,costSq,hp,singles] using h
    | i+2 =>
      have h := join p s a m.z p (mass m (i+1)) (cost m (i+1)) (costSq m (i+1))
        (mass m i) (cost m i) (costSq m i) (fun n => row m p s n (i+1))
        (fun n => row m p s n i (a+p)) (ih (i+1) (by omega))
        (by simpa only [Nat.cast_add] using ih i (by omega) (a+p))
      simpa only [mass,row,cost,costSq,singles,hp] using h

end Patterns.Weighted.Second
