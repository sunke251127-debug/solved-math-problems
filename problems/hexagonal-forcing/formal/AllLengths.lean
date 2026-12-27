import StripOutput
import SumSlice2
import ChainSpan
import LawCounts

/-! One spectrum realized at every admissible size, including
the two boundary cases outside the recurrent family. -/
namespace Hex.Honey.Charge
open Polynomial

def model (k : ℕ) {R : Type} [CommSemiring R] (z : R) : R :=
  if k=1 then 2*z else if k=2 then 4*z^2*(z+2)
  else z^k*Q ((k-3)%4) ((k-3)/4) z

theorem straight_output {r : ℕ} (a : r<4) (n t : ℕ) :
    ∃ A, Output A (22+9*r+35*n+t) (3+r+4*n) (Q r n (1:ℕ)) (full r n X) := by
  obtain ⟨s,α,S,f,v,c,b⟩ := straight_law a n
  have e {R : Type} [CommSemiring R] (z : R) : grand S v z=z^(3+r+4*n)*Q r n z := by
    rw [close_out,b,b,b,reduce_end,show 2+r+4*n+1=3+r+4*n by omega]
    rfl
  obtain ⟨A,x⟩ := c.enlarge s.beginning t
  refine ⟨A,?_⟩
  simpa only [e,one_pow,one_mul,full] using x

theorem all_lengths {k h : ℕ} (p : 1 ≤ k) (s : H k ≤ h) :
    ∃ A, Output A h k (model k (1:ℕ)) (model k X) := by
  by_cases a : k=1
  · subst k
    rw [main_result.1] at s
    simpa only [model,if_pos rfl,line_sum] using (band_record s).render (band_one s)
  by_cases b : k=2
  · subst k
    rw [main_result.2.1] at s
    simpa only [model,if_neg a,if_pos rfl,Slice2.final_sum,Nat.add_sub_of_le s] using
      Slice2.init.enlarge thirteen (h-13)
  let r := (k-3)%4
  let n := (k-3)/4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have j : 3+r+4*n=k := by unfold r n; omega
  have q : 22+9*r+35*n=H k := by
    rw [formula]
    have := ceil_formula (show 3≤k by omega)
    omega
  obtain ⟨A,v⟩ := straight_output hr n (h-H k)
  unfold full at v
  rw [q,j,Nat.add_sub_of_le s] at v
  exact ⟨A,by simpa only [model,if_neg a,if_neg b,one_pow,one_mul] using v⟩

theorem all_frequencies {k h : ℕ} (p : 1 ≤ k) (s : H k ≤ h) :
    ∃ A : Finset Pt, A.card=h ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧
      (maxima A).card=model k (1:ℕ) ∧ ∀ j, frequency A j=(model k (X:ℕ[X])).coeff j := by
  obtain ⟨A,w⟩ := all_lengths p s
  exact ⟨A,w.card,w.hex,w.pm,w.level,w.size,w.bins⟩

theorem spectrum_interval {r : ℕ} (a : r<4) (n t : ℕ) :
    ∃ A : Finset Pt, A.card=H (3+r+4*n)+t ∧ Hexagonal A ∧ HasPerfect A ∧
      forcing A=3+r+4*n ∧ (maxima A).card=2^r*total n ∧
      frequency A (3+r+4*n)=least r n ∧
      (∀ j, 0 < frequency A j ↔ 3+r+4*n ≤ j ∧ j ≤ 6+r+9*n) ∧
      frequency A (6+r+9*n)=2*4^n := by
  obtain ⟨A,w⟩ := straight_output a n t
  have l : ClosedLaw A r n := ⟨w.size,w.bins⟩
  rw [show 6+r+9*n=3+r+4*n+(3+5*n) by omega]
  refine ⟨A,?_,w.hex,w.pm,w.level,l.counts.1,l.counts.2,l.support,l.top⟩
  rw [w.card,formula]
  have := ceil_formula (show 3≤3+r+4*n by omega)
  omega

end Hex.Honey.Charge
