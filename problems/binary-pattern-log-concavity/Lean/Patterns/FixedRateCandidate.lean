import Patterns.FixedRateSharp
import Patterns.FixedRateEight

/-!
# Literal eight-bit centers in orientation III

The maximizing score depends only on the lower score cutoff.
Any split of the width realizes the predicted value at this
score. The middle count is positive even at weight zero.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis

variable {a b k K : ℕ} {c : Center}

def At (K : ℕ) (c : Center) :=
  c.p=6 ∧ c.base=false ∧ c.start=false ∧ c.k=max 6 K ∧ c.n=2*c.k+3

theorem eight_eq (hk : 4 ≤ k) :
    ((k:ℝ)+2)*Permanent.rate 6 k false false = eight k := by
  unfold Permanent.rate
  have hn : Permanent.num 6 k false false = (k+1)*((k-2)*(2*k-3))*3*2*6 := by
    norm_num [Permanent.num,Permanent.left,Nat.factorial]
  have hd : Permanent.den 6 k false =
      (2*k+1)*(2*k+2)*((2*k+1)*(2*k+2)*(2*k+3)) := by
    norm_num [Permanent.den,Permanent.size,Recovery.rising] <;> ring
  rw [hn,hd]
  simp only [Nat.cast_mul,Nat.cast_sub (show 2 ≤ k by omega),
    Nat.cast_sub (show 3 ≤ 2*k by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold eight top bottom
  field_simp <;> ring

theorem At.strip (hc : At K c) : Space.Strip c 0 1 := by
  obtain ⟨hp,hb,hs,hk,hn⟩ := hc
  refine ⟨by omega,by omega,le_rfl,by omega,?_⟩
  simp [Joint.degreeShift,Joint.rowShift,hb,hs,hp,hn,two_mul]

theorem At.value (hc : At K c) :
    c.fits 6 K ∧ 0 < c.row 0 c.k ∧ normalized c = eight (max 6 K) := by
  have h := hc.strip
  obtain ⟨hp,hb,hs,hk,_⟩ := hc
  refine ⟨⟨hp.ge,by omega⟩,?_,?_⟩
  · rw [Permanent.fixed h.center.1.bound le_rfl]
    exact h.center.1.pos
  rw [of_limit (by omega : 2 ≤ c.p) h.limit,Permanent.speed h (by omega),hp,hb,hs,hk]
  exact eight_eq (by omega)

theorem exists_at (K : ℕ) (hab : a+b=6) :
    ∃ c : Center, c.a=a ∧ c.b=b ∧ At K c := by
  let k := max 6 K
  exact ⟨⟨false,false,a,b,2*k+3,k,by omega,by omega,by unfold k; omega⟩,
    rfl,rfl,hab,rfl,rfl,rfl,rfl⟩

theorem eight_mem (K : ℕ) : eight (max 6 K) ∈ values 6 K := by
  obtain ⟨c,_,_,hc⟩ := exists_at K (show 0+6=6 by decide)
  exact ⟨c,hc.value.1,hc.value.2.1,hc.value.2.2.symm⟩

end Patterns.Weighted.FixedRate
