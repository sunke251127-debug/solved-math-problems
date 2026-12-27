import Patterns.FixedRateScore
import Patterns.PermanentRate

/-!
# A family approaching one half from below

Keep p=5, use orientation III and put n=2k+2. Every split
works. The rational bound is strict at each k and its error
is less than 2/(k+1).
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis

variable {a b k : ℕ}

def test (k : ℕ) : ℝ :=
  ((k:ℝ)+2)*((k:ℝ)-2)*(2*(k:ℝ)-3) / (((k:ℝ)+1)*(2*(k:ℝ)+1)^2)

theorem test_eq (hk : 4 ≤ k) :
    ((k:ℝ)+2)*Permanent.rate 5 k false false = test k := by
  unfold Permanent.rate
  have hn : Permanent.num 5 k false false = (k+1)*((k-2)*(2*k-3))*2*1*2 := by
    norm_num [Permanent.num,Permanent.left,Nat.factorial]
  have hd : Permanent.den 5 k false = (2*k+1)*(2*k+2)*((2*k+1)*(2*k+2)) := by
    norm_num [Permanent.den,Permanent.size,Recovery.rising] <;> ring
  rw [hn,hd]
  simp only [Nat.cast_mul,Nat.cast_sub (show 2 ≤ k by omega),
    Nat.cast_sub (show 3 ≤ 2*k by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold test
  field_simp
  ring

theorem test_lower (k : ℕ) : 1/2-2/((k:ℝ)+1) < test k := by
  unfold test
  field_simp
  nlinarith only [sq_nonneg (4*(k:ℝ)-5)]

theorem witness (hk : 4 ≤ k) (hab : a+b=5) :
    ∃ c : Center, c.base=false ∧ c.start=false ∧ c.a=a ∧ c.b=b ∧
      c.n=2*k+2 ∧ c.k=k ∧ Space.Strip c 0 1 ∧ normalized c = test k := by
  let c : Center := ⟨false,false,a,b,2*k+2,k,by omega,by omega,by omega⟩
  have hp : c.p=5 := hab
  have hs : Space.Strip c 0 1 := by
    refine ⟨hp.ge,?_,le_rfl,?_,?_⟩
    · change 2*0+3 ≤ k+0
      omega
    · rw [hp]
      decide
    rw [hp,mul_zero]
    change 2*k+2=k+0+(k+0)+0+(5-4+1)
    omega
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,hs,?_⟩
  rw [of_limit (by omega : 2 ≤ c.p) hs.limit,Permanent.speed hs hk,hp]
  exact test_eq hk

end Patterns.Weighted.FixedRate
