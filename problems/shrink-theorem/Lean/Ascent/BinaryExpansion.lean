import Ascent.BinaryPhase
import Mathlib.Data.Nat.Choose.Sum

namespace Ascent

/-- After j changes of bit, the initial binary word has ceil(j/2) ascents. -/
private noncomputable def afterFlips (n j : Nat) := binaryCount n ((j+1)/2) (j%2)

private noncomputable def exits (n j : Nat) :=
  ∑ i ∈ Finset.range ((j+1)/2), (recordWords n i ((j+1)/2-i)).card

private theorem flips_step (n j : Nat) : afterFlips (n+1) j =
    afterFlips n j + afterFlips n (j+1) + exits n j := by
  unfold afterFlips exits
  rw [binaryCount]
  by_cases h : j%2 = 0
  · have h₁ : (j+1)%2 = 1 := by omega
    have h₂ : (j+1+1)/2 = (j+1)/2+1 := by omega
    simp [h,h₁,h₂]
  · have h₁ : j%2 = 1 := by omega
    have h₂ : (j+1)%2 = 0 := by omega
    have h₃ : (j+1+1)/2 = (j+1)/2 := by omega
    simp [h₁,h₂,h₃]
    ac_rfl

private def spread (n : Nat) (f : Nat → Nat) (p : Nat) :=
  ∑ j ∈ Finset.range (n+1), n.choose j * f (p+j)

private theorem spread_succ (n : Nat) (f : Nat → Nat) (p : Nat) :
    spread (n+1) f p = spread n f p + spread n f (p+1) := by
  unfold spread
  rw [Finset.sum_range_succ' (n := n+1)]
  simp only [Nat.choose_succ_succ,Nat.add_mul,Finset.sum_add_distrib,
    Nat.choose_zero_right,one_mul,add_zero]
  have h : (∑ j ∈ Finset.range (n+1), n.choose (j+1) * f (p+(j+1))) + f p =
      ∑ j ∈ Finset.range (n+1), n.choose j * f (p+j) := by
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    simp
  simp only [show ∀ j, p+1+j=p+(j+1) by omega]
  rw [← h]
  ac_rfl

private theorem expansion (n j : Nat) : afterFlips n j =
    2^n + ∑ s ∈ Finset.range n, spread s (exits (n-1-s)) j := by
  induction n generalizing j with
  | zero => simp [afterFlips,binaryCount]
  | succ n ih =>
    rw [flips_step,ih j,ih (j+1),Finset.sum_range_succ' (n := n),pow_succ]
    have he (s : Nat) : n-1-s = n-(s+1) := by omega
    simp only [spread_succ,Finset.sum_add_distrib, Nat.add_sub_cancel,he,
      Nat.sub_zero,show ∀ (f : Nat → Nat) p, spread 0 f p = f p by simp [spread]]
    omega

/-- Locally finite binary-prefix expansion of the ordinary generating series,
    stated coefficient by coefficient and valid also at n=0. -/
theorem binary_prefix_expansion (n : Nat) : A (n+1) = 2^n +
    ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range (s+1), s.choose j *
      ∑ i ∈ Finset.range ((j+1)/2), (recordWords (n-1-s) i ((j+1)/2-i)).card := by
  rw [count_by_records]
  simpa [afterFlips,spread,exits] using expansion n 0

end Ascent
