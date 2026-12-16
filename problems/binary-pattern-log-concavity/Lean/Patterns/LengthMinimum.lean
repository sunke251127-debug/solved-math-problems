import Patterns.LengthDiagonal

/-! A sharp ULC reference sequence when each part is at least d+1.
The subtraction of d in each part makes the total vary with the row. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s n d : ℕ}

theorem Kernel.delayed (hm : Kernel m) (d : ℕ) : Kernel (delay m d) := by
  refine ⟨by simp [delay,hm.zero],fun i => hm.nn _,?_⟩
  intro i j a hij
  by_cases he : d ≤ i
  · unfold delay
    rw [show i+a-d=i-d+a by omega,show j+a-d=j-d+a by omega]
    exact hm.cross _ _ _ (by omega)
  · simp only [delay,Nat.sub_eq_zero_of_le (by omega : i ≤ d),hm.zero,zero_mul]
    exact mul_nonneg (hm.nn _) (hm.nn _)

theorem Kernel.delay_parts (hm : Kernel m) (d : ℕ) (hs : 1 ≤ s) :
    parts (delay m d) s = delay (parts m s) (d*s) := by
  induction s,hs using Nat.le_induction with
  | base => rw [parts_one,parts_one,mul_one]
  | succ s hs ih =>
    rw [parts,parts,ih,delay_product m _ d hm.zero,comm m,delay_product _ _ _ (hm.factors s hs).reg.zero,
      comm (parts m s) m]
    funext i
    simp only [delay,Nat.sub_sub,Nat.mul_succ,add_comm d]

theorem Kernel.remove_minimum (hm : Kernel m) (h : ∀ i, i ≤ d → m i=0) :
    ∃ f, Kernel f ∧ m = delay f d := by
  refine ⟨fun i => m (i+d),⟨by simpa using h d le_rfl,fun _ => hm.nn _,?_⟩,?_⟩
  · intro i j a hij
    simp only [add_right_comm i a d,add_right_comm j a d]
    exact hm.cross _ _ _ (by omega)
  · funext i
    change m i = m (i-d+d)
    by_cases hi : d ≤ i
    · rw [Nat.sub_add_cancel hi]
    · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ d),zero_add,h i (by omega),h d le_rfl]

def reference (d n s : ℕ) : ℝ := ((n-d*s-1).choose (s-1):ℝ)

theorem delay_unit {d n s : ℕ} (hs : 1 ≤ s) (hn : d*s+s ≤ n) :
    parts (delay unitPart d) s n = reference d n s := by
  rw [unit_kernel.delay_parts _ hs,delay,unit_formula hs (by omega),reference]

/-- Optimal binomial correction for a prescribed minimum part. -/
theorem Kernel.minimum_ultra (hm : Kernel m) (h : ∀ i, i ≤ d → m i=0)
    (hs : 1 ≤ s) (hn : d*(s+2)+(s+2) ≤ n) :
    parts m s n / reference d n s * (parts m (s+2) n / reference d n (s+2)) ≤
      (parts m (s+1) n / reference d n (s+1))^2 := by
  obtain ⟨f,hf,rfl⟩ := hm.remove_minimum h
  have ht := hf.diagonal hs (by omega : s+2 ≤ n-d*(s+2)) d
  have hp : n-d*(s+2)+d = n-d*(s+1) := by
    rw [show d*(s+2) = d*(s+1)+d by ring] at hn ⊢
    omega
  have hq : n-d*(s+1)+d = n-d*s := by
    rw [show d*(s+2) = d*s+d+d by ring] at hn
    rw [Nat.mul_succ]; omega
  rw [hp,hq] at ht
  unfold reference
  rw [hf.delay_parts _ hs,hf.delay_parts _ (by omega : 1 ≤ s+1),
    hf.delay_parts _ (by omega : 1 ≤ s+2)]
  exact ht

end Patterns.Length
