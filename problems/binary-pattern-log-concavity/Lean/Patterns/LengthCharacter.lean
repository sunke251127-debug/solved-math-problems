import Patterns.LengthConverse

/-! A test on every translated tail is necessary and sufficient,
without a preliminary no-holes hypothesis. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def UltraRows (m : Coeffs) : Prop :=
  (∀ n i j k : ℕ, 1 ≤ i → i ≤ j → j ≤ k → 0 < parts m i n →
    0 < parts m k n → 0 < parts m j n) ∧
  (∀ n s : ℕ, 1 ≤ s → s+2 ≤ n →
    normalized m n s * normalized m n (s+2) ≤ normalized m n (s+1)^2)

variable {m : Coeffs}

private theorem positive_parts (hn : ∀ i, 0 ≤ m i) (s : ℕ) :
    ∀ n, 0 ≤ parts m s n := by
  induction s with
  | zero => intro n; simp only [parts]; split <;> norm_num
  | succ s ih => exact convolve_nn hn ih

private theorem size (h₀ : m 0=0) (hn : ∀ i, 0 ≤ m i) (s n : ℕ)
    (hp : 0 < parts m s n) : s ≤ n ∧ (n=s+1 → 0 < m 2) := by
  induction s generalizing n with
  | zero =>
    refine ⟨Nat.zero_le _,fun he => ?_⟩
    simp [parts,he] at hp
  | succ s ih =>
    obtain ⟨i,j,he,hi,hj⟩ := (convolve_pos_iff hn (positive_parts hn s)).mp hp
    obtain ⟨h₁,h₂⟩ := ih j hj
    have hx : 0 < i := by
      by_contra! hx
      rw [show i=0 by omega,h₀] at hi
      exact lt_irrefl _ hi
    refine ⟨by omega,fun h => ?_⟩
    by_cases ht : i=2
    · rwa [ht] at hi
    · exact h₂ (by omega)

private theorem no_skip (h₀ : m 0=0) (hn : ∀ i, 0 ≤ m i)
    (hr : UltraRows m) (h : 0 < m 1) (n : ℕ) (hl : 2 ≤ n) (hp : 0 < m n) :
    0 < m 2 := by
  have hb (k : ℕ) : 0 < parts m k k := by
    induction k with
    | zero => simp [parts]
    | succ k ih =>
      exact (convolve_pos_iff hn (positive_parts hn k)).mpr ⟨1,k,by omega,h,ih⟩
  have ht := hr.1 n 1 (n-1) n le_rfl (by omega) (by omega) (by rwa [parts_one]) (hb n)
  exact (size h₀ hn _ _ ht).2 (by omega)

theorem Kernel.ultra_rows (hm : Kernel m) : UltraRows m :=
  ⟨fun _ _ _ _ hi hij hjk hl hr => hm.parts_interval hi hij hjk hl hr,
    fun _ _ hs hn => hm.ultra hs hn⟩

theorem kernel_iff_tails (h₀ : m 0=0) (hn : ∀ i, 0 ≤ m i) :
    Kernel m ↔ ∀ d, UltraRows (tail m d) := by
  constructor
  · exact fun hm d => (hm.tail d).ultra_rows
  · intro ht
    have hi : IntervalRow m := by
      intro i j k hij hjk hl hr
      induction j,hij using Nat.le_induction with
      | base => exact hl
      | succ j hij ih =>
        have hp := ih (by omega)
        have h : 1 ≤ j := by
          by_contra! h
          rw [show j=0 by omega,h₀] at hp
          exact lt_irrefl _ hp
        have he : ∀ l, 0 ≤ tail m (j-1) l := by
          intro l; unfold tail; split; exact le_rfl; exact hn _
        have hb := no_skip rfl he (ht (j-1)) (by
            simpa [tail,show 1+(j-1)=j by omega] using hp)
          (k-(j-1)) (by omega) (by
            simpa [tail,show k-(j-1) ≠ 0 by omega,show k-(j-1)+(j-1)=k by omega] using hr)
        simpa [tail,show 2+(j-1)=j+1 by omega] using hb
    exact (kernel_iff_four h₀ hn hi).mpr (fun d => (ht d).2 _ _ (by decide) (by decide))

end Patterns.Length
