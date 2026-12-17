import Patterns.LengthStrictTP

/-! Equality on descending diagonals and for every minimum
length. The upper index is exactly the longest part in the left column. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s n d : ℕ}

theorem Kernel.diagonal_equality_iff (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s+2 ≤ n) (hp : 0 < parts m (s+1) (n+d)) :
    normalized m (n+d+d) s * normalized m n (s+2) = normalized m (n+d) (s+1)^2 ↔
      GeometricThrough m (n+d+d+1-s) := by
  constructor
  · exact fun he => by_contra fun hf => (hm.strict_diagonal h hs hn d hp hf).ne he
  · intro hg
    rw [hg.normalized hm h hs (by omega) le_rfl,
      hg.normalized hm h (by omega : 1 ≤ s+1) (by omega) (by omega),
      hg.normalized hm h (by omega : 1 ≤ s+2) hn (by omega),
      mul_mul_mul_comm,← pow_add,← pow_add,mul_pow,← pow_mul,← pow_mul,
      show s+(s+2)=(s+1)*2 by omega,
      show n+d+d-s+(n-(s+2))=(n+d-(s+1))*2 by omega]

theorem Kernel.minimum_equality_iff (hm : Kernel m) (h : ∀ i, i ≤ d → m i=0)
    (h₁ : 0 < m (d+1)) (hs : 1 ≤ s) (hn : d*(s+2)+(s+2) ≤ n)
    (hp : 0 < parts m (s+1) n) :
    parts m s n / reference d n s * (parts m (s+2) n / reference d n (s+2)) =
      (parts m (s+1) n / reference d n (s+1))^2 ↔
      GeometricThrough (fun i => m (i+d)) (n-d*s+1-s) := by
  obtain ⟨f,hf,rfl⟩ := hm.remove_minimum h
  have hx : n-d*(s+2)+d = n-d*(s+1) := by
    rw [show d*(s+2) = d*(s+1)+d by ring] at hn ⊢
    omega
  have hy : n-d*(s+1)+d = n-d*s := by
    rw [show d*(s+2) = d*s+d+d by ring] at hn
    rw [Nat.mul_succ]; omega
  have ht : (fun i => delay f d (i+d)) = f := by funext i; simp [delay]
  rw [delay,Nat.add_sub_cancel_left] at h₁
  rw [hf.delay_parts _ (by omega : 1 ≤ s+1),delay,← hx] at hp
  have he := hf.diagonal_equality_iff h₁ hs (by omega : s+2 ≤ n-d*(s+2)) hp
  rw [hx,hy] at he
  rw [ht,hf.delay_parts _ hs,hf.delay_parts _ (by omega : 1 ≤ s+1),
    hf.delay_parts _ (by omega : 1 ≤ s+2)]
  exact he

end Patterns.Length
