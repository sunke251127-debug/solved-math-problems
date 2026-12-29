import Patterns.AxisFlowUlcOnePay

/-!
# Restoring the marked multiplicity at width one

At the last possible hit count the marked coefficient vanishes.
Every other count uses the exact ratio of the two choices of sites.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem one_count_one (hi : 2*i ≤ r) (hn : n+i=s+r+t) :
    hitLine 1 1 s n r i =
      ((r-i).choose i:ℝ)*(oneFree s t * onePay 1 s (r-2*i) (r-i) t) := by
  rcases hi.eq_or_lt with h|h
  · subst r
    rw [hit_one_diag,one_core_mark hn]
    simp [onePay,markRate]
  obtain _|r := r
  · omega
  have he := edgePart_mul 1 (by omega : 2*i ≤ r)
  rw [edgePart,Nat.cast_one,one_mul,one_mul] at he
  have hl : Space.core 1 s n r i 1 = ((r-i).choose i:ℝ)*oneFree s t := by
    rw [one_free_eval]
    exact unary_core (by omega : n+i=1+s+r+t)
  rw [hitLine,Space.term,one_core_mark hn,hl,Nat.cast_one,one_mul,onePay,
    if_neg (by decide : (1:ℕ) ≠ 0),markRate]
  linarith only [congrArg (fun x : ℝ => x*oneFree s t) he]

theorem one_count (hb : b ≤ 1) (hi : 2*i ≤ r) (hn : n+i=s+r+t) :
    hitLine 1 b s n r i =
      ((r-i).choose i:ℝ)*(oneFree s t * onePay b s (r-2*i) (r-i) t) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · rw [one_count_zero hn]
    simp [onePay]
  exact one_count_one hi hn

theorem one_free_adj (s t : ℕ) :
    oneFree s t * oneFree s (t+2) ≤ oneFree s (t+1)^2 := by
  have he := (power_base (p:=1) le_rfl 0).smooth s
  rw [power_pile] at he
  exact he.adj_prior (t+2)

end Patterns.Weighted.AxisFlow
