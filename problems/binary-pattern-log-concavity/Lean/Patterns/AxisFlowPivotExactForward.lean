import Patterns.AxisFlowPivotExactLength

/-!
# A direct bound for every forward comparison

The reduced delay is at most (p−2)(i−j)−1. The rate comparison
turns its square into a bound on the excess of the two products.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_length (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*(16*((p:ℝ)-2)^2/((t:ℝ)+1)^2))*(S.mid*T.mid) := by
  have hj := F.lt
  obtain ⟨_,_,_,hh⟩ := F.raised_forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart p s w j a+(v+2) := by omega
  obtain ⟨h1,h2,_⟩ := F.direct_range hp ht hv'
  dsimp only
  rw [← Nat.cast_sub hj.le]
  apply (F.raised_direct_distortion hp hl ht hv').trans
  apply mul_le_mul_of_nonneg_right _ (F.raised_middle hl ht).le
  apply direct_scalar (by omega) h1 h2
  have hx : 1 ≤ ((p:ℝ)-2)*((i-j:ℕ):ℝ) := by
    have h₁ : 5 ≤ (p:ℝ) := by exact_mod_cast hp
    have h₂ : 1 ≤ ((i-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i-j by omega)
    nlinarith
  rw [mul_assoc _ (_ / _),div_mul_cancel₀ _ (by positivity)]
  linarith only [hx]

theorem PairFrame.wide_forward (F : PairFrame p k s r w i j) (hp : 18 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp',_,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  have hs := F.free
  have hw := F.left_le
  have hh := WideMoment.forward hp (F.score.trans hs) hs hi
    (by omega : 1 ≤ r-2*i) (by omega) t
  rw [show r-2*i+i=r-i by omega] at hh
  exact ScoreSlice.of_excess (F.raised a n).2 (F.raised_length (by omega) hl ht)
    (exact_raised_allowance hp' hi (by omega) ht hh)

end Patterns.Weighted.AxisFlow
