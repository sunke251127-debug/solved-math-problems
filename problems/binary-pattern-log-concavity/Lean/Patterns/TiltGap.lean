import Patterns.TiltMatrix
import Patterns.PathSupport
import Patterns.IVGlobal

/-! A finite-row comparison test using only natural number arithmetic. -/

namespace Patterns.Weighted.FiniteRow

def beats (f : ℕ → ℕ) (j k : ℕ) : Bool :=
  decide ((j+1)*f j^2*f k^2 + (k+1)*(f (k-1)*f (k+1))*f j^2 <
     (k+1)*f k^2*f j^2 + (j+1)*(f (j-1)*f (j+1))*f k^2)

private theorem compare (f : ℕ → ℕ) (j k : ℕ) (hj : 0 < f j) (hk : 0 < f k)
    (h : beats f j k=true) :
    ((j:ℝ)+1)*(1-(f (j-1):ℝ)*f (j+1)/(f j:ℝ)^2) <
    ((k:ℝ)+1)*(1-(f (k-1):ℝ)*f (k+1)/(f k:ℝ)^2) := by
  rw [beats, decide_eq_true_eq] at h
  have ht : ((j:ℝ)+1)*(f j:ℝ)^2*(f k:ℝ)^2 +
      ((k:ℝ)+1)*(f (k-1)* (f (k+1):ℝ))*(f j:ℝ)^2 <
      ((k:ℝ)+1)*(f k:ℝ)^2*(f j:ℝ)^2 +
      ((j:ℝ)+1)*(f (j-1)*(f (j+1):ℝ))*(f k:ℝ)^2 := by exact_mod_cast h
  field_simp
  linarith only [ht]

def wins (f : ℕ → ℕ) (j K : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => wins f j K m && (decide (K+m=j) || beats f j (K+m))

private theorem beats_all (f : ℕ → ℕ) (j K m : ℕ) (h : wins f j K m=true)
    (k : ℕ) (hk : K ≤ k) (hk' : k < K+m) (hne : k ≠ j) : beats f j k=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [wins,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases (show k < K+m ∨ k=K+m by omega) with hl|rfl
    · exact ih h.1 hl
    exact h.2.resolve_left hne

theorem winner (w : Family) (hp : w.a+w.b=1) (n d c a b K j m : ℕ)
    (hn : 1 ≤ n) (hd : 0 < d) (hz : (d:ℝ)*w.z=1)
    (hc : (d:ℝ)*w.pathLaw.c=c) (ha : w.model.rowShift+w.offset=a)
    (hb : w.model.degreeShift=b) (hK : 2 ≤ K) (hj : K ≤ j)
    (hj' : j+b+(j+a+1)/2 ≤ n) (hm : n < K+m+b+(K+m+a+1)/2)
    (hw : wins (score n d c a b) j K m=true) :
    Down.Winner w n K j := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hz' : 0 < w.z := by
    rcases w.hz.eq_or_lt with h|h
    · rw [← h,mul_zero] at hz; norm_num at hz
    exact h
  have sup (k : ℕ) (hk : K ≤ k) :
      0 < w.words n k ↔ k+b+(k+a+1)/2 ≤ n := by
    rw [w.weighted_three_support hp n k hn (by omega), if_pos hz', hb,
      show w.index k=k+a by unfold Family.index;omega]
  let f := score n d c a b
  have eq (k : ℕ) (hk : 1 ≤ k) : (f k:ℝ)=(d:ℝ)^(k+a)*w.words n k :=
    score_eq w hp n d c a b hn hz hc ha hb k hk
  have pos (k : ℕ) (hk : K ≤ k) (hk' : 0 < w.words n k) : 0 < f k := by
    rw [← Nat.cast_pos (α:=ℝ),eq k (by omega)]
    positivity
  have gap (k : ℕ) (hk : K ≤ k) (hv : 0 < w.words n k) :
      w.gap false n k = ((k:ℝ)+1)*(1-(f (k-1):ℝ)*f (k+1)/(f k:ℝ)^2) := by
    simp only [Family.gap,Bool.false_eq_true,if_false]
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),
      mul_mul_mul_comm,mul_pow,← pow_add,← pow_mul,show k-1+a+(k+1+a)=(k+a)*2 by omega]
    field_simp
  have hjw := (sup j hj).mpr hj'
  refine ⟨hj,hjw,?_⟩
  intro k hk hv hne
  have h := (sup k hk).mp hv
  rw [gap j hj hjw,gap k hk hv]
  exact compare f j k (pos _ hj hjw) (pos _ hk hv)
    (beats_all f j K m hw k hk (by omega) hne)

/-- A successful integer test proves each strict comparison at positive scores. -/
theorem wins_strict (f : ℕ → ℕ) (j K m k : ℕ) (h : wins f j K m=true)
    (hj : 0 < f j) (hk : 0 < f k) (hl : K ≤ k) (hr : k < K+m) (hne : k ≠ j) :
    ((j:ℝ)+1)*(1-(f (j-1):ℝ)*f (j+1)/(f j:ℝ)^2) <
    ((k:ℝ)+1)*(1-(f (k-1):ℝ)*f (k+1)/(f k:ℝ)^2) :=
  compare f j k hj hk (beats_all f j K m h k hl hr hne)

end Patterns.Weighted.FiniteRow
