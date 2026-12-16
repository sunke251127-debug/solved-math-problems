import Patterns.ConvLocal

/-! Simultaneous bounds from the lower and upper ends of a finite row.
The capacity M may include a nonnegative real upper shift. -/

noncomputable section
namespace Patterns.Conv

/-- The extra deficit required at i+1. At or beyond the upper support
the original adjacent inequality is automatically true. -/
def reserve (d M : ℝ) (i : ℕ) := d / max (M-i) 0

structure TwoSided (s M c d : ℝ) (a : ℕ → ℝ) : Prop where
  shift : 0 ≤ s
  lower : 0 ≤ c
  lower_one : c ≤ 1
  upper : 0 ≤ d
  upper_one : d ≤ 1
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  cap : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M
  step : ∀ i, Step s c a i (reserve d M i)

variable {s t c d M N : ℝ} {a b : ℕ → ℝ} {i j n : ℕ}

theorem reserve_nonneg (hd : 0 ≤ d) (M : ℝ) (i : ℕ) : 0 ≤ reserve d M i :=
  div_nonneg hd (le_max_right _ _)

theorem Step.ratio_iff {x : ℝ} (hs : 0 ≤ s) (hc1 : c ≤ 1) :
    Step s c a i x ↔ a i * a (i+2) ≤
      (1-c/((i:ℝ)+s+2)) * (1-x) * a (i+1)^2 := by
  have hh := Nat.cast_nonneg (α := ℝ) i
  have hp : 0 < (i:ℝ)+s+2-c := by linarith
  have hq : 0 < (i:ℝ)+s+2 := by linarith
  have he : 1 - c/((i:ℝ)+s+2) = ((i:ℝ)+s+2-c)/((i:ℝ)+s+2) := by
    field_simp
  rw [Step, normRatio, div_mul_eq_mul_div, div_le_iff₀ hp, he,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq]
  constructor <;> intro h <;> linarith only [h]

theorem cap_convolve (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ca : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M) (cb : ∀ j : ℕ, 0 < b j → (j:ℝ) ≤ N)
    (n : ℕ) (h : 0 < convolve a b n) : (n:ℝ) ≤ M+N := by
  obtain ⟨i,j,rfl,hi,hj⟩ := (convolve_pos_iff ha hb).mp h
  rw [Nat.cast_add]
  exact add_le_add (ca i hi) (cb j hj)

private theorem parallel_reserve {x y : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hy : 0 < y) :
    parallelSum (d/x) (d/y) = d/(x+y) := by
  rcases hd.eq_or_lt with e|h
  · simp [← e, parallelSum]
  rw [parallelSum, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

private theorem reserve_joint (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ia : IntervalRow a) (ib : IntervalRow b)
    (ca : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M) (cb : ∀ j : ℕ, 0 < b j → (j:ℝ) ≤ N)
    (hd : 0 ≤ d) (hn : 0 < convolve a b (n+1)) (hij : i+j=n) (hi : 0 < a i) (hj : 0 < b j) :
    reserve d (M+N) n ≤ joint a b (reserve d M) (reserve d N) i j := by
  have hg : 0 < a (i+1) ∨ 0 < b (j+1) := by
    obtain ⟨p,q,he,hp,hq⟩ := (convolve_pos_iff ha hb).mp hn
    rcases le_or_gt (i+1) p with h|h
    · exact Or.inl (ia (by omega) h hi hp)
    · exact Or.inr (ib (by omega) (by omega) hj hq)
  have hm := sub_nonneg.mpr (ca i hi)
  have hv := sub_nonneg.mpr (cb j hj)
  have hx (h : 0 < a (i+1)) : 0 < M-(i:ℝ) := by
    have := ca _ h
    push_cast at this
    linarith
  have hy (h : 0 < b (j+1)) : 0 < N-(j:ℝ) := by
    have := cb _ h
    push_cast at this
    linarith
  have e : M+N-(n:ℝ) = (M-i)+(N-j) := by rw [← hij,Nat.cast_add]; ring
  unfold joint reserve
  rw [e, max_eq_left (add_nonneg hm hv)]
  split
  · rename_i hz
    have hp := hy (hg.resolve_left (by simp [hz]))
    rw [max_eq_left hv]
    exact div_le_div_of_nonneg_left hd hp (by linarith)
  rename_i hz
  have hp := hx (lt_of_le_of_ne (ha _) (Ne.symm hz))
  split
  · rw [max_eq_left hm]
    exact div_le_div_of_nonneg_left hd hp (by linarith)
  rename_i hz'
  rw [max_eq_left hm,max_eq_left hv, parallel_reserve hd hp (hy (lt_of_le_of_ne (hb _) (Ne.symm hz')))]

theorem two_sided_at (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ia : IntervalRow a) (ib : IntervalRow b)
    (ca : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M) (cb : ∀ j : ℕ, 0 < b j → (j:ℝ) ≤ N)
    (step : ∀ i j, i+j=n → 0 < a i → 0 < b j →
      Step s c a i (reserve d M i) ∧ Step t c b j (reserve d N j)) :
    Step (s+t) c (convolve a b) n (reserve d (M+N) n) := by
  rcases (convolve_nn ha hb (n+1)).eq_or_lt with e|hn
  · have hz : convolve a b n * convolve a b (n+2) = 0 := by
      by_contra hne
      obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hne
      have hp := convolve_interval ha hb ia ib (show n ≤ n+1 by omega)
        (show n+1 ≤ n+2 by omega)
        (lt_of_le_of_ne (convolve_nn ha hb n) (Ne.symm hl))
        (lt_of_le_of_ne (convolve_nn ha hb (n+2)) (Ne.symm hr))
      exact hp.ne e
    rw [Step, hz, ← e]
    simp
  apply local_floor hs ht hc hc1 ha hb ia ib (fun i _ => reserve_nonneg hd M i)
    (fun j _ => reserve_nonneg hd N j) step
  · exact fun _ _ he => reserve_joint ha hb ia ib ca cb hd hn he
  · have := cap_convolve ha hb ca cb _ hn
    push_cast at this
    have h : 1 ≤ M+N-(n:ℝ) := by linarith
    rw [reserve, max_eq_left (by linarith : 0 ≤ M+N-(n:ℝ)), div_le_iff₀ (by linarith)]
    linarith

/-- Two independent parameters in [0,1], with additive lower shifts
and additive upper capacities. -/
theorem TwoSided.convolve (ha : TwoSided s M c d a) (hb : TwoSided t N c d b) :
    TwoSided (s+t) (M+N) c d (Patterns.Conv.convolve a b) where
  shift := add_nonneg ha.shift hb.shift
  lower := ha.lower
  lower_one := ha.lower_one
  upper := ha.upper
  upper_one := ha.upper_one
  nn := convolve_nn ha.nn hb.nn
  interval := convolve_interval ha.nn hb.nn ha.interval hb.interval
  cap := cap_convolve ha.nn hb.nn ha.cap hb.cap
  step _ := two_sided_at ha.shift hb.shift ha.lower ha.lower_one ha.upper ha.upper_one
    ha.nn hb.nn ha.interval hb.interval ha.cap hb.cap (fun i j _ _ _ => ⟨ha.step i, hb.step j⟩)

end Patterns.Conv
