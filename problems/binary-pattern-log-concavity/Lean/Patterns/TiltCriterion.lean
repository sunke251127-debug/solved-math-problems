import Patterns.TiltRegularize

/-! Uniform control of the perturbation for all positive real tilts.
This removes the strictness assumption in the one-variable criterion. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length Filter Topology

variable {m n k : ℕ} {f g a b : Coeffs} {r z t : ℝ}

theorem poly_nn (hf : Base m f) (hg : Base n g) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ poly f g t k :=
  convolve_nn (fun i => mul_nonneg (hf.nn i) (pow_nonneg ht _)) hg.nn k

private theorem squeeze (hf : Base m f) (hg : Base n g) (hz : 1 ≤ z)
    (ht : 0 ≤ t) (k : ℕ) :
    poly f g t k ≤ poly (arch m z f) (arch n z g) t k ∧
    poly (arch m z f) (arch n z g) t k ≤ z^(m^2+n^2) * poly f g t k := by
  have ht' (i : ℕ) : 0 ≤ f i * t^i * g (k-i) :=
    mul_nonneg (mul_nonneg (hf.nn _) (pow_nonneg ht _)) (hg.nn _)
  let p (i : ℕ) := i*(m-i) + (k-i)*(n-(k-i))
  have he (i : ℕ) : arch m z f i * t^i * arch n z g (k-i) =
      z^(p i) * (f i * t^i * g (k-i)) := by
    unfold arch p
    rw [pow_add]
    ring
  have hu (v i : ℕ) : i*(v-i) ≤ v^2 := by
    rcases le_or_gt i v with h|h
    · rw [sq]
      exact Nat.mul_le_mul h (by omega)
    · rw [Nat.sub_eq_zero_of_le h.le,mul_zero]
      exact Nat.zero_le _
  simp only [poly,convolve,he,mul_sum]
  exact ⟨sum_le_sum (fun i _ => le_mul_of_one_le_left (ht' i) (one_le_pow₀ hz)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hz (Nat.add_le_add (hu m i) (hu n (k-i)))) (ht' i))⟩

theorem Test.arch (h : Test f g k r) (hf : Base m f) (hg : Base n g) (hr : 0 ≤ r)
    (hz : 1 ≤ z) :
    Test (Relative.arch m z f) (Relative.arch n z g) k ((z^(m^2+n^2))^2*r) := by
  intro t ht
  have hv (i : ℕ) := squeeze hf hg hz ht.le i
  have hn (i : ℕ) := poly_nn hf hg ht.le i
  apply le_trans (mul_le_mul (hv k).2 (hv (k+2)).2
    ((hn _).trans (hv _).1) (mul_nonneg (pow_nonneg (zero_le_one.trans hz) _) (hn _)))
  rw [mul_mul_mul_comm,← sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h _ ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hn _) (hv _).1 _) hr)) (sq_nonneg _)

/-- The full-interval tilt test is necessary and sufficient, even for
inputs whose positive intervals are proper subintervals or singletons. -/
theorem universal_iff_test (hf : Ref m f) (hg : Ref n g) (hr : 0 ≤ r) :
    Universal m n f g k r ↔ Test f g k r := by
  refine ⟨fun h => h.test hf.toBase hg.toBase,?_⟩
  intro h a b ha hb
  have hc (m : ℕ) (f : Coeffs) : Continuous fun z : ℝ => arch m z f :=
    continuous_pi fun i => (continuous_id.pow _).mul continuous_const
  let P (i : ℕ) (z : ℝ) := mix (arch m z f) (arch n z g) a b i
  have hp (i : ℕ) : Continuous (P i) :=
    continuous_mix (hc m f) (hc n g) continuous_const continuous_const i
  let X (z : ℝ) := P k z * P (k+2) z
  let Y (z : ℝ) := (z^(m^2+n^2))^2*r*(P (k+1) z)^2
  have hx : Continuous X := (hp _).mul (hp _)
  have hy : Continuous Y :=
    (((continuous_id.pow _).pow 2).mul continuous_const).mul ((hp _).pow 2)
  have he : X 1 ≤ Y 1 := by
    apply le_of_tendsto_of_tendsto
      (hx.continuousWithinAt (s := Set.Ioi 1) (x := 1)).tendsto
      (hy.continuousWithinAt (s := Set.Ioi 1) (x := 1)).tendsto
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change 1 < z at hz
    exact (strict_iff (hf.strict hz) (hg.strict hz)
      (mul_nonneg (sq_nonneg _) hr)).mpr (h.arch hf.toBase hg.toBase hr hz.le) _ _ ha hb
  have hs (m : ℕ) (a : Coeffs) : arch m 1 a = a := by funext i; simp [arch]
  simpa only [X,Y,P,hs,one_pow,one_mul] using he

/-- For arbitrary positive references one may retain the two subintervals. -/
theorem universal_iff_bands (hf : Base m f) (hg : Base n g) (hr : 0 ≤ r) :
    Universal m n f g k r ↔
      ∀ i j u v : ℕ, j ≤ m → v ≤ n → ∀ c d t s : ℝ, 0 < c → 0 < d → 0 < t → 0 < s →
        let p := mix f g (band i j c t) (band u v d s)
        p k * p (k+2) ≤ r*p (k+1)^2 := by
  constructor
  · intro h i j u v hj hv c d t s hc hd ht hs
    exact h _ _ (row_band hj hc.le ht.le) (row_band hv hd.le hs.le)
  · intro h
    by_contra hn
    obtain ⟨R,hR,_,a,b,hab,ha,hb⟩ := max_geo hf hg hr hn
    obtain ⟨p,q,_,hp,hq⟩ := (mix_pos_iff hf hg hab.left hab.right).mp hab.mid
    obtain ⟨i,j,c,t,_,hj,hc,ht,h₁⟩ := ha.band hab.left ⟨p,hp⟩
    obtain ⟨u,v,d,s,_,hv,hd,hs,h₂⟩ := hb.band hab.right ⟨q,hq⟩
    subst a b
    exact ((mul_lt_mul_of_pos_right hR (pow_pos hab.mid 2)).trans_eq hab.eq.symm).not_ge
      (h i j u v hj hv c d t s hc hd ht hs)

end Patterns.Relative
