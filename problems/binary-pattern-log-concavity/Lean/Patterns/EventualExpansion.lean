import Patterns.WeightedFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first correction for the shifted binomial recursion, at arbitrary
nonnegative activity and with no restriction on the extra length. -/

noncomputable section
open Filter Topology Finset
namespace Patterns.Weighted.Eventual

def unitScale (s n : ℕ) : ℝ := (s.factorial : ℝ)/(n : ℝ)^s

/-- Exact recursion after scaling the shifted binomial coefficient. -/
theorem shift_step (s n a : ℕ) (hn : a ≤ n) (hn' : 0 < (n : ℝ)) :
    unitScale (s+1) n * shifted n (s+1) a =
      unitScale s n * shifted n s a * (1-((a : ℝ)+s)/n) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (n-a) s)
  by_cases h : s ≤ n-a
  · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h,
      Nat.cast_sub hn] at e
    simp only [unitScale, shifted, if_pos hn, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    linear_combination e
  · simp [shifted,hn,Nat.choose_eq_zero_of_lt (by omega : n-a < s+1),
      Nat.choose_eq_zero_of_lt (by omega : n-a < s)]

private theorem shift_zero (s a : ℕ) :
    Tendsto (fun n => unitScale s n * shifted n s a) atTop (𝓝 1) := by
  have ht := (shifted_choose_leading a s).const_mul (s.factorial:ℝ)
  have hp : (s.factorial:ℝ) ≠ 0 := by positivity
  rw [mul_one_div,div_self hp] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with n hn
  rw [shifted,if_pos hn,unitScale]
  ring

def offsetSum (s : ℕ) (a : ℝ) : ℝ := s*(a+((s:ℝ)-1)/2)

theorem shift_first (s a : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-unitScale s n * shifted n s a))
      atTop (𝓝 (offsetSum s a)) := by
  induction s with
  | zero =>
    have h := tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))
    rw [show offsetSum 0 a = 0 by simp [offsetSum]]
    apply h.congr'
    filter_upwards [eventually_ge_atTop a] with n hn
    simp [shifted,unitScale,hn]
  | succ s ih =>
    have h := ih.add ((shift_zero s a).mul_const ((a:ℝ)+s))
    rw [show offsetSum s a + 1*((a:ℝ)+s) = offsetSum (s+1) a by
      unfold offsetSum; push_cast; ring] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0] with n hn hn'
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
    rw [shift_step s n a hn hp]
    field_simp
    ring

private def deficit (s : ℕ) (a c d : ℝ) : ℝ := offsetSum s a * c + s*d

private theorem deficit_sum (s p a : ℕ) (c d : ℝ) :
    (∑ i ∈ range p, deficit s ↑(a+i+1) c d) =
      deficit s a (p*c) (p*d+(p:ℝ)*(p+1)/2*c) := by
  induction p with
  | zero => simp [deficit]
  | succ p ih =>
    rw [sum_range_succ, ih]
    unfold deficit offsetSum
    push_cast
    ring

private theorem combine (p s a b : ℕ) (z u v A B : ℝ)
    (f g : ℕ → ℕ → ℝ)
    (hf : ∀ x, Tendsto (fun n : ℕ => (n:ℝ)*(u-unitScale s n * f n x))
      atTop (𝓝 (deficit s x u A)))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(v-unitScale s n * g n b))
      atTop (𝓝 (deficit s b v B))) :
    Tendsto (fun n : ℕ => (n:ℝ)*((p*u+z*v)-unitScale s n *
      ((∑ i ∈ range p, f n (a+i+1))+z*g n b))) atTop
      (𝓝 (deficit s a (p*u+z*v) (p*A+(p:ℝ)*(p+1)/2*u+z*(B+(b-(a:ℝ))*v)))) := by
  have h := (tendsto_finset_sum (range p) fun i _ => hf (a+i+1)).add (hg.const_mul z)
  rw [deficit_sum, show deficit s a (p*u) (p*A+(p:ℝ)*(p+1)/2*u) + z*deficit s b v B =
    deficit s a (p*u+z*v) (p*A+(p:ℝ)*(p+1)/2*u+z*(B+(b-(a:ℝ))*v)) by
      unfold deficit offsetSum; ring] at h
  apply h.congr'
  filter_upwards with n
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_range,nsmul_eq_mul]
  ring

variable {Z : ℝ} (m : Model Z)

/-- Total cost over the tilings, with multiplicity and activity included. -/
def cost : ℕ → ℝ
  | 0 => 0
  | 1 => m.p*(m.p+1)/2
  | i+2 => m.p * cost (i+1) + m.p*(m.p+1)/2 * mass m (i+1) +
      m.z * (cost i + m.p * mass m i)

theorem row_first (p : ℕ) (hp : m.p = p) (s j a : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(mass m j-unitScale s n * row m p s n j a)) atTop
      (𝓝 (offsetSum s a * mass m j + s*cost m j)) := by
  have hs (b : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)*(1-unitScale s n * shifted n s b))
      atTop (𝓝 (deficit s b 1 0)) := by
    simpa only [deficit,mul_one,mul_zero,add_zero] using shift_first s b
  change Tendsto _ _ (𝓝 (deficit s a (mass m j) (cost m j)))
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
    match j with
    | 0 => simpa only [mass,row,cost] using hs a
    | 1 =>
      have h := combine p s a a m.boundary 1 1 0 0 (fun n => shifted n s)
        (fun n => shifted n s) hs (hs a)
      simpa only [row,mass,cost,hp,mul_zero,mul_one,sub_self,zero_add,add_zero] using h
    | i+2 =>
      have h := combine p s a (a+p) m.z (mass m (i+1)) (mass m i)
        (cost m (i+1)) (cost m i) (fun n => row m p s n (i+1)) (fun n => row m p s n i)
        (ih (i+1) (by omega)) (ih i (by omega) (a+p))
      simpa only [mass,row,cost,hp,Nat.cast_add,add_sub_cancel_left] using h

end Patterns.Weighted.Eventual
