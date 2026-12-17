import Patterns.CassiniSign
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Max

noncomputable section

namespace Patterns.Cassini
open Finset Polynomial

private def defect (r : ℕ) (a : ℕ → ℚ) : Polynomial ℚ :=
  weighted r a ^ 2 - weighted (r-1) a * weighted (r+1) a

private theorem coeff_defect (r L : ℕ) (a : ℕ → ℚ) :
    2*(defect r a).coeff L =
      ∑ p ∈ antidiagonal L, kernel r p.1 p.2 * (a p.1 * a p.2) := by
  have h := Finset.Nat.sum_antidiagonal_swap (n:=L)
    (f := fun p : ℕ × ℕ => ((T (r-1) p.1:ℚ)*T (r+1) p.2)*(a p.1*a p.2))
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  unfold defect kernel
  simp only [pow_two, coeff_sub, coeff_mul, coeff_weighted, sub_mul,
    sum_sub_distrib]
  rw [show (∑ p ∈ antidiagonal L, (↑(T (r-1) p.2):ℚ)*↑(T (r+1) p.1)*(a p.1*a p.2)) =
      (∑ p ∈ antidiagonal L, (↑(T (r-1) p.1):ℚ)*↑(T (r+1) p.2)*(a p.1*a p.2)) by
        calc
          _ = ∑ p ∈ antidiagonal L, (T (r-1) p.2:ℚ)*T (r+1) p.1*(a p.2*a p.1) := by
            apply Finset.sum_congr rfl; intro p _; ring
          _ = _ := h]
  simp only [mul_sub, mul_sum]
  rw [show (∑ p ∈ antidiagonal L, (2:ℚ)*((T r p.1*a p.1)*(T r p.2*a p.2))) =
      ∑ p ∈ antidiagonal L, 2*(T r p.1:ℚ)*T r p.2*(a p.1*a p.2) by
        apply Finset.sum_congr rfl; intros; ring]
  have e : (∑ p ∈ antidiagonal L, (2:ℚ)*((T (r-1) p.1*a p.1)*(T (r+1) p.2*a p.2))) =
      2*∑ p ∈ antidiagonal L, (T (r-1) p.1:ℚ)*T (r+1) p.2*(a p.1*a p.2) := by
    rw [mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [e]
  ring

private theorem constant_defect {r : ℕ} (hr : 0 < r) :
    defect r (fun _ => 1) = (-X)^r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simpa [defect, weighted_one] using polynomial_cassini m

private theorem shell_sum {r L : ℕ} (hr : 0 < r) :
    (∑ p ∈ antidiagonal L, kernel r p.1 p.2) =
      2*((-X : Polynomial ℚ)^r).coeff L := by
  simpa [constant_defect hr] using (coeff_defect r L (fun _ => 1)).symm

private theorem single_crossing {α : Type*} (S : Finset α) (c w : α → ℚ)
    (hc : ∑ x ∈ S, c x = 0) (hw : ∀ x ∈ S, ∀ y ∈ S, 0 < c x → c y < 0 → w y ≤ w x) :
    0 ≤ ∑ x ∈ S, c x*w x := by
  classical
  by_cases he : (S.filter fun x => c x < 0).Nonempty
  · obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image _ w he
    obtain ⟨hzS,hzc⟩ := Finset.mem_filter.mp hz
    have main : 0 ≤ ∑ x ∈ S, c x*(w x-w z) := by
      apply Finset.sum_nonneg
      intro x hx
      rcases lt_trichotomy (c x) 0 with hn|hz'|hp
      · exact mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr (hzmax x (Finset.mem_filter.mpr ⟨hx,hn⟩)))
      · simp [hz']
      · exact mul_nonneg hp.le (sub_nonneg.mpr (hw x hx z hzS hp hzc))
    simpa [mul_sub, sum_sub_distrib, ← sum_mul, hc] using main
  · have zero : ∀ x ∈ S, c x = 0 := by
      have nonneg : ∀ x ∈ S, 0 ≤ c x := fun x hx => le_of_not_gt
        (fun h => he ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩)
      exact (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hc
    have q : ∑ x ∈ S, c x*w x = 0 := Finset.sum_eq_zero (fun x hx => by rw [zero x hx,zero_mul])
    rw [q]

/-- Moving a pair of indices inward while preserving their sum increases its weight. -/
def Balanced (a : ℕ → ℚ) : Prop := ∀ i j u v : ℕ, i ≤ u → u ≤ v → v ≤ j →
  i+j=u+v → a i * a j ≤ a u * a v

private theorem ordered_weights {a : ℕ → ℚ} (ha : Balanced a) {r i j u v : ℕ}
    (hr : 0<r) (h : i+j=u+v) (hp : 0 < kernel r i j) (hn : kernel r u v < 0) :
    a u*a v ≤ a i*a j := by
  have kn (x y : ℕ) : kernel r (min x y) (max x y) = kernel r x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, kernel_comm]
  have wn (x y : ℕ) : a (min x y)*a (max x y) = a x*a y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← kn] at hp hn
  rw [← wn u v, ← wn i j]
  by_cases hui : min u v ≤ min i j
  · exact ha _ _ _ _ hui (by omega) (by omega) (by omega)
  · exact False.elim ((not_lt_of_ge (ordered_sign hr (by omega) (by omega) (by omega)
      (by omega) hp : 0 < kernel r (min u v) (max u v)).le) hn)

private theorem central_pair {r i j : ℕ} (h : i+j=r) (hk : kernel r i j ≠ 0) :
    (i=r/2 ∧ j=(r+1)/2) ∨ (j=r/2 ∧ i=(r+1)/2) := by
  by_contra hn
  have z : ∀ u v : ℕ, (¬ (u ≤ r ∧ r ≤ 2*u ∧ v ≤ r ∧ r ≤ 2*v)) →
      T r u * T r v = 0 := by
    intro u v k
    by_cases h₁ : T r u = 0
    · simp [h₁]
    by_cases h₂ : T r v = 0
    · simp [h₂]
    exfalso
    have p := Nat.pos_of_ne_zero h₁
    have q := Nat.pos_of_ne_zero h₂
    exact k ⟨(T_pos.mp p).1,(T_pos.mp p).2,(T_pos.mp q).1,(T_pos.mp q).2⟩
  have z' : ∀ u v : ℕ, u+v=r → (¬ ((u=r/2 ∧ v=(r+1)/2) ∨ (v=r/2 ∧ u=(r+1)/2))) →
      T (r-1) u * T (r+1) v = 0 := by
    intro u v h₁ h₂
    by_cases hz₁ : T (r-1) u = 0
    · simp [hz₁]
    by_cases hz₂ : T (r+1) v = 0
    · simp [hz₂]
    have p := Nat.pos_of_ne_zero hz₁
    have q := Nat.pos_of_ne_zero hz₂
    obtain ⟨_,p'⟩ := T_pos.mp p
    obtain ⟨_,q'⟩ := T_pos.mp q
    omega
  have z₀ := z i j (by omega)
  have z₁ := z' i j h hn
  have z₂ := z' j i (by omega) (by omega)
  have q₀ : (T r i:ℚ)*T r j = 0 := by exact_mod_cast z₀
  have q₁ : (T (r-1) i:ℚ)*T (r+1) j = 0 := by exact_mod_cast z₁
  have q₂ : (T (r-1) j:ℚ)*T (r+1) i = 0 := by exact_mod_cast z₂
  apply hk
  unfold kernel
  linarith

private theorem coeff_bound {r : ℕ} (hr : 0<r) {a : ℕ → ℚ} (ha : Balanced a) (L : ℕ) :
    ((-X : Polynomial ℚ)^r).coeff L * (a (r/2)*a ((r+1)/2)) ≤ (defect r a).coeff L := by
  have main := coeff_defect r L a
  have base := shell_sum (L:=L) hr
  by_cases hL : L = r
  · subst L
    have e : (∑ p ∈ antidiagonal r, kernel r p.1 p.2*(a p.1*a p.2)) =
        (∑ p ∈ antidiagonal r, kernel r p.1 p.2)*(a (r/2)*a ((r+1)/2)) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hp
      change kernel r i j*(a i*a j) = _
      by_cases hz : kernel r i j = 0
      · simp [hz]
      · rcases central_pair (Finset.mem_antidiagonal.mp hp) hz with he|he
        · change i=r/2 ∧ j=(r+1)/2 at he
          rw [he.1,he.2]
        · change j=r/2 ∧ i=(r+1)/2 at he
          rw [he.1,he.2]; ring
    rw [e,base] at main
    linarith
  · have zero : ((-X : Polynomial ℚ)^r).coeff L = 0 := by
      rw [show (-X : Polynomial ℚ) = C (-1:ℚ)*X by simp, mul_pow, ← map_pow,
        coeff_C_mul, coeff_X_pow, if_neg hL, mul_zero]
    rw [zero, mul_zero] at base
    have p := single_crossing (antidiagonal L) (fun p => kernel r p.1 p.2)
      (fun p => a p.1*a p.2) base (by
        rintro ⟨i,j⟩ hij ⟨u,v⟩ huv hp hn
        exact ordered_weights ha hr ((mem_antidiagonal.mp hij).trans (mem_antidiagonal.mp huv).symm) hp hn)
    rw [zero,zero_mul]
    linarith

/-- All antidiagonals improve under balanced weighting, except the central pair
at total index `r` which contributes exactly the signed product on the left. -/
theorem weighted_cassini {r : ℕ} (hr : 0<r) {a : ℕ → ℚ} (ha : Balanced a) :
    (-1:ℚ)^r*(a (r/2)*a ((r+1)/2)) ≤
      (weighted r a).eval 1 ^ 2 - (weighted (r-1) a).eval 1 * (weighted (r+1) a).eval 1 := by
  let w := a (r/2)*a ((r+1)/2)
  let p := defect r a - C w * (-X : Polynomial ℚ)^r
  have hp : 0 ≤ p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_nonneg
    intro L _
    simp only [p, one_pow, mul_one, coeff_sub, coeff_C_mul, sub_nonneg]
    exact (mul_comm _ _).trans_le (coeff_bound hr ha L)
  simp [p, defect, w] at hp
  linarith

private def binom (n s m : ℕ) : ℚ :=
  if m ≤ n then ((n-m).choose s : ℚ) else 0

private theorem binom_nonneg (n s m : ℕ) : 0 ≤ binom n s m := by
  unfold binom; split <;> positivity

private theorem binom_step {n s m : ℕ} (hn : m+1≤n) (hs : s≤n-(m+1)) :
    binom n s (m+1) = binom n s m * (1 - (s:ℚ)/((n:ℚ)-m)) := by
  have h := Nat.choose_mul_succ_eq (n-(m+1)) s
  rw [show n-(m+1)+1=n-m by omega] at h
  have e : ((n-(m+1)).choose s:ℚ) * ((n-m:ℕ):ℚ) =
      ((n-m).choose s:ℚ)*((n-m-s:ℕ):ℚ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : s ≤ n-m), Nat.cast_sub (by omega : m ≤ n)] at e
  have he : (0:ℚ) < (n:ℚ)-m := by exact sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  rw [binom, if_pos hn, binom, if_pos (show m≤n by omega)]
  rw [one_sub_div he.ne', ← mul_div_assoc, eq_div_iff he.ne']
  exact e

private theorem binom_inward (n s i j : ℕ) (hij : i≤j) :
    binom n s i * binom n s (j+1) ≤ binom n s (i+1) * binom n s j := by
  by_cases hj : j+1≤n
  · by_cases hs : s ≤ n-(j+1)
    · rw [binom_step (by omega : i+1≤n) (by omega : s≤n-(i+1)), binom_step hj hs]
      have hi' : (0:ℚ) < (n:ℚ)-i := by exact sub_pos.mpr (by exact_mod_cast (show i<n by omega))
      have hj' : (0:ℚ) < (n:ℚ)-j := by exact sub_pos.mpr (by exact_mod_cast (show j<n by omega))
      have hc : (s:ℚ)/((n:ℚ)-i) ≤ s/((n:ℚ)-j) := by
        apply (div_le_div_iff₀ hi' hj').mpr
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast hij) _) (by positivity)
      have := mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1)
        (mul_nonneg (binom_nonneg n s i) (binom_nonneg n s j))
      linarith only [this]
    · have hz : binom n s (j+1) = 0 := by simp [binom, hj, Nat.choose_eq_zero_of_lt (by omega : n-(j+1)<s)]
      rw [hz,mul_zero]; exact mul_nonneg (binom_nonneg ..) (binom_nonneg ..)
  · rw [show binom n s (j+1)=0 by simp [binom,hj],mul_zero]
    exact mul_nonneg (binom_nonneg ..) (binom_nonneg ..)

private theorem binom_shift (n s i j d : ℕ) (hi : i+d≤j) :
    binom n s i * binom n s (j+d) ≤ binom n s (i+d) * binom n s j := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ binom n s (i+1) * binom n s (j+d) := binom_inward n s i (j+d) (by omega)
      _ ≤ _ := by simpa only [show i+1+d=i+(d+1) by omega] using ih (i+1) (by omega)

private theorem balanced_binom (n s : ℕ) : Balanced (binom n s) := by
  intro i j u v hiu huv hvj hsum
  simpa only [show v+(u-i)=j by omega, show i+(u-i)=u by omega] using
    binom_shift n s i v (u-i) (by omega)

private theorem weighted_eval (n r s : ℕ) (hr : r ≤ n) :
    (weighted r (binom n s)).eval 1 = M n r s := by
  simp only [weighted,eval_finset_sum,eval_monomial,one_pow,mul_one,M,Nat.cast_sum,Nat.cast_mul]
  calc
    _ = ∑ m ∈ range (r+1), (T r m:ℚ)*((n-m).choose s) := by
      apply Finset.sum_congr rfl; intro m hm
      simp [binom, show m ≤ n from (by have := Finset.mem_range.mp hm; omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro m _ hm
      simp [T,show ¬ m≤r from (by simp only [Finset.mem_range] at hm; omega)]

theorem even_bound (n h s : ℕ) (hh : 0<h) (hn : 2*h+1≤n) :
    M n (2*h-1) s * M n (2*h+1) s ≤ M n (2*h) s ^ 2 := by
  have H := weighted_cassini (r:=2*h) (by omega) (balanced_binom n s)
  rw [weighted_eval n (2*h) s (by omega), weighted_eval n (2*h-1) s (by omega),
    weighted_eval n (2*h+1) s hn, pow_mul, neg_one_sq,one_pow,one_mul] at H
  have p := mul_nonneg (binom_nonneg n s (2*h/2)) (binom_nonneg n s ((2*h+1)/2))
  exact_mod_cast (show (M n (2*h-1) s:ℚ)*M n (2*h+1) s ≤ (M n (2*h) s:ℚ)^2 by linarith)

theorem odd_bound (n h s : ℕ) (hh : 0<h) (hn : 2*h≤n) :
    M n (2*h-2) s * M n (2*h) s ≤ M n (2*h-1) s ^ 2 +
      (n-(h-1)).choose s * (n-h).choose s := by
  have H := weighted_cassini (r:=2*h-1) (by omega) (balanced_binom n s)
  rw [weighted_eval n (2*h-1) s (by omega), weighted_eval n (2*h-1-1) s (by omega),
    weighted_eval n (2*h-1+1) s (by omega)] at H
  have sign : (-1:ℚ)^(2*h-1) = -1 := by
    rw [show 2*h-1 = 2*(h-1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [sign,show 2*h-1-1=2*h-2 by omega,show 2*h-1+1=2*h by omega,
    show (2*h-1)/2=h-1 by omega, show 2*h/2=h by omega,binom,if_pos (by omega),
    binom, if_pos (by omega)] at H
  exact_mod_cast (show (M n (2*h-2) s:ℚ)*M n (2*h) s ≤ (M n (2*h-1) s:ℚ)^2 +
      ((n-(h-1)).choose s:ℚ)*(n-h).choose s by linarith)

/-- Keep the square correction in the even case. This form applies when
the binomial degree and tiling length have different shifts. -/
theorem even_square (n h s : ℕ) (hh : 0 < h) (hn : 2*h+1 ≤ n) :
    M n (2*h-1) s * M n (2*h+1) s + (n-h).choose s ^ 2 ≤ M n (2*h) s ^ 2 := by
  have H := weighted_cassini (r := 2*h) (by omega) (balanced_binom n s)
  rw [weighted_eval n (2*h) s (by omega), weighted_eval n (2*h-1) s (by omega),
    weighted_eval n (2*h+1) s hn, pow_mul, neg_one_sq, one_pow, one_mul,
    show 2*h/2 = h by omega, show (2*h+1)/2 = h by omega,
    binom, if_pos (by omega), ← pow_two] at H
  exact_mod_cast (le_sub_iff_add_le'.mp H)

end Patterns.Cassini
