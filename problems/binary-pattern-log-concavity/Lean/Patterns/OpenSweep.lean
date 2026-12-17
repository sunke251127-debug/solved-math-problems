import Patterns.OpenCounts

/-! Compare one proposed parameter with every extra length, including
lengths beyond the end of the word. -/

namespace Patterns.Weighted.LongRow

def beats (n q p : ℕ) : Bool :=
  decide (p=q) ||
    decide (oneCount n p * threeCount n p * twoCount n q ^ 2 <
      oneCount n q * threeCount n q * twoCount n p ^ 2)

def sweep (n q : ℕ) : ℕ → ℕ → Bool
  | 0, a => beats n q a
  | d+1, a => sweep n q d a && sweep n q d (a+2^d)

private theorem sweep_true (n q d a p : ℕ) (h : sweep n q d a = true)
    (ha : a ≤ p) (hp : p < a+2^d) : beats n q p = true := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at hp
    rwa [show p=a by omega]
  | succ d ih =>
    rw [sweep,Bool.and_eq_true] at h
    rw [pow_succ] at hp
    by_cases ht : p < a+2^d
    · exact ih a h.1 ha ht
    · exact ih _ h.2 (by omega) (by omega)

private theorem beats_all (n q p d : ℕ) (hn : 2 ≤ n) (hq : q < n)
    (hd : n < 2+2^d) (h : sweep n q d 2 = true) (hp : 2 ≤ p) :
    beats n q p = true := by
  by_cases ht : p ≤ n
  · exact sweep_true _ _ _ _ _ h hp (by omega)
  · have hh := sweep_true _ _ _ _ _ h hn hd
    simp only [beats,decide_eq_true_eq,Bool.or_eq_true,oneCount,twoCount,threeCount,
      Nat.sub_eq_zero_of_le (by omega : n ≤ p),Nat.sub_eq_zero_of_le (by omega : n ≤ p*2),
      Nat.sub_eq_zero_of_le (by omega : n ≤ p*3),Nat.sub_self,
      Nat.sub_eq_zero_of_le (by omega : n ≤ n*2),Nat.sub_eq_zero_of_le (by omega : n ≤ n*3),
      show n ≠ q by omega, show p ≠ q by omega] at hh ⊢
    exact hh

theorem sweep_strict (n q d : ℕ) (hn : 5 ≤ n) (hq : q < n)
    (hd : n < 2+2^d) (h : sweep n q d 2 = true)
    (v w : Family) (hv : v.a+v.b=q) (hv' : 2 ≤ q)
    (hp : 2 ≤ w.a+w.b) (hneq : w.a+w.b ≠ q)
    (vb : v.base=true) (vs : v.start=true) (vz : v.z=1)
    (wb : w.base=true) (ws : w.start=true) (wz : w.z=1) :
    v.gap false n 2 < w.gap false n 2 := by
  have hi := beats_all n q (w.a+w.b) d (by omega) hq hd h hp
  simp only [beats,Bool.or_eq_true,decide_eq_true_eq,hneq,false_or] at hi
  obtain ⟨va,vc,vd⟩ := first_three v n (by omega) vb vs vz
  obtain ⟨wa,wc,wd⟩ := first_three w n (by omega) wb ws wz
  have h1 : 0 < v.words n 2 := (words_support v (by omega) n 2 (by omega)).2.mpr (by split <;> omega)
  have h2 : 0 < w.words n 2 := (words_support w hp n 2 (by omega)).2.mpr (by split <;> omega)
  simp only [Family.gap,Bool.false_eq_true,if_false]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ (sq_pos_of_pos h2) (sq_pos_of_pos h1),show 2-1=1 by rfl,
    show 2+1=3 by rfl,va,vc,vd,wa,wc,wd,hv]
  exact_mod_cast hi

end Patterns.Weighted.LongRow
