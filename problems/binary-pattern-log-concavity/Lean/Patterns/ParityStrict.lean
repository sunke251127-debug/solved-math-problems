import Patterns.ParityBase

/-! A strictness principle for finite inputs in an infinite-reference
bound. Change one coordinate that contributes to a neighbor but cannot
contribute to the center. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

/-- Positive initial support, with strict internal inequalities. -/
structure Strong (m : ℕ) (a : Coeffs) : Prop extends Base m a where
  bend : ∀ i, i+1 ≤ m → a i*a (i+2)<a (i+1)^2

variable {m n i : ℕ} {a b : Coeffs}

theorem Strong.logRow (ha : Strong m a) : LogRow a := by
  refine ⟨ha.toBase.nn,?_,?_⟩
  · intro i j k _ hj _ hk
    exact ha.pos j (hj.trans (le_of_not_gt fun h => (ha.off k h).not_gt hk))
  · intro i
    rcases le_or_gt (i+1) m with h|h
    · exact (ha.bend i h).le
    · rw [ha.off _ (by omega : m < i+2),mul_zero]
      exact sq_nonneg _

theorem Strong.change (ha : Strong m a) (hi : i ≤ m+1) :
    ∃ t : ℝ, 0 < t ∧ LogRow (bump a i t) := by
  have hc (j : ℕ) : Continuous fun t => bump a i t j := by
    by_cases h : j=i
    · simp only [bump,if_pos h]
      exact continuous_const.add continuous_id
    · simp only [bump,if_neg h]
      exact continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ range m,
      bump a i t j * bump a i t (j+2) < bump a i t (j+1)^2 := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hz (l : ℕ) : bump a i 0 l=a l := by simp [bump]
    exact ((hc j).mul (hc (j+2))).continuousAt.eventually_lt ((hc (j+1)).pow _).continuousAt
      (by simpa only [Pi.mul_apply,hz] using ha.bend j (mem_range.mp hj))
  obtain ⟨t,ht,hb⟩ := (eventually_mem_nhdsWithin.and
    (he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  change 0 < t at ht
  have hf : Base (max m i) (bump a i t) := by
    constructor
    · intro j hj
      by_cases h : j=i
      · rw [bump,if_pos h]
        exact add_pos_of_nonneg_of_pos (ha.toBase.nn _) ht
      · rw [bump,if_neg h]
        exact ha.pos _ (by omega)
    · intro j hj
      rw [bump,if_neg (by omega : j ≠ i),ha.off _ (by omega)]
  refine ⟨t,ht,hf.nn,?_,?_⟩
  · intro u v w _ hv _ hw
    exact hf.pos _ (hv.trans (le_of_not_gt fun h => (hf.off _ h).not_gt hw))
  · intro j
    rcases lt_or_ge j m with h|h
    · exact (hb j (mem_range.mpr h)).le
    · rw [hf.off _ (by omega : max m i < j+2),mul_zero]
      exact sq_nonneg _

def falling (u : Bool) (n i : ℕ) : ℝ := n.descFactorial (deg u i)

def cap (u : Bool) (n : ℕ) := (n-u.toNat)/2

theorem falling_pos {u : Bool} {k : ℕ} (hn : 1 ≤ n) :
    0 < falling u n k ↔ k ≤ cap u n := by
  rw [falling,Nat.cast_pos,Nat.descFactorial_pos]
  cases u <;> simp [deg,cap] <;> omega

theorem falling_step (u : Bool) (n i : ℕ) :
    falling u n (i+1) = (((n-(deg u i+1):ℕ):ℝ)*(n-deg u i:ℕ))*falling u n i := by
  unfold falling
  rw [show deg u (i+1)=deg u i+1+1 by unfold deg; omega,Nat.descFactorial_succ,
    Nat.descFactorial_succ]
  push_cast
  ring

theorem strong_falling (u : Bool) (hn : 1 ≤ n) : Strong (cap u n) (falling u n) := by
  have hp (i : ℕ) := falling_pos (k := i) (u := u) hn
  have ho (i : ℕ) (hi : cap u n < i) : falling u n i=0 := by
    apply le_antisymm (le_of_not_gt (mt (hp i).mp hi.not_ge))
    unfold falling
    positivity
  refine ⟨⟨fun i hi => (hp i).mpr hi,ho⟩,?_⟩
  intro i hi
  have h := (hp _).mpr hi
  have hu := (hp i).mpr (by omega)
  have hx : deg u (i+1) ≤ n := by
    rw [falling,Nat.cast_pos,Nat.descFactorial_pos] at h
    exact h
  have hd : deg u (i+1)=deg u i+2 := by unfold deg; omega
  have ht : (n-(deg u (i+1)+1))*(n-deg u (i+1)) < (n-(deg u i+1))*(n-deg u i) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : n-(deg u (i+1)+1) ≤ n-(deg u i+1)))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have he := mul_lt_mul_of_pos_right (show (((n-(deg u (i+1)+1):ℕ):ℝ)*(n-deg u (i+1):ℕ)) <
      (((n-(deg u i+1):ℕ):ℝ)*(n-deg u i:ℕ)) by exact_mod_cast ht) (mul_pos hu h)
  rw [falling_step u n (i+1)]
  linarith only [he,congrArg (fun x => x*falling u n (i+1)) (falling_step u n i)]

theorem weighted_word (u : Bool) (n : ℕ) :
    mass u * falling u n = oneWord u n := by
  funext k
  have hp : 0 < ((deg u k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Pi.mul_apply,mass,falling,oneWord,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem word_product (u v : Bool) (n m : ℕ) :
    mix (mass u) (mass v) (falling u n) (falling v m) = twoWords u v n m := by
  rw [Relative.mix,weighted_word,weighted_word]
  rfl

end Patterns.Parity
