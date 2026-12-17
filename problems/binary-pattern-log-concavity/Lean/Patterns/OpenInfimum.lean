import Patterns.OpenBand

/-! Positive lower weights may force the lengths of the extra factors
to diverge. The infimum over words still has a closed form. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Switch.Band

variable (q : Band)

private theorem loss_le (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    loss k x ≤ x := by
  have hp (j : ℕ) : 1 ≤ pol x j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 | 1 => simp [pol]
      | j+2 =>
        rw [pol]
        exact (ih (j+1) (by omega)).trans (le_add_of_nonneg_right
          (mul_nonneg hx (pol_pos hx j).le))
  have h1 : x^k ≤ x := by
    rw [show k=k-1+1 by omega,pow_succ]
    exact mul_le_of_le_one_left hx (pow_le_one₀ hx hu)
  unfold loss
  exact (div_le_self (pow_nonneg hx k) (one_le_pow₀ (hp k))).trans h1

theorem pick_approx (k : ℕ) (hk : 1 ≤ k) (he : k%2=0) (x : ℝ) (hx : baseline k < x)
    (P₀ : ℕ) : ∃ (p : ℕ) (h : q.P ≤ p), P₀ ≤ p ∧ (q.pick p h).baseLimit k < x := by
  obtain ⟨a,ha⟩ := exists_nat_gt (baseline k*((k:ℝ)+1)/(x-baseline k))
  let p := a+q.P+P₀
  have h : q.P ≤ p := by unfold p; omega
  have hp : (1:ℝ) ≤ p := by exact_mod_cast q.hp.trans h
  have ha' : baseline k*((k:ℝ)+1)/(x-baseline k) < p :=
    ha.trans_le (by exact_mod_cast (show a ≤ p by unfold p; omega))
  have hp' := zero_lt_one.trans_le hp
  have hu : (q.pick p h).effective ≤ 1/(p:ℝ) := by
    rw [q.pick_value,div_le_div_iff₀ (by positivity) hp']
    nlinarith only [hp,mul_le_mul_of_nonneg_right q.hu hp'.le]
  have hv := (q.pick p h).effective_range
  have hs := (loss_le k hk _ hv.1 hv.2).trans hu
  refine ⟨p,h,by unfold p; omega,?_⟩
  rw [(q.consecutive _ (q.pick_mem p h) k hk he).1, lowerCol]
  have ht := (div_lt_iff₀ (sub_pos.mpr hx)).mp ha'
  have hh : baseline k*((k:ℝ)+1)* (1/(p:ℝ)) < x-baseline k := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hp']
    linarith only [ht]
  linarith only [hh,mul_le_mul_of_nonneg_left hs
    (mul_nonneg (baseline_pos k).le (show 0 ≤ (k:ℝ)+1 by positivity))]

theorem near (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (x : ℝ) (hx : q.best K < x) (N : ℕ) :
    ∃ (w : Family) (n k : ℕ), q.member w ∧ 1 ≤ n ∧ N ≤ n ∧ (k=K ∨ k=K+1) ∧
      0 < w.words n k ∧ w.longStart k ≤ n ∧ w.gap false n k < x := by
  obtain ⟨w,k,hw,hk,h⟩ : ∃ (w : Family) (k : ℕ), q.member w ∧ (k=K ∨ k=K+1) ∧
      w.baseLimit k < x := by
    rcases min_lt_iff.mp hx with hl|hr
    · obtain ⟨p,h,_,ht⟩ := q.pick_approx K hK he x hl 0
      exact ⟨_,K,q.pick_mem p h,Or.inl rfl,ht⟩
    · refine ⟨_,K+1,q.pick_mem q.P le_rfl,Or.inr rfl,?_⟩
      rw [(q.consecutive _ (q.pick_mem q.P le_rfl) K hK he).2,q.pick_value]
      exact hr
  have hv : 0 < mass w.model (k+w.model.rowShift) /
      ((k+w.model.degreeShift).factorial : ℝ) := by
    apply div_pos (mass_pos _ _)
    exact_mod_cast Nat.factorial_pos _
  obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop (N+1+w.longStart k)).and
    (((w.words_leading k).eventually_const_lt hv).and
      ((w.gap_tendsto false k (by omega)).eventually_lt_const h))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨w,n,k,hw,by omega,by omega,hk,(div_pos_iff_of_pos_right (pow_pos hn' _)).mp hi,
    by omega,hg⟩

theorem words_sInf (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), q.member w ∧ 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧
      0 < w.words n k ∧ Window.Box.region w n k ∧ x = w.gap false n k} = q.best K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨w,n,k,hw,hn,hn',hk,hi,hr,_⟩ := q.near K hK he _ (lt_add_one _) N
    exact ⟨_,w,n,k,hw,hn,hn',by omega,hi,Or.inr (Or.inr hr),rfl⟩
  · rintro x ⟨w,n,k,hw,hn,_,hk,hi,hr,rfl⟩
    exact (q.strict K hK he w hw n k hn hk hi hr).le
  · intro x hx
    obtain ⟨w,n,k,hw,hn,hn',hk,hi,hr,hg⟩ := q.near K hK he x hx N
    exact ⟨_,⟨w,n,k,hw,hn,hn',by omega,hi,Or.inr (Or.inr hr),rfl⟩,hg⟩

end Patterns.Weighted.Switch.Band
