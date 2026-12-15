import Patterns.NestedBase
import Patterns.NestedEval

/-! Reduction of sharp cutoff bounds for nested chains to the
finite inequality at the degree scale. -/

open Filter
noncomputable section
namespace Patterns.Nested.Chain

variable (p : Chain)

theorem plain_degree_gt_one (base u : Bool) (z : ℝ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : 0 < p.count base u 0 z n k) :
    1 < p.gap base u 0 z true n k := by
  have h := (plain_gt_one base k hk).trans (p.plain_strict base u z n k hn hk hs)
  rw [p.gap_degree, cutoff, if_neg (by decide)] at h
  have hq : 0 < ((k : ℝ)+1) / (k+shift base u+1) := by positivity
  have hq' : ((k : ℝ)+1) / (k+shift base u+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) (shift base u))]
  by_contra! he
  exact h.not_ge ((mul_le_of_le_one_right hq.le he).trans hq')

/-- Strict log-concavity after multiplying by (k+shift)! on a tail. -/
def StrictFactorial (base u : Bool) (l : ℕ) (z : ℝ) (K : ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < p.count base u l z n k →
    1 < p.gap base u l z true n k

theorem cutoff_bound_of_strict (base u : Bool) (l : ℕ) (z : ℝ) (K : ℕ)
    (hs : p.StrictFactorial base u l z K) (useDegree : Bool) (n k : ℕ)
    (hn : 1 ≤ n) (hk : K ≤ k) (hp : 0 < p.count base u l z n k) :
    cutoff base u useDegree K < p.gap base u l z useDegree n k := by
  have hq : 0 < cutoff base u useDegree k := by
    unfold cutoff
    split <;> positivity
  rw [gap_degree]
  apply (cutoff_mono base u useDegree K k hk).trans_lt
  exact lt_mul_of_one_lt_right hq (hs n k hn hk hp)

/-- As soon as the finite inequality holds on a tail, the fixed-column
formulas determine the exact infimum at either scale on that tail. -/
theorem cutoff_sInf_of_strict (base u : Bool) (l : ℕ) (z : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hs : p.StrictFactorial base u (l+2) z K) (useDegree : Bool) :
    sInf {x : ℝ | ∃ n k, 1 ≤ n ∧ K ≤ k ∧ 0 < p.count base u (l+2) z n k ∧
      x = p.gap base u (l+2) z useDegree n k} = cutoff base u useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop 1).and (p.eventually_pos base u l z K)).exists
    exact ⟨_, n,K,hn,le_rfl,hp,rfl⟩
  · rintro _ ⟨n,k,hn,hk,hp,rfl⟩
    exact (p.cutoff_bound_of_strict base u _ z K hs useDegree n k hn hk hp).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,_,hp,_,hg⟩ := p.larger_fails base u l z useDegree K hK x hx 1
    exact ⟨_, ⟨n,k,hn,by omega,hp,rfl⟩, hg⟩

theorem strict_requires_length (base u : Bool) (l : ℕ) (hw : ∀ i < l, p.width i = i+1)
    (hs : p.StrictFactorial base u l 1 1) : l=0 ∨ 3 ≤ l := by
  by_contra h
  obtain ⟨n,k,hn,hk,hp,hg⟩ := p.small_failure base u l (by omega) hw
  exact hg.not_ge (hs n k hn hk hp).le

end Patterns.Nested.Chain
