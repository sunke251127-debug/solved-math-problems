import Patterns.ParityWords
import Patterns.ParityMono

/-! Public statements use the actual score K. The low index K−1 is
used only to evaluate sharp, worst and the optimal length ratio. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

def gap (u v : Bool) (n m K : ℕ) : ℝ :=
  ((K:ℝ)+1)*(1-pairs u v n m (K-1)*pairs u v n m (K+1)/pairs u v n m K^2)

def bound (u v : Bool) (K : ℕ) := sharp u v (K-1)

def optimalLength (u v : Bool) (K : ℕ) := lengthRatio u v (K-1)

variable {u v : Bool} {n m k K : ℕ}

private theorem gap_step (u v : Bool) (k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    gap u v n m (k+1)=((k:ℝ)+2)*(1-Relative.ratio (twoWords u v n m) k) := by
  rw [gap,pairs_eq _ _ hn hm,Relative.ratio]
  push_cast
  ring

theorem bound_increasing (u v : Bool) (hK : 1 ≤ K) (h : K < k) :
    bound u v K < bound u v k := sharp_strictMono _ _ (by omega : K-1 < k-1)

/-- Both words have last bit 1. For each word choose 10 (true) or 01 (false).
Any supported combined score at or above the cutoff is admitted. -/
theorem cutoff_strict (hn : 1 ≤ n) (hm : 1 ≤ m) (hK : 1 ≤ K) (h : K ≤ k)
    (hc : 0 < pairs u v n m k) : bound u v K < gap u v n m k := by
  obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
  rw [pairs_eq _ _ hn hm] at hc
  rw [gap_step _ _ _ hn hm]
  have he := (tight_iff u v l (worst_pos u v l)).mpr (test_worst u v l) n m hn hm hc
  apply lt_of_le_of_lt ((sharp_strictMono u v).monotone (show K-1 ≤ l by omega))
  exact mul_lt_mul_of_pos_left (by linarith only [he]) (by positivity)

theorem supported (u v : Bool) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ lengthAt (optimalLength u v K) m ∧ 1 ≤ m ∧
      0 < pairs u v (lengthAt (optimalLength u v K) m) m K := by
  have hx : 0 < optimalLength u v K := lengthRatio_pos _ _ _
  filter_upwards [(length_large hx).eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    support_large u v hx K] with m hn hm hc
  exact ⟨hn,hm,by rwa [pairs_eq _ _ hn hm]⟩

theorem cutoff_limit (u v : Bool) (hK : 1 ≤ K) :
    Tendsto (fun m => gap u v (lengthAt (optimalLength u v K) m) m K)
      atTop (𝓝 (bound u v K)) := by
  obtain ⟨k,rfl⟩ : ∃ k, K=k+1 := ⟨K-1,by omega⟩
  have hx := lengthRatio_pos u v k
  have he := ratio_limit u v hx k
  rw [ratio_optimal] at he
  apply (((tendsto_const_nhds (x := (1:ℝ))).sub he).const_mul ((k:ℝ)+2)).congr'
  filter_upwards [supported u v (k+1)] with m hm using
    (gap_step _ _ _ hm.1 hm.2.1).symm

theorem cutoff_sInf (u v : Bool) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n m k, 1 ≤ n ∧ 1 ≤ m ∧ K ≤ k ∧ 0 < pairs u v n m k ∧
      x=gap u v n m k} = bound u v K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨m,hn,hm,hc⟩ := (supported u v K).exists
    exact ⟨_,_,m,K,hn,hm,le_rfl,hc,rfl⟩
  · rintro x ⟨n,m,k,hn,hm,h,hc,rfl⟩
    exact (cutoff_strict hn hm hK h hc).le
  · intro x hx
    obtain ⟨m,⟨hn,hm,hc⟩,hl⟩ := ((supported u v K).and
      ((cutoff_limit u v hK).eventually_lt_const hx)).exists
    exact ⟨_,⟨_,m,K,hn,hm,le_rfl,hc,rfl⟩,hl⟩

end Patterns.Parity
