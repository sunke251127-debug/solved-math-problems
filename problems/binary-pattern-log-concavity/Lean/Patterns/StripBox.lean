import Patterns.StripFamily
import Patterns.WindowAll
import Patterns.OpenInfimum

/-! Parameter infima with every finite word length allowed, including
open-ended length bands where no fixed pair realizes the column infimum. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box)

theorem all_strict (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (w : Family) (hw : q.accepts w)
    (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hi : 0 < w.words n k) :
    q.best useDegree K < w.gap useDegree n k :=
  (q.open_le useDegree K hK w hw).trans_lt (w.all_cutoff_bound useDegree K hK n k hn hk hi)

theorem all_sInf (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), q.accepts w ∧ 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧
      0 < w.words n k ∧ x = w.gap useDegree n k} = q.best useDegree K := by
  obtain ⟨w,k,_,hw,hk,h⟩ := q.witness useDegree K hK
  have hw' := q.accepts_of_contains _ hw
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,hn',_,hi,_⟩ := h _ (lt_add_one _) N
    exact ⟨_,w,n,k,hw',hn,hn',by omega,hi,rfl⟩
  · rintro x ⟨v,n,j,hv,hn,_,hj,hi,rfl⟩
    exact (q.all_strict useDegree K hK v hv n j hn hj hi).le
  · intro x hx
    obtain ⟨n,hn,hn',_,hi,hg⟩ := h x hx N
    exact ⟨_,⟨w,n,k,hw',hn,hn',by omega,hi,rfl⟩,hg⟩

end Patterns.Weighted.Window.Box

namespace Patterns.Weighted.Window

theorem allFrom_full_sInf (b s : Bool) (p : ℕ) (hp : 1 ≤ p)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), (w.base=b ∧ w.start=s ∧ p ≤ w.a+w.b) ∧
      1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ x = w.gap useDegree n k} =
      classConstant b s p hp useDegree K := by
  simpa only [allFrom_iff, Nat.zero_le, true_and] using
    (allFrom b s p hp).all_sInf useDegree K hK 0

end Patterns.Weighted.Window

namespace Patterns.Weighted.Switch.Band

variable (q : Band)

theorem all_strict (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (w : Family) (hw : q.member w)
    (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hi : 0 < w.words n k) :
    q.best K < w.gap false n k :=
  (q.best_le w hw K hK he).trans_lt (w.all_cutoff_bound false K hK n k hn hk hi)

theorem all_sInf (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), q.member w ∧ 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧
      0 < w.words n k ∧ x = w.gap false n k} = q.best K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨w,n,k,hw,hn,hn',hk,hi,_,_⟩ := q.near K hK he _ (lt_add_one _) N
    exact ⟨_,w,n,k,hw,hn,hn',by omega,hi,rfl⟩
  · rintro x ⟨w,n,k,hw,hn,_,hk,hi,rfl⟩
    exact (q.all_strict K hK he w hw n k hn hk hi).le
  · intro x hx
    obtain ⟨w,n,k,hw,hn,hn',hk,hi,_,hg⟩ := q.near K hK he x hx N
    exact ⟨_,⟨w,n,k,hw,hn,hn',by omega,hi,rfl⟩,hg⟩

end Patterns.Weighted.Switch.Band
