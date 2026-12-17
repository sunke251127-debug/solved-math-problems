import Patterns.EnvelopeSharp
import Patterns.StripFamily

/-! Exact uniform constants from literal counts, at every positive cutoff.
The shortest pattern parameter and the minimum word length are independent. -/

noncomputable section
open Filter
namespace Patterns.Weighted.Family

variable (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u)
include hP hu

theorem envelope_strict (w : Family) (hl : P ≤ w.a+w.b) (hz : w.z ≤ u)
    (K n k : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) (hk : K ≤ k) (hi : 0 < w.words n k) :
    envelope P hP u hu K < w.gap false n k :=
  (w.envelope_le_column P hP u hu hl hz K k hK hk).trans_lt
    (w.all_column_bound false n k hn (hK.trans hk) hi)

variable (h1 : u ≤ 1)
include h1

private theorem finite_witness (K : ℕ) (hK : 1 ≤ K) (N : ℕ) {x : ℝ}
    (hx : envelope P hP u hu K < x) :
    ∃ (w : Family) (n k : ℕ), P ≤ w.a+w.b ∧ w.z = u ∧ 1 ≤ n ∧ N ≤ n ∧
      K ≤ k ∧ 0 < w.words n k ∧ w.gap false n k < x := by
  obtain ⟨v,k,hl,hz,hk,he⟩ := envelope_fails P hP u hu K hK hx
  let w : Family := ⟨v.base,v.start,v.a,v.b,v.hp,v.z,v.hz,hz.le.trans h1⟩
  obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop (max N 1)).and he).exists
  exact ⟨w,n,k,hl,hz,by omega,by omega,by omega,hi,hg⟩

/-- Both lengths, all four orientations and every activity up to u.
All finite centers are strict, including at the optimal constant. -/
theorem envelope_uniform_iff (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (x : ℝ) :
    (∀ (w : Family) (n k : ℕ), P ≤ w.a+w.b → w.z ≤ u → 1 ≤ n → N ≤ n →
      K ≤ k → 0 < w.words n k → x < w.gap false n k) ↔ x ≤ envelope P hP u hu K := by
  constructor
  · intro h
    by_contra! hx
    obtain ⟨w,n,k,hl,hz,hn,hN,hk,hi,hg⟩ := finite_witness P hP u hu h1 K hK N hx
    exact (h w n k hl hz.le hn hN hk hi).asymm hg
  · intro hx w n k hl hz hn _ hk hi
    exact hx.trans_lt (envelope_strict P hP u hu w hl hz K n k hK hn hk hi)

theorem envelope_words_fixed_sInf (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), P ≤ w.a+w.b ∧ w.z = u ∧
      1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ x = w.gap false n k} =
      envelope P hP u hu K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨w,n,k,hl,hz,hn,hN,hk,hi,_⟩ := finite_witness P hP u hu h1 K hK N (lt_add_one _)
    exact ⟨_,w,n,k,hl,hz,hn,hN,hk,hi,rfl⟩
  · rintro _ ⟨w,n,k,hl,hz,hn,_,hk,hi,rfl⟩
    exact (envelope_strict P hP u hu w hl hz.le K n k hK hn hk hi).le
  · intro x hx
    obtain ⟨w,n,k,hl,hz,hn,hN,hk,hi,hg⟩ := finite_witness P hP u hu h1 K hK N hx
    exact ⟨_,⟨w,n,k,hl,hz,hn,hN,hk,hi,rfl⟩,hg⟩

theorem envelope_words_sInf (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), P ≤ w.a+w.b ∧ w.z ≤ u ∧
      1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ x = w.gap false n k} =
      envelope P hP u hu K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨w,n,k,hl,hz,hn,hN,hk,hi,_⟩ := finite_witness P hP u hu h1 K hK N (lt_add_one _)
    exact ⟨_,w,n,k,hl,hz.le,hn,hN,hk,hi,rfl⟩
  · rintro _ ⟨w,n,k,hl,hz,hn,_,hk,hi,rfl⟩
    exact (envelope_strict P hP u hu w hl hz K n k hK hn hk hi).le
  · intro x hx
    obtain ⟨w,n,k,hl,hz,hn,hN,hk,hi,hg⟩ := finite_witness P hP u hu h1 K hK N hx
    exact ⟨_,⟨w,n,k,hl,hz.le,hn,hN,hk,hi,rfl⟩,hg⟩

end Patterns.Weighted.Family
