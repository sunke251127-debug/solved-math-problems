import Patterns.ConvBatch
import Patterns.ConvTuples
import Patterns.CutoffOptimal

/-! Independent copies of the Fibonacci statistic. Lower cutoffs in this
file are imposed separately on each word, before the scores are added. -/

noncomputable section
namespace Patterns.Conv

def tupleGap (d : ℕ) (ns : List ℕ) (k : ℕ) : ℝ :=
  gap ((ns.length:ℝ)*d) (tupleRow d ns) k

theorem counts_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 < counts n k ↔ k ≤ (2*n-2)/3 := by
  have he : 0 < wordCount n k ↔ k ≤ (2*n-2)/3 := by
    rw [wordCount_eq_M n k hn, diagonal_pos_iff]
    omega
  unfold counts
  exact_mod_cast he

theorem cutoff_first : cutoffConstant 1 = (8:ℝ)/9 := by
  change 1 - (1:ℕ) / (Nat.fib 4:ℝ)^2 = (8:ℝ)/9
  rw [show Nat.fib 4 = 3 by decide]
  norm_num

theorem cutoff_range (d : ℕ) : 0 ≤ cutoffConstant (d+1) ∧ cutoffConstant (d+1) ≤ 1 := by
  have he := odd_sequence_minimum_on_cutoff oddColumnConstant
    (fun i hi _ => (oddColumnConstant_step i hi).le) 1 le_rfl (firstOddAtLeast (d+1))
    (firstOddAtLeast_pos _ (by omega)) (firstOddAtLeast_odd _)
  change cutoffConstant 1 ≤ cutoffConstant (d+1) at he
  rw [cutoff_first] at he
  exact ⟨le_trans (by norm_num) he, (oddColumnConstant_lt_one _ (firstOddAtLeast_pos _ (by omega))).le⟩

/-- A single retained row, with independent exponential tilt u. -/
theorem controlled_words (d n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    {c : ℝ} (hc : 0 ≤ c) (hmax : c ≤ cutoffConstant (d+1)) :
    Controlled c (trim 0 (counts n) d u) := by
  have hi : IntervalRow (counts n) := by
    intro i j k _ hj _ hk
    exact (counts_pos hn j).mpr (hj.trans ((counts_pos hn k).mp hk))
  apply trim_controlled le_rfl (fun i => Nat.cast_nonneg _) hi hc
    (hmax.trans (cutoff_range d).2) hu
  intro k hk hx
  have h := wordCount_cutoff_bound (d+1) (by omega) n k hn hk ((counts_pos hn k).mp hx)
  simpa only [gap, counts, add_zero, scaledGap] using hmax.trans_lt h

theorem batch_words (d : ℕ) (ns : List ℕ) :
    batch (ns.map (fun n => trim 0 (counts n) d 1)) =
    ⟨(ns.length:ℝ)*d, tupleRow d ns⟩ := by
  induction ns with
  | nil =>
    have he : point = tupleRow d [] := by
      funext i
      simp only [point, tupleRow, tuples]
      split <;> simp
    simp [batch, he]
  | cons n ns ih =>
    rw [List.map_cons, batch, ih, tupleRow_cons]
    simp only [trim, zero_add, one_pow, mul_one, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

theorem tuple_controlled (d : ℕ) {ns : List ℕ} (hn : ∀ n ∈ ns, 1 ≤ n) :
    Controlled (cutoffConstant (d+1)) ⟨(ns.length:ℝ)*d, tupleRow d ns⟩ := by
  rw [← batch_words]
  apply batch_controlled (cutoff_range d).1 (cutoff_range d).2
  intro r hr
  obtain ⟨n, hm, rfl⟩ := List.mem_map.mp hr
  exact controlled_words d n (hn n hm) zero_lt_one (cutoff_range d).1 le_rfl

/-- The scale is the actual total score plus one. The reported index k
counts the excess over the sum of the lower cutoffs. -/
theorem tuple_gap_gt (d : ℕ) {ns : List ℕ} (hn : ∀ n ∈ ns, 1 ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hp : 0 < tuples d ns k) :
    cutoffConstant (d+1) < tupleGap d ns k := by
  have hx : 0 < tupleRow d ns k := by unfold tupleRow; exact_mod_cast hp
  exact (tuple_controlled d hn).strict.gap_gt hk hx

theorem tuple_gap_one (d n k : ℕ) (hk : 1 ≤ k) :
    tupleGap d [n] k = scaledGap n (d+k) := by
  simp only [tupleGap, gap, tupleRow, tuples_one, scaledGap, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_add, show d+(k-1) = d+k-1 by omega,
    show d+(k+1) = d+k+1 by omega]
  ring

private theorem tuple_witness (d : ℕ) {c : ℝ} (hc : cutoffConstant (d+1) < c) :
    ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ 0 < tuples d [n] k ∧ tupleGap d [n] k < c := by
  obtain ⟨n,hn,hi,h⟩ := wordCount_cutoff_larger_constant_fails (d+1) c hc
  let j := firstOddAtLeast (d+1)
  have hj : d+1 ≤ j := le_firstOddAtLeast _
  have he : d+(j-d) = firstOddAtLeast (d+1) := by unfold j at *; omega
  have hk : 1 ≤ j-d := by omega
  refine ⟨n,j-d,hn,hk,?_,?_⟩
  · rw [tuples_one, he]
    simpa [counts] using (counts_pos hn _).mpr hi
  · rwa [tuple_gap_one _ _ _ hk, he]

/-- The optimal constant when the number of words may vary. -/
theorem tuple_gap_sInf (d : ℕ) :
    sInf {x : ℝ | ∃ ns : List ℕ, ∃ k : ℕ, (∀ n ∈ ns, 1 ≤ n) ∧ 1 ≤ k ∧
      0 < tuples d ns k ∧ x = tupleGap d ns k} = cutoffConstant (d+1) := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,hk,hp,_⟩ := tuple_witness d (c := cutoffConstant (d+1)+1) (by linarith)
    exact ⟨_, [n], k, by simpa using hn, hk, hp, rfl⟩
  · rintro _ ⟨ns,k,hn,hk,hp,rfl⟩
    exact (tuple_gap_gt d hn hk hp).le
  · intro c hc
    obtain ⟨n,k,hn,hk,hp,h⟩ := tuple_witness d hc
    exact ⟨_, ⟨[n], k, by simpa using hn, hk, hp, rfl⟩, h⟩

private theorem pad_row (m n : ℕ) :
    tupleRow 0 (List.replicate m 1 ++ [n]) = tupleRow 0 [n] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, tupling_one, ih]

private theorem fixed_witness (m : ℕ) {c : ℝ} (hc : (8:ℝ)/9 < c) :
    ∃ ns : List ℕ, ∃ k : ℕ, ns.length = m+1 ∧ (∀ n ∈ ns, 1 ≤ n) ∧
      1 ≤ k ∧ 0 < tuples 0 ns k ∧ tupleGap 0 ns k < c := by
  rw [← cutoff_first] at hc
  obtain ⟨n,k,hn,hk,hp,h⟩ := tuple_witness 0 hc
  refine ⟨List.replicate m 1 ++ [n], k, by simp, ?_, hk, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with e|e
    · exact le_of_eq (List.eq_of_mem_replicate e).symm
    · simpa only [List.mem_singleton.mp e] using hn
  · have he := congrFun (pad_row m n) k
    unfold tupleRow at he
    exact (Nat.cast_injective (R := ℝ) he).symm ▸ hp
  · simpa only [tupleGap, pad_row, Nat.cast_zero, mul_zero] using h

/-- With no low-score deletion, every prescribed positive number of
independent words has the same sharp constant. -/
theorem fixed_tuple_sInf (m : ℕ) :
    sInf {x : ℝ | ∃ ns : List ℕ, ∃ k : ℕ, ns.length = m+1 ∧ (∀ n ∈ ns, 1 ≤ n) ∧
      1 ≤ k ∧ 0 < tuples 0 ns k ∧ x = tupleGap 0 ns k} = (8:ℝ)/9 := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨ns,k,hm,hn,hk,hp,_⟩ := fixed_witness m (c := 1) (by norm_num)
    exact ⟨_, ns,k,hm,hn,hk,hp,rfl⟩
  · rintro _ ⟨ns,k,_,hn,hk,hp,rfl⟩
    rw [← cutoff_first]
    exact (tuple_gap_gt 0 hn hk hp).le
  · intro c hc
    obtain ⟨ns,k,hm,hn,hk,hp,h⟩ := fixed_witness m hc
    exact ⟨_, ⟨ns,k,hm,hn,hk,hp,rfl⟩, h⟩

end Patterns.Conv
