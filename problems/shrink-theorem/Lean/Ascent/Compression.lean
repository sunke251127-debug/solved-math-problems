import Ascent.BlockShapesSlots
import Ascent.Automaton
import Ascent.Padding
import Mathlib.Data.Nat.Choose.Sum

namespace Ascent
namespace Compression

def Stable (f : List Nat → Nat) : Prop :=
  ∀ p a s, f (p ++ a::a::s) = f (p ++ a::s)

theorem choices_stutter (p : List Nat) (a : Nat) (s : List Nat) :
    choices (p ++ a::a::s) = choices (p ++ a::s) := by
  have hc : cap (p ++ a::a::s) = cap (p ++ a::s) := by
    simp only [cap,List.append_eq_nil_iff,List.cons_ne_nil,and_false,if_false]
    rw [BlockInsertion.ascents_at p a (a::s),BlockInsertion.ascents_at p a s]
    simp [risesFrom]
  have hb : blocked (p ++ a::a::s) = blocked (p ++ a::s) := by
    ext x
    rw [mem_blocked,mem_blocked]
    have pair (i j k : Nat) (hij : i < j) (hjk : j < k) :=
      BlockInsertion.compact_sublist_stutter (P := p) (Q := s) (a := a) (pat := [i,j,k])
        (by simp [List.isChain_cons_cons,Nat.ne_of_lt hij,Nat.ne_of_lt hjk])
    constructor <;> rintro ⟨i,j,k,hij,hjk,hw,hx⟩
    · exact ⟨i,j,k,hij,hjk,(pair _ _ _ hij hjk).mp hw,hx⟩
    · exact ⟨i,j,k,hij,hjk,(pair _ _ _ hij hjk).mpr hw,hx⟩
  rw [choices,choices,hc,hb]

def different (f : List Nat → Nat) (p : List Nat) : Nat :=
  ∑ x ∈ (choices p).erase (p.getLastD 0), f (p ++ [x])

theorem Stable.different {f : List Nat → Nat} (hf : Stable f) : Stable (different f) := by
  intro p a s
  have he : (p ++ a::a::s).getLastD 0 = (p ++ a::s).getLastD 0 := by
    simp only [List.getLastD_eq_getLast?,List.getLast?_append]
    cases s <;> rfl
  unfold Ascent.Compression.different
  rw [choices_stutter,he]
  apply Finset.sum_congr rfl
  intro y _
  simpa [List.append_assoc] using hf p a (s++[y])

def total (n : Nat) (f : List Nat → Nat) : Nat := ∑ w ∈ words (n+1), f w
def compact (n : Nat) (f : List Nat → Nat) : Nat :=
  ∑ w ∈ words (n+1), if w.IsChain (· ≠ ·) then f w else 0

private theorem snoc_of_mem {p : List Nat} {n : Nat} (hw : p ∈ words (n+1)) :
    ∃ u a, p = u++[a] := by
  apply (List.eq_nil_or_concat' p).resolve_left
  intro he
  have hl := (mem_words_iff.mp hw).1
  simp [he] at hl

private theorem last_choice {p : List Nat} {n : Nat} (hw : p ∈ words (n+1)) :
    p.getLastD 0 ∈ choices p := by
  obtain ⟨u,a,rfl⟩ := snoc_of_mem hw
  obtain ⟨_,h,v⟩ := mem_words_iff.mp hw
  simp only [show (u++[a]).getLastD 0 = a by simp]
  apply (mem_choices_iff v).mpr
  exact ⟨by simpa [cap] using h.bound_all a (by simp),avoids_repeat v⟩

private theorem total_succ (n : Nat) (f : List Nat → Nat) (hf : Stable f) :
    total (n+1) f = total n f + total n (different f) := by
  rw [total,sum_words_succ]
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.sum_erase_add (choices p) (fun x => f (p++[x])) (last_choice hp)
  obtain ⟨u,a,rfl⟩ := snoc_of_mem hp
  have hrep : f (u++[a,a]) = f (u++[a]) := hf u a []
  rw [different]
  simpa [hrep,Nat.add_comm] using he.symm

private theorem compact_succ (n : Nat) (f : List Nat → Nat) :
    compact (n+1) f = compact n (different f) := by
  rw [compact,sum_words_succ]
  unfold compact
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨u,a,rfl⟩ := snoc_of_mem hp
  let P := u++[a]
  have hl : P.getLastD 0 = a := by simp [P]
  have hc (x : Nat) : (P++[x]).IsChain (· ≠ ·) ↔ P.IsChain (· ≠ ·) ∧ a ≠ x := by
    simp [P]
  change (∑ x ∈ choices P, if (P++[x]).IsChain (· ≠ ·) then f (P++[x]) else 0) =
    if P.IsChain (· ≠ ·) then different f P else 0
  simp only [hc]
  by_cases hP : P.IsChain (· ≠ ·)
  · simp only [hP,true_and,if_true,different,hl]
    have ha : a ∈ choices P := hl ▸ last_choice hp
    have he := Finset.sum_erase_add (choices P) (fun x => if a ≠ x then f (P++[x]) else 0) ha
    rw [← he]
    simp only [ne_self_iff_false,if_false,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro x hx
    simp [(Finset.mem_erase.mp hx).1.symm]
  · simp [hP]

private theorem binomial_next (n : Nat) (f : Nat → Nat) :
    (∑ k ∈ Finset.range (n+2), (n+1).choose k * f k) =
      (∑ k ∈ Finset.range (n+1), n.choose k * f k) +
      (∑ k ∈ Finset.range (n+1), n.choose k * f (k+1)) := by
  have hshift : (∑ i ∈ Finset.range (n+1), n.choose (i+1) * f (i+1)) + f 0 =
      ∑ i ∈ Finset.range (n+1), n.choose i * f i := by
    calc
      _ = ∑ i ∈ Finset.range (n+2), n.choose i * f i := by
        simpa using (Finset.sum_range_succ' (fun i => n.choose i * f i) (n+1)).symm
      _ = _ := by rw [Finset.sum_range_succ]; simp
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.add_mul,Finset.sum_add_distrib,Nat.choose_zero_right,one_mul]
  rw [← hshift]
  ac_rfl

theorem total_binomial (n : Nat) (f : List Nat → Nat) (hf : Stable f) :
    total n f = ∑ k ∈ Finset.range (n+1), n.choose k * compact k f := by
  induction n generalizing f with
  | zero =>
    have hw : words 1 = {[0]} := by decide
    simp [total,compact,hw]
  | succ n ih =>
    rw [total_succ n f hf,ih f hf,ih (different f) hf.different]
    simpa only [compact_succ] using (binomial_next n (fun k => compact k f)).symm

def compressedCount (n : Nat) : Nat :=
  ((words n).filter fun w => w.IsChain (· ≠ ·)).card

/-- Every legal word of length n+1 arises by inflating a compressed legal word.
    The multiplicity of a compressed word of length k+1 is exactly n choose k. -/
theorem count_binomial (n : Nat) :
    A (n+1) = ∑ k ∈ Finset.range (n+1), n.choose k * compressedCount (k+1) := by
  have stable : Stable (fun _ => 1) := fun _ _ _ => rfl
  have h := total_binomial n (fun _ => 1) stable
  have hc (k : Nat) : compact k (fun _ => 1) = compressedCount (k+1) :=
    (Finset.card_filter _ _).symm
  have ht : total n (fun _ => 1) = A (n+1) := by simp [total,A]
  simp only [hc,ht] at h
  exact h

end Compression
end Ascent
