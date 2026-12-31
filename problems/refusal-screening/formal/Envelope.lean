import Triple
/-!
Finite arithmetic of the two-failure round envelope.
Label i by the number of conditional probes it can require, from 0 to b-1.
R contains the labels not resolved before the current batch. Label 0 accounts
for the final independent test. In the lower example, an indicator c in R
can fail on the current transcript, at total cost at least b - |Q| + c.
All indicators deferred to the last batch cost at least their total labels
on top of the b baseline tests. These operational implications are in the paper.
-/
namespace Screening.Envelope
open Finset
variable {b t a u : ℕ} {R : Finset ℕ}

inductive Layout (t : ℕ) : ℕ → Finset ℕ → Prop where
  | last {R} : 0 ∈ R → (∑ c ∈ R, c) ≤ t → Layout t 0 R
  | step {R Q a} : 0 ∈ R → Q ⊆ R → (∀ c ∈ R, c ≤ Q.card+t) →
      Layout t a Q → Layout t (a+1) R

theorem small (R : Finset ℕ) (k : ℕ) (h : ∀ c ∈ R, c ≤ k) :
    R.card ≤ k+1 := by
  have sub : R ⊆ Finset.range (k+1) :=
    fun c hc => mem_range.mpr (Nat.lt_succ_of_le (h c hc))
  simpa using card_le_card sub

theorem mass (R : Finset ℕ) : R.card.choose 2 ≤ ∑ c ∈ R, c := by
  induction R using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let x := S.max' h
    have hx : x ∈ S := S.max'_mem h
    have bound := small S x (fun _ ha => le_max' _ _ ha)
    have less := ih (S.erase x) (erase_ssubset hx)
    have card : S.card = (S.erase x).card+1 := (card_erase_add_one hx).symm
    rw [← add_sum_erase S (fun i => i) hx,card,Nat.choose_succ_succ,Nat.choose_one_right]
    norm_num only [show Nat.succ 1 = 2 from rfl]
    omega

theorem exactMass (n : ℕ) : (∑ c ∈ Finset.range n, c) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right]
    norm_num only [show Nat.succ 1 = 2 from rfl]
    omega

theorem lower (x : Layout t a R) :
    ∃ u, 1 ≤ u ∧ u.choose 2 ≤ t ∧ R.card ≤ a*(t+1)+u := by
  induction x with
  | @last S ne hs =>
    exact ⟨S.card,card_pos.mpr ⟨_,ne⟩,(mass S).trans hs,by simp⟩
  | @step S Q a ne sub bound h ih =>
    obtain ⟨u,hu,fit,size⟩ := ih
    refine ⟨u,hu,fit,?_⟩
    have := small S _ bound
    rw [Nat.succ_mul]
    omega

theorem upper (pos : 1 ≤ b) (hu : 1 ≤ u) (fit : u.choose 2 ≤ t)
    (size : b ≤ a*(t+1)+u) : Layout t a (range b) := by
  induction a generalizing b with
  | zero =>
    simp at size
    refine .last (mem_range.mpr pos) ?_
    rw [exactMass]
    exact (Nat.choose_le_choose 2 size).trans fit
  | succ a ih =>
    rw [Nat.succ_mul] at size
    let m := max 1 (b-(t+1))
    have sub : m ≤ b := by unfold m; omega
    have le : m ≤ a*(t+1)+u := by unfold m; omega
    apply Layout.step (Q:=range m) (mem_range.mpr pos) (Finset.range_mono sub)
    · intro c hc
      rw [card_range]
      have := mem_range.mp hc
      unfold m
      omega
    · exact ih (by unfold m; omega) le

theorem threshold (pos : 1 ≤ b) :
    Layout t a (range b) ↔ ∃ u, 1 ≤ u ∧ u.choose 2 ≤ t ∧ b ≤ a*(t+1)+u := by
  constructor
  · intro q; simpa using lower q
  · rintro ⟨u,hu,fit,size⟩
    exact upper pos hu fit size

theorem zeroExtra (pos : 1 ≤ b) : Layout 0 a (range b) ↔ b ≤ a+1 := by
  rw [threshold pos]
  constructor
  · rintro ⟨u,_,h,k⟩
    have h1 : u<2 := by
      by_contra! big
      have z := Nat.choose_le_choose 2 big
      rw [Nat.choose_self] at z
      omega
    simp at k
    omega
  · exact fun h => ⟨1,le_rfl,by simp,by simpa using h⟩

end Screening.Envelope
