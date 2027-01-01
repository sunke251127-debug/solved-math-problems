import TreeSchedule

namespace Screening.TreeTests
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J W : Finset ι}
  {z t : State ι} {w j : ℕ}

theorem later_identity (h : agrees (probes J) z t)
    (u : agrees (later J W (word (probes J) z)) z t) : z=t := by
  have e : z.1=t.1 := by
    funext i
    have d : hit (probe i) z ↔ hit (probe i) t := by
      by_cases g : i ∈ J
      · exact h _ (mem_image.mpr ⟨i,g,rfl⟩)
      exact u _ (mem_union_left _ (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,g⟩,rfl⟩))
    rw [probe_answer,probe_answer] at d
    exact Bool.eq_iff_iff.mpr d
  let R := (univ \ J) \ W
  let f : R → Bool := fun i => z.1 i.val
  let x := patch R (readFirst J (word (probes J) z)) f
  have a : ∀ i ∉ W, z.1 i=x i := by
    intro i hi
    by_cases r : i ∈ R
    · simp [x,patch,r,f]
    have g : i ∈ J := Classical.byContradiction fun n =>
      r (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ i,n⟩,hi⟩)
    unfold x patch
    rw [dif_neg r,readFirst_data J z g]
  have v : hit (gate W x) z ↔ hit (gate W x) t :=
    u _ (mem_union_right _ (mem_image.mpr ⟨f,mem_univ _,rfl⟩))
  rw [gate_answer,gate_answer,← e,and_iff_left a,and_iff_left a] at v
  exact Prod.ext e (Bool.eq_iff_iff.mpr v)

theorem schedule (J : Finset ι) (w : ℕ) :
    ∃ B, two (probes J) B (2*Fintype.card ι+2+w)
       (Fintype.card ι+2^(Fintype.card ι-w-J.card)) := by
  obtain ⟨W,s,r⟩ := exists_subset_card_eq
    (min_le_right w (univ \ J).card)
  have g : (univ \ J).card=Fintype.card ι-J.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have h : W.card ≤ w := r.le.trans (min_le_left _ _)
  refine ⟨later J W,probes_valid _ _,?_,fun _ _ => later_identity⟩
  intro p
  refine ⟨later_cost p h,?_⟩
  rw [show Fintype.card ι-w-J.card = Fintype.card ι-J.card-W.card by omega]
  exact later_size p s

theorem batch_exact (hj : j ≤ Fintype.card ι) (w : ℕ) :
    let b := 2*Fintype.card ι+2+w
    let q := Fintype.card ι+2^(Fintype.card ι-w-j)
    (∃ A : Finset (Test ι), ∃ B : (A → Bool) → Finset (Test ι), A.card=j ∧ two A B b q) ∧
    ∀ {A : Finset (Test ι)} {B : (A → Bool) → Finset (Test ι)} {r : ℕ},
      A.card ≤ j → two A B b r → q ≤ r := by
  dsimp only
  constructor
  · obtain ⟨J,_,g⟩ := exists_subset_card_eq (s:=(univ : Finset ι))
      (by rwa [card_univ] : j ≤ (univ : Finset ι).card)
    obtain ⟨B,d⟩ := schedule J w
    rw [g] at d
    exact ⟨_,B,(probes_size J).trans g,d⟩
  intro A B r h p
  exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : Fintype.card ι-w-j ≤ Fintype.card ι-w-A.card)) _).trans (batch_lower p)

end Screening.TreeTests
