import Game
/-!
Every accepting play beginning at i must use the entire block of i. The
adversary replies no on the last distinct person of a block. A free positive
offer changes the prefix irreversibly, so it is not a harmless test.
-/
namespace Screening
variable {V : Type} [DecidableEq V]
variable {G : Goal V} {S : World V} {p : List V} {r t b : ℕ}

structure Blocks (G : Goal V) (t : ℕ) where
  part : V → Finset V
  self : ∀ i, i ∈ part i
  same : ∀ i j, j ∈ part i → part j = part i
  size : ∀ i, (part i).card = t+1
  start : ∀ F, ¬ G F []
  forced : ∀ F i u, G F (i::u) → ∀ j ∈ part i, j ∉ F

def Hist (r : ℕ) (R Y : Finset V) : World V :=
  fun F => R ⊆ F ∧ (∀ i ∈ Y, i ∉ F) ∧ F.card ≤ r

structure Inv (C : Blocks G t) (r : ℕ) (R Y : Finset V) : Prop where
  bound : R.card ≤ r
  disj : ∀ i ∈ Y, i ∉ R
  noFull : ∀ i, ¬ C.part i ⊆ Y
  charged : ∀ i ∈ R, (C.part i).erase i ⊆ Y

variable {C : Blocks G t} {R Y : Finset V}

theorem Inv.count (a : Inv C r R Y) : R.card * t ≤ Y.card := by
  let A := fun i => (C.part i).erase i
  have pair : (R : Set V).PairwiseDisjoint A := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro k hk hkj
    have e : C.part i = C.part j :=
      (C.same i k (Finset.mem_erase.mp hk).2).symm.trans (C.same j k (Finset.mem_erase.mp hkj).2)
    have hm : j ∈ (C.part i).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, by rw [e]; exact C.self j⟩
    exact a.disj j (a.charged i hi hm) hj
  have sub : R.biUnion A ⊆ Y := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact a.charged i hi hv
  have size : ∀ i, (A i).card = t := by
    intro i
    simp [A,Finset.card_erase_of_mem (C.self i),C.size]
  have h := Finset.card_le_card sub
  rw [Finset.card_biUnion pair] at h
  simpa [size] using h

theorem Inv.neg (a : Inv C r R Y) (hr : R.card < r)
    (i : V) (h : (C.part i).erase i ⊆ Y) : Inv C r (insert i R) Y := by
  refine ⟨?_,?_,a.noFull,?_⟩
  · have := Finset.card_insert_le i R
    omega
  · intro j hj hn
    rcases Finset.mem_insert.mp hn with eq|mem
    · subst j
      apply a.noFull i
      intro k hk
      by_cases he : k = i
      · rwa [he]
      · exact h (Finset.mem_erase.mpr ⟨he,hk⟩)
    · exact a.disj j hj mem
  · intro j hj
    rcases Finset.mem_insert.mp hj with e|m
    · rwa [e]
    · exact a.charged j m

theorem Inv.pos (a : Inv C r R Y) (i : V)
    (h : ¬ (C.part i).erase i ⊆ Y) : Inv C r R (insert i Y) := by
  refine ⟨a.bound,?_,?_,fun j hj => (a.charged j hj).trans (Finset.subset_insert _ _)⟩
  · intro j hj hjr
    rcases Finset.mem_insert.mp hj with e|m
    · subst j; exact h (a.charged i hjr)
    · exact a.disj j m hjr
  · intro j sub
    by_cases hi : i ∈ C.part j
    · apply h
      intro k hk
      obtain ⟨hki,hm⟩ := Finset.mem_erase.mp hk
      rw [C.same j i hi] at hm
      exact (Finset.mem_insert.mp (sub hm)).resolve_left hki
    · apply a.noFull j
      intro k hk
      exact (Finset.mem_insert.mp (sub hk)).resolve_left (by rintro rfl; contradiction)

theorem Inv.onsite (a : Inv C r R Y) (hr : R.card < r) (hs : Sub (Hist r R Y) S)
    (i : V) (w : Win G (Yes S i) [i] b) : (C.part i).erase i ⊆ Y := by
  intro j hj
  by_contra hy
  have hi : i ∉ R := fun h => hy (a.charged i h hj)
  have hb := Finset.card_insert_le j R
  have f : Hist r R Y (insert j R) := by
    refine ⟨Finset.subset_insert _ _,?_,by omega⟩
    intro x hx h
    rcases Finset.mem_insert.mp h with e|m
    · subst x; contradiction
    · exact a.disj x hx m
  obtain ⟨u,hu⟩ := w.continuation (insert j R)
    ⟨hs _ f,by simp [Ne.symm (Finset.mem_erase.mp hj).1,hi]⟩
  exact C.forced _ i u hu j (Finset.mem_erase.mp hj).2 (Finset.mem_insert_self _ _)

theorem negSub (hs : Sub (Hist r R Y) S) (i : V) :
    Sub (Hist r (insert i R) Y) (No S i) := by
  intro F hf
  exact ⟨hs F ⟨(Finset.subset_insert _ _).trans hf.1,hf.2⟩,hf.1 (Finset.mem_insert_self _ _)⟩

theorem posSub (hs : Sub (Hist r R Y) S) (i : V) :
    Sub (Hist r R (insert i Y)) (Yes S i) := by
  intro F hf
  exact ⟨hs F ⟨hf.1,fun j hj => hf.2.1 j (Finset.mem_insert_of_mem hj),hf.2.2⟩,
    hf.2.1 i (Finset.mem_insert_self _ _)⟩

theorem lowerStep (C : Blocks G t) (r : ℕ) (w : Win G S p b) :
    p = [] → ∀ R Y, Inv C r R Y → Sub (Hist r R Y) S → r*t ≤ b + Y.card := by
  induction w with
  | finish h =>
      rintro rfl R Y a hs
      exact (C.start R (h R (hs R ⟨Finset.Subset.refl _,a.disj,a.bound⟩))).elim
  | pay i _ _ iy ino =>
      rintro rfl R Y a hs
      rcases a.bound.eq_or_lt with eq|lt
      · have h := a.count; rw [eq] at h; omega
      by_cases last : (C.part i).erase i ⊆ Y
      · have h := ino rfl _ _ (a.neg lt i last) (negSub hs i)
        omega
      · have h := iy rfl _ _ (a.pos i last) (posSub hs i)
        have := Finset.card_insert_le i Y
        omega
  | offer i hy _ _ ino =>
      rintro rfl R Y a hs
      rcases a.bound.eq_or_lt with eq|lt
      · have h := a.count; rw [eq] at h; omega
      exact ino rfl _ _ (a.neg lt i (a.onsite lt hs i hy)) (negSub hs i)

theorem adaptiveLower (C : Blocks G t) (w : Win G (Budget V r) [] b) :
    r*t ≤ b := by
  have a : Inv C r ∅ ∅ := by
    refine ⟨by simp,by simp,?_,by simp⟩
    intro i bad
    simpa using bad (C.self i)
  simpa using lowerStep C r w rfl ∅ ∅ a (fun _ h => h.2.2)
end Screening
