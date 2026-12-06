import Ascent.StructureRelabel

namespace Ascent

/-- A block whose letters are already below the bound spends no further allowance. -/
private theorem withinBound_low_append (w t : List Nat) (a u : Nat)
    (hw : ∀ x ∈ w, x ≤ u) :
    WithinBound a u (w ++ t) ↔ WithinBound (w.getLastD a) (u+risesFrom a w) t := by
  induction w generalizing a u with
  | nil => simp [risesFrom]
  | cons c w ih =>
    let inc := if a < c then 1 else 0
    have hc := hw c (by simp)
    have ht : ∀ x ∈ w, x ≤ u+inc := fun x h => by
      have := hw x (List.mem_cons_of_mem c h)
      omega
    have hl : (c::w).getLastD a = w.getLastD c := by cases w <;> rfl
    rw [List.cons_append, WithinBound, and_iff_right hc, hl]
    simpa [risesFrom, inc, Nat.add_assoc] using ih c (u+inc) ht

/-- The fresh values at the next record in the canonical alphabet. -/
def nextAlphabet (b j : Nat) (w : List Nat) : Finset Nat :=
  Finset.range (b+j) \ (b::w).toFinset

theorem nextAlphabet_card {b j : Nat} {w : List Nat} (hj : 0 < j)
    (hw : ∀ x ∈ w, x ≤ b) :
    (nextAlphabet b j w).card = b - (w.toFinset.erase b).card + (j-1) := by
  have hmax : ∀ x ∈ b::w, x ≤ b := fun x hx => by
    rcases List.mem_cons.mp hx with he | he
    · omega
    · exact hw x he
  have hsub : (b::w).toFinset ⊆ Finset.range (b+j) := by
    intro x hx
    have := hmax x (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (by omega)
  have herase : ((b::w).toFinset.erase b) = w.toFinset.erase b := by simp
  have hc := Finset.card_erase_add_one (s := (b::w).toFinset) (a := b) (by simp)
  rw [herase] at hc
  have hd : (w.toFinset.erase b).card ≤ b := by
    have hsub' : w.toFinset.erase b ⊆ Finset.range b := by
      intro x hx
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      have := hw x (List.mem_toFinset.mp hm)
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card hsub'
  rw [nextAlphabet, Finset.card_sdiff_of_subset hsub, Finset.card_range]
  omega

/-- A block followed by a strict record has exactly the continuation language predicted by
    the two-parameter transition, for arbitrary choices of the actual block and suffix. -/
theorem canonical_block_step_iff {b e j : Nat} {w s : List Nat}
    (hj : 0 < j) (hw : ∀ x ∈ w, x ≤ b) :
    let k := ascents (b::w)
    let S := nextAlphabet b j w
    CanonicalSuffix b e (w ++ (b+j)::s) ↔
      AvoidsABA (b::w) ∧ j ≤ e+k ∧
        ∃! v : List Nat, CanonicalSuffix S.card (e+k+1-j) v ∧ v.map (recordLabel S (b+j)) = s := by
  let k := ascents (b::w)
  let S := nextAlphabet b j w
  change _ ↔ AvoidsABA (b::w) ∧ j ≤ e+k ∧ ∃! v, CanonicalSuffix S.card (e+k+1-j) v ∧
    v.map (recordLabel S (b+j)) = s
  have hold : ∀ x ∈ b::w, x ≤ b := fun x hx => by
    rcases List.mem_cons.mp hx with he | he
    · omega
    · exact hw x he
  have hrec : ∀ x ∈ b::w, x < b+j := fun x hx => by have := hold x hx; omega
  have hsmall : ∀ x ∈ S, x < b+j := fun _ hx => Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
  have hmono := recordLabel_strictMono hsmall
  have hr (x : Nat) : x ∈ Set.range (recordLabel S (b+j)) ↔ x ∉ b::w := by
    rw [recordLabel_range]
    constructor
    · rintro (hx | hx)
      · exact fun h => (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
      · exact fun h => (Nat.not_lt.mpr hx) (hrec x h)
    · intro h
      by_cases hlt : x < b+j
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt,by simpa using h⟩)
      · exact Or.inr (by omega)
  have hrecord : recordLabel S (b+j) S.card = b+j := by simpa using recordLabel_high S (b+j) 0
  have canonical (v : List Nat) :
      CanonicalSuffix S.card (e+k+1-j) v ↔
        AvoidsABA ((b+j) :: v.map (recordLabel S (b+j))) ∧
        WithinBound (b+j) (b+j+(e+k+1-j)) (v.map (recordLabel S (b+j))) := by
    have hA := avoidsABA_map_iff hmono (S.card::v)
    have hB := withinBound_recordLabel hsmall v S.card (e+k+1-j)
    simp only [List.map_cons, hrecord] at hA hB
    exact and_congr hA.symm hB.symm
  have bound : WithinBound b (b+e) (w ++ (b+j)::s) ↔
      j ≤ e+k ∧ WithinBound (b+j) (b+j+(e+k+1-j)) s := by
    have hlast := hrec _ (List.getLastD_mem_cons (l := w) (a := b))
    rw [withinBound_low_append _ _ _ _ (fun x hx => by have := hw x hx; omega),
      WithinBound, if_pos hlast]
    change _ ≤ b+e+k ∧ WithinBound _ (b+e+k+1) _ ↔ _
    constructor <;> rintro ⟨hc,hr'⟩
    · exact ⟨by omega, by convert hr' using 1; omega⟩
    · exact ⟨by omega, by convert hr' using 1; omega⟩
  change AvoidsABA ((b::w) ++ (b+j)::s) ∧ WithinBound _ _ _ ↔ _
  rw [avoidsABA_record_iff hrec,bound]
  constructor
  · rintro ⟨⟨ha,hs,hd⟩,hj',hb⟩
    obtain ⟨v,hv⟩ := (exists_map_iff s).mpr (fun x hx => (hr x).mpr (fun hm => hd x hm hx))
    refine ⟨ha,hj',v,⟨(canonical v).mpr (by simpa [hv] using And.intro hs hb),hv⟩,?_⟩
    intro y hy
    exact List.map_injective_iff.mpr hmono.injective (hy.2.trans hv.symm)
  · rintro ⟨ha,hj',v,⟨hc,rfl⟩,_⟩
    obtain ⟨hs,hb⟩ := (canonical v).mp hc
    refine ⟨⟨ha,hs,?_⟩,hj',hb⟩
    intro x hx hy
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
    exact (hr x).mp ⟨i,hi⟩ hx

end Ascent
