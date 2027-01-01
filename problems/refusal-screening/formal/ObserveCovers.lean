import ObserveContain

namespace Screening.Observation
open Finset

variable {ι T : Type} [DecidableEq ι] {A : Finset T}
  {P : Finset ι} {m k : ℕ} {U : T → Finset ι}

def covers (A : Finset T) (P : Finset ι) (m : ℕ) (U : T → Finset ι) :=
  ∀ Z ∈ P.powersetCard m, ∃ a ∈ A, Z ⊆ U a

theorem cover_critical (h : covers A P m U) (c : ∀ a ∈ A, (U a).card ≤ m) :
    P.card.choose m ≤ A.card := by
  have j : P.powersetCard m ⊆ A.image U := by
    intro Z hz
    obtain ⟨a,p,q⟩ := h Z hz
    exact mem_image.mpr ⟨a,p,(eq_of_subset_of_card_le q
      ((c a p).trans (mem_powersetCard.mp hz).2.ge)).symm⟩
  simpa only [card_powersetCard] using (card_le_card j).trans card_image_le

theorem cover_short (h : covers A P m U) (v : m ≤ P.card)
    (c : ∀ a ∈ A, (U a).card < P.card) : m+1 ≤ A.card := by
  classical
  by_contra bad
  have w : ∀ a : A, ∃ i ∈ P, i ∉ U a := by
    intro a
    by_contra no
    apply (c a a.property).not_ge
    exact card_le_card (fun i hi => Classical.byContradiction (fun n => no ⟨i,hi,n⟩))
  choose f hf miss using w
  have s : A.attach.image f ⊆ P := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact hf a
  have e : (A.attach.image f).card ≤ m :=
    card_image_le.trans (by rw [card_attach]; omega)
  obtain ⟨Z,p,q,r⟩ := exists_subsuperset_card_eq s e v
  obtain ⟨a,j,l⟩ := h Z (mem_powersetCard.mpr ⟨q,r⟩)
  exact miss ⟨a,j⟩ (l (p (mem_image.mpr ⟨⟨a,j⟩,mem_attach _ _,rfl⟩)))

theorem cover_almost_full (W : Finset ι) (sz : W.card=m+1) : covers W P m (fun i => P.erase i) := by
  intro Z hz
  obtain ⟨z,c⟩ := mem_powersetCard.mp hz
  have v : ∃ a ∈ W, a ∉ Z := by
    by_contra no
    have p : W ⊆ Z := fun i hi => Classical.byContradiction (fun b => no ⟨i,hi,b⟩)
    have d := card_le_card p
    omega
  obtain ⟨a,u,r⟩ := v
  exact ⟨a,u,fun i hi => mem_erase.mpr ⟨fun e => r (e ▸ hi),z hi⟩⟩

end Screening.Observation
