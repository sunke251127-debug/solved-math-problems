import TreeDelay

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J W : Finset ι}

noncomputable def probes (J : Finset ι) := J.image probe

theorem probe_inj : Function.Injective (probe (ι:=ι)) := by
  intro i j e
  have a : (i,true) ∉ (probe j).slots := by
    rw [← e]
    simp only [probe,mem_union,mark_mem,mem_erase,mem_univ]
    simp
  simp only [probe,mem_union,mark_mem,mem_erase,mem_univ] at a
  simpa using a

theorem probes_size (J : Finset ι) : (probes J).card=J.card := by
  rw [probes,card_image_of_injective _ probe_inj]

theorem probes_valid (J : Finset ι) (w : ℕ) :
    legal (probes J) (2*Fintype.card ι+2+w) := by
  intro D hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact (probe_cap i).trans (Nat.le_add_right _ _)

noncomputable def readFirst (J : Finset ι) (p : probes J → Bool) (i : ι) :=
  if hi : i ∈ J then p ⟨probe i,mem_image.mpr ⟨i,hi,rfl⟩⟩ else false

theorem readFirst_data (J : Finset ι) (z : State ι) {i : ι} (hi : i ∈ J) :
    readFirst J (word (probes J) z) i=z.1 i := by
  simp [readFirst,hi,word,probe_answer]

noncomputable def later (J W : Finset ι) (p : probes J → Bool) : Finset (Test ι) :=
  probes (univ \ J) ∪
    univ.image (fun y => gate W (patch ((univ \ J) \ W) (readFirst J p) y))

theorem later_cost (p : probes J → Bool) {w : ℕ} (c : W.card ≤ w) :
    legal (later J W p) (2*Fintype.card ι+2+w) := by
  intro D hd
  rcases mem_union.mp hd with h|h
  · exact probes_valid _ _ D h
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact (gate_cap _ _).trans (Nat.add_le_add_left c _)

theorem later_size (p : probes J → Bool) (sub : W ⊆ univ \ J) :
    (probes J).card+(later J W p).card ≤ Fintype.card ι+2^(Fintype.card ι-J.card-W.card) := by
  unfold later
  have g : (univ \ J).card = Fintype.card ι-J.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have b : J.card ≤ Fintype.card ι := card_le_univ _
  let f := fun y => gate W (patch ((univ \ J) \ W) (readFirst J p) y)
  have e : (univ.image f).card ≤ 2^(Fintype.card ι-J.card-W.card) := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
       card_sdiff_of_subset sub,g]
  have j := card_union_le (probes (univ \ J)) (univ.image f)
  rw [probes_size,g] at j
  rw [probes_size]
  unfold f at j e
  omega

end Screening.TreeTests
