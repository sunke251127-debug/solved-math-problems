import TreeProbe
import TreeLower

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Finset (Test ι)} {w b : ℕ} {z t : State ι}

noncomputable def initial (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Test ι) :=
  univ.image probe

theorem initial_size : (initial ι).card ≤ Fintype.card ι :=
  card_image_le.trans (card_univ.le)

theorem initial_cap (b : ℕ) (h : 2*Fintype.card ι+2 ≤ b) : legal (initial ι) b := by
  intro D hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact (probe_cap i).trans h

theorem initial_data (g : agrees (initial ι) z t) : z.1=t.1 := by
  funext i
  have e := g (probe i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rw [probe_answer,probe_answer] at e
  exact Bool.eq_iff_iff.mpr e

def complete (W : Finset ι) (y : (univ \ W : Finset ι) → Bool) :=
  fun i => if hi : i ∈ univ \ W then y ⟨i,hi⟩ else false

noncomputable def finish (W : Finset ι) : Finset (Test ι) :=
  univ.image (fun y => gate W (complete W y))

theorem finish_size (W : Finset ι) :
    (finish W).card ≤ 2^(Fintype.card ι-W.card) := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ]

theorem finish_cap (W : Finset ι) :
    legal (finish W) (2*Fintype.card ι+2+W.card) := by
  intro D hd
  obtain ⟨y,_,rfl⟩ := mem_image.mp hd
  exact gate_cap _ _

theorem final_bit (W : Finset ι) (u : z.1=t.1) (e : agrees (finish W) z t) :
    z.2=t.2 := by
  let y : (univ \ W : Finset ι) → Bool := fun j => z.1 j.val
  have h : ∀ i ∉ W, z.1 i=complete W y i := by
    intro i hi
    have b : i ∈ univ \ W := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    simp [complete,b,y]
  have j : ∀ i ∉ W, t.1 i=complete W y i := u ▸ h
  have a := e _ (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
  rw [gate_answer,gate_answer,and_iff_left h,and_iff_left j] at a
  exact Bool.eq_iff_iff.mpr a

theorem single_upper (W : Finset ι) :
    ∃ A : Finset (Test ι), learns A ∧ legal A (2*Fintype.card ι+2+W.card) ∧
      A.card ≤ Fintype.card ι+2^(Fintype.card ι-W.card) := by
  refine ⟨initial ι ∪ finish W,?_,?_,(card_union_le _ _).trans
    (Nat.add_le_add initial_size (finish_size W))⟩
  · intro x y h
    have u := initial_data (z:=x) (t:=y) (fun D hd => h D (mem_union_left _ hd))
    exact Prod.ext u (final_bit W u fun D hd => h D (mem_union_right _ hd))
  intro D hd
  rcases mem_union.mp hd with g|g
  · exact initial_cap _ (by omega) D g
  exact finish_cap W D g

theorem single_exact (h : w ≤ Fintype.card ι) :
    ∃ A : Finset (Test ι), learns A ∧ legal A (2*Fintype.card ι+2+w) ∧
      A.card = Fintype.card ι+2^(Fintype.card ι-w) ∧
      ∀ B : Finset (Test ι), learns B → legal B (2*Fintype.card ι+2+w) → A.card ≤ B.card := by
  obtain ⟨W,_,rfl⟩ := exists_subset_card_eq (s:=(univ : Finset ι))
    (by rw [card_univ]; exact h : w ≤ (univ : Finset ι).card)
  obtain ⟨B,p,b,g⟩ := single_upper W
  exact ⟨B,p,b,le_antisymm g (single_lower p h b),
    fun _ t u => g.trans (single_lower t h u)⟩

end Screening.TreeTests
