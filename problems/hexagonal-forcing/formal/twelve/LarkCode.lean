import ReedPair

/-! The 33- and 46-cell sides occur together in exactly four rows. Two more short statistics determine which row occurs. -/
namespace Hex.Honey
open Finset
set_option synthInstance.maxSize 2048
set_option autoImplicit false
set_option maxHeartbeats 19000000

namespace Grow.Saddle.Gauge.Heron
open Shores Books Books.Sections
variable {A : Finset Pt}

def Code (a b c d e f : ℕ) : Prop :=
  a+b≤2 ∧ b≤1 ∧
  (0<a → 0<b → a=1 ∧ b=1 ∧ c+d≤1 ∧ f≤c ∧ c+d+e+f=18)

def Rows (a b c d e f : ℕ) (P : ℕ → Prop) : Prop :=
  (0<a ∧ 0<b ↔ P 2 ∨ P 8 ∨ P 9 ∨ P 18) ∧
  (0<a ∧ 0<b ∧ e=18 ↔ P 2) ∧
  (0<a ∧ 0<b ∧ 0<d ↔ P 8) ∧
  (0<a ∧ 0<b ∧ 0<c ∧ 17≤e ↔ P 9) ∧
  (0<a ∧ 0<b ∧ 0<c ∧ 0<f ↔ P 18)

theorem codes (v : Capsule) (h : v ∈ album) :
    Code (v.2.2.count 33) (v.2.2.count 46) (v.2.2.count 20)
      (v.2.2.count 24) (v.2.2.count 2) (v.2.2.count 7) := by
  revert v
  unfold Code
  decide +kernel

theorem labels (v : Capsule) (h : v ∈ album) :
    Rows (v.2.2.count 33) (v.2.2.count 46) (v.2.2.count 20)
      (v.2.2.count 24) (v.2.2.count 2) (v.2.2.count 7) (fun i => v.1=sheet i) := by
  revert v
  simp only [Rows]
  decide +kernel

open scoped Classical in
theorem recognize (o : Optimal A 10) :
    Code (read A 33).card (read A 46).card (read A 20).card
      (read A 24).card (read A 2).card (read A 7).card ∧
    Rows (read A 33).card (read A 46).card (read A 20).card
      (read A 24).card (read A 2).card (read A 7).card (fun i => OfTree i A) := by
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨v,h,g⟩ := exhibit_entry (D:=D) o
  have f (m) : (read A m).card=v.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  have q (j) : v.1=sheet j ↔ OfTree j A :=
    ⟨fun y => by unfold OfTree;rw [← y];exact g,fun l => unique_frame g l (Congruent.refl _)⟩
  simp only [f]
  refine ⟨codes v h,?_⟩
  have w := labels v h
  unfold Rows at w ⊢
  simpa only [q] using w

end Grow.Saddle.Gauge.Heron
end Hex.Honey
