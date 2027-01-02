import ReedPair

/-! All ten-order types attaining the maximum number of 20- and 24-cell sides in the presence of a 46-cell side. -/
namespace Hex.Honey
open Finset
set_option synthInstance.maxSize 2048
set_option autoImplicit false
set_option maxHeartbeats 19000000

namespace Grow.Saddle.Gauge.Swift
open Shores Books Books.Sections
variable {A : Finset Pt}

def Code (a b c d e : ℕ) : Prop :=
  b≤1 ∧ c≤1 ∧ (0<b → a+c≤2 ∧ (a+c=2 → d+e=17 ∧ e≤c))

def Rows (a b c d e : ℕ) (P : ℕ → Prop) : Prop :=
  (0<b ∧ a+c=2 ↔ P 14 ∨ P 16 ∨ P 22) ∧
  (0<b ∧ 2≤a ↔ P 14) ∧
  (0<a ∧ 0<b ∧ 0<c ∧ 17≤d ↔ P 16) ∧
  (0<a ∧ 0<b ∧ 0<c ∧ 0<e ↔ P 22)

theorem codes (v : Capsule) (h : v ∈ album) :
    Code (v.2.2.count 24) (v.2.2.count 46) (v.2.2.count 20)
      (v.2.2.count 2) (v.2.2.count 7) := by
  revert v
  unfold Code
  decide +kernel

theorem labels (v : Capsule) (h : v ∈ album) :
    Rows (v.2.2.count 24) (v.2.2.count 46) (v.2.2.count 20)
      (v.2.2.count 2) (v.2.2.count 7) (fun i => v.1=sheet i) := by
  revert v
  simp only [Rows]
  decide +kernel

open scoped Classical in
theorem recognize (o : Optimal A 10) :
    Code (read A 24).card (read A 46).card (read A 20).card
      (read A 2).card (read A 7).card ∧
    Rows (read A 24).card (read A 46).card (read A 20).card
      (read A 2).card (read A 7).card (fun i => OfTree i A) := by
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

end Grow.Saddle.Gauge.Swift
end Hex.Honey
