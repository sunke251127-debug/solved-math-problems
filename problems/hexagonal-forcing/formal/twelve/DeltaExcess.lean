import DeltaTriad

/-! Positive excesses of opposite sizes recover every uncancelled entry, with multiplicity. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
noncomputable def excess (A : Finset Pt) (m : ℕ) :=
  if 0<m ∧ m<A.card then
    (read A (m+2)).card - (read A (A.card-m+2)).card
  else 0

noncomputable def variation (A : Finset Pt) := ∑ m ∈ range A.card, excess A m

def Seen (A : Finset Pt) (X : Multiset ℕ) : Prop :=
  ∀ m, excess A m=X.count m

def Echo (A : Finset Pt) (X : Multiset ℕ) : Prop :=
  ∀ m, 0<m → m<A.card →
    ((read A (m+2)).card:ℤ)-(read A (A.card-m+2)).card=
      (X.count m:ℤ)-X.count (A.card-m)

theorem Echo.reveal (f : Echo A X) (g : Clear A.card X) : Seen A X := by
  intro m
  unfold excess
  by_cases e : m ∈ X
  · obtain ⟨b,d⟩ := g.1 m e
    have u : A.card-m ∉ X := fun i => g.2 m e _ i (by omega)
    have t := f m b d
    rw [Multiset.count_eq_zero.mpr u] at t
    rw [if_pos (And.intro b d)]
    omega
  have w := Multiset.count_eq_zero.mpr e
  split
  · next v =>
      have t := f m v.1 v.2
      omega
  exact w.symm

theorem Echo.cancel (p : Echo A ((a ::ₘ U)+(b ::ₘ V))) (e : a+b=A.card) :
    Echo A (U+V) := by
  intro m i j
  have g := p m i j
  have u : A.card-m=a ↔ m=b := by omega
  have v : A.card-m=b ↔ m=a := by omega
  simp only [Multiset.count_add,Multiset.count_cons,u,v] at g ⊢
  omega

theorem Seen.unique (p : Seen A X) (q : Seen A Y) : X=Y :=
  Multiset.ext.mpr fun m => (p m).symm.trans (q m)

theorem Seen.total (p : Seen A X) : variation A=X.card := by
  unfold variation
  rw [sum_congr rfl (fun m _ => p m)]
  apply Multiset.sum_count_eq_card
  intro m e
  rw [mem_range]
  by_contra n
  have h := p m
  rw [excess,if_neg (fun v => n v.2)] at h
  exact Multiset.count_eq_zero.mp h.symm e

end Shores.Delta
end Hex.Honey
