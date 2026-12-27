import FrozenCut

/-! The sum of valences coming into the root is the deficit there,
even at a contact of degree three. A leaf outside the root always exists. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def toRoot (r i : D.Area) : ℤ :=
  ∑ t ∈ D.joint r, if i ∈ D.adjacentAreas t then D.valence i t else 0

theorem counted_at_root (hk : 3≤k) (a : Optimal D.A k) (f : D.FrozenFrame r) :
    (∑ i ∈ univ.erase r, D.toRoot r i)=D.demand r := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  unfold toRoot
  rw [sum_comm,← D.shared_debit hk l z]
  apply sum_congr rfl
  intro t p
  have e : (univ.erase r).filter (fun i => i ∈ D.adjacentAreas t)=(D.adjacentAreas t).erase r := by
    ext
    simp
  rw [← sum_filter,e,debit]
  have w := f.total t
  rw [← add_sum_erase _ _ (D.at_area.mpr (D.at_joint.mp p).1)] at w
  omega

theorem incoming_value (p : r ∈ S) (y : i≠r) (l : D.ties S i={t}) :
    D.toRoot r i=if t ∈ D.joint r then D.valence i t else 0 := by
  have v : t ∈ D.joint i := (D.in_ties.mp (l.symm ▸ mem_singleton_self t)).1
  have h (u) (b : u ∈ D.joint r) :
      (if i ∈ D.adjacentAreas u then D.valence i u else 0)=
      (if u=t then D.valence i t else 0) := by
    by_cases n : u=t
    · subst u
      rw [if_pos (D.at_area.mpr (D.at_joint.mp v).1),if_pos rfl]
    rw [if_neg n]
    apply if_neg
    intro m
    exact n (D.shared_root p y l (D.at_joint.mpr ⟨D.at_area.mp m,(D.at_joint.mp b).2⟩) b)
  rw [toRoot,sum_congr rfl h]
  simp

theorem pick_frozen (a : D.LinkedOn S) (e : D.excess S < S.card)
    (p : 1<S.card) (r : D.Area) :
    ∃ i ∈ S, i ≠ r ∧ ∃ t, D.ties S i={t} :=
  D.pick_except ⟨a,by have := D.tie_degree S;omega⟩ p r

theorem remove_frozen (a : D.excess S < S.card) (m : i ∈ S) (l : D.ties S i={t}) :
    D.excess (S.erase i) < (S.erase i).card := by
  have := D.excess_drop m l
  rw [card_erase_of_mem m]
  omega

end Hex.Honey.World
