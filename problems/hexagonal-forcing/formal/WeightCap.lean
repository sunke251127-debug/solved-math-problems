import Disable
import AcrossCorner

/-! Every incidence of a region with a short two-edge contact has
weight at most one in a saturated graph. Shared hub weights cannot
be positive. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem one_extra (a : D.Separated)
    (small : (D.figures i).q+4*(D.figures i).D ≤ 12)
    (m : b ∈ D.ports c i) (n : ¬D.Alone i b) :
    (D.extras i (D.disable c b)).card ≤ 1 := by
  obtain ⟨y,ne,h⟩ := D.contact_ancestor a small m
  have sub : D.extras i (D.disable c b) ⊆ {y} := by
    intro x z
    obtain ⟨_,p,u,r,q⟩ := D.disable_extra n z
    obtain ⟨e,v,t,w⟩ := D.last_step r
    have d : D.origin c e=b := by
      by_contra l
      have g := D.direct c v
      rw [t] at g
      exact w (q _ g l)
    have j := h e v d (by rwa [t]) (by rwa [t])
    rw [t] at j
    exact mem_singleton.mpr (q y j ne).symm
  exact (card_le_card sub).trans (card_singleton _).le

theorem weight_bound (a : D.Separated) (l : Lower (OrderStates D.le) k)
    (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (small : (D.figures i).q+4*(D.figures i).D ≤ 12)
    (m : b ∈ D.ports c i) : D.weight c i b ≤ 1 := by
  by_cases v : D.Alone i b
  · exact (D.private_weight a m v).le
  have := D.upper_weight l s t i (D.atPort.mp m).2
  have := D.one_extra a small m v
  omega

theorem target_eq (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (c) (i) :
    D.target i=∑ b ∈ D.ports c i, D.weight c i b := by
  cases c
  · exact D.side_balance a s t i
  · rfl

theorem target_bound (a : D.Separated) (l : Lower (OrderStates D.le) k)
    (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (small : (D.figures i).q+4*(D.figures i).D ≤ 12) (c) :
    D.target i ≤ ((D.ports c i).card:ℤ) ∧
      (D.target i=((D.ports c i).card:ℤ) → ∀ b ∈ D.ports c i, D.weight c i b=1) := by
  have v (b) (m : b ∈ D.ports c i) := D.weight_bound a l s t small m
  have e : (∑ _b ∈ D.ports c i,(1:ℤ))=((D.ports c i).card:ℤ) := by simp
  rw [D.target_eq a s t c]
  refine ⟨(sum_le_sum v).trans e.le,fun h b m => ?_⟩
  by_contra q
  exact (ne_of_lt (sum_lt_sum v ⟨b,m,lt_of_le_of_ne (v b m) q⟩)) (h.trans e.symm)

theorem shared_hub [Nonempty D.Area] (a : D.Separated) (l : Lower (OrderStates D.le) k)
    (n : 4 < Fintype.card D.Gate) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (h : i ∈ D.hubs) (c) :
    ∃ u ∈ D.ports c i, ∃ v, u ≠ v ∧ D.ports c i={u,v} ∧
    ¬D.Alone i u ∧ D.weight c i u ≤ 0 ∧ D.target i=D.weight c i u+D.weight c i v := by
  obtain ⟨u,m,j,p,r⟩ := D.tight_contacts a l n s t h c
  have b : ¬ D.Alone i u := fun x => p ((x _ (D.atPort.mp r).1).symm ▸ h)
  obtain ⟨v,g,q⟩ := exists_mem_ne (show 1 < (D.ports c i).card by
    rw [D.two_ports a c h];decide) u
  have e : D.ports c i={u,v} :=
    (eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr g))
      (by rw [D.two_ports a c h];simp [q.symm])).symm
  refine ⟨u,m,v,q.symm,e,b,D.hub_weight a l s t m b h,?_⟩
  rw [D.target_eq a s t c,e,sum_pair q.symm]

end Hex.Honey.World
