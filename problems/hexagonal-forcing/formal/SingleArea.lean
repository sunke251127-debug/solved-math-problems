import Balanced
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i : D.Area} {f g : D.Block → Bool}

theorem area_of_sources (s : 2 ≤ (D.starts true).card) : Nonempty D.Area := by
  by_contra z
  letI : IsEmpty D.Area := not_nonempty_iff.mp z
  have h := D.tree_count
  rw [show (univ : Finset D.Area)=∅ from univ_eq_empty,sum_empty,Fintype.card_eq_zero] at h
  have a : D.starts true ⊆ D.tops := fun _ m => D.inTops.mpr (D.in_gate m)
  have c : Fintype.card D.Gate=D.tops.card := Fintype.card_coe _
  have := card_le_card a
  omega

theorem variation_unique (a : ∀ j, j ≠ i → D.Uniform f j)
    (b : ∀ j, j ≠ i → D.Uniform g j)
    (q : ∀ v ∈ D.sites i, f v=g v) : f=g := by
  have lift (e : Seg) (m : e ∈ D.E) :
      f (D.lab (net.left e))=g (D.lab (net.left e)) ↔
      f (D.lab (net.right e))=g (D.lab (net.right e)) := by
    change f (D.origin true e)=g (D.origin true e) ↔
      f (D.origin (!true) e)=g (D.origin (!true) e)
    by_cases r : D.origin true e=D.origin (!true) e
    · rw [r]
    obtain ⟨j,l,u⟩ := D.cross_zone true m r
    by_cases t : j=i
    · subst j
      exact iff_of_true (q _ l) (q _ u)
    · rw [a _ t _ l _ u,b _ t _ l _ u]
  obtain ⟨v,r⟩ := some_vertex (D.area_flat i).non
  funext t
  have x := D.flat.linked.good.conn (fun w => f (D.lab w)=g (D.lab w))
    lift v (D.site_sub i r) (q _ (D.atVertex r)) _ (D.rep_active t)
  simpa only [D.rep_lab] using x

theorem direct_test (s : (D.starts true).card=k) (t : (D.starts false).card=k) :
    forcing D.A=k ↔
      ∀ g, OrderStates D.le g → D.OneArea g → k ≤ (pins D.le g).card := by
  by_cases p : 2 ≤ k
  · letI := D.area_of_sources (p.trans s.ge)
    exact D.one_area_test s t
  have v : forcing D.A ≤ k := (D.law.first_bound (D.firm (witness_iff D.A))).trans s.le
  have z := D.actual_lower.1
  have eq : forcing D.A=k := by omega
  exact iff_of_true eq (fun g u _ => eq.symm.le.trans (D.pin_count _ u))

theorem sharp_iff (hk : 3 ≤ k) (size : D.A.card=H k) :
    forcing D.A=k ↔
      (D.starts true).card=k ∧ (D.starts false).card=k ∧
      ∀ g, OrderStates D.le g → D.OneArea g → k ≤ (pins D.le g).card := by
  constructor
  · rintro rfl
    obtain ⟨a,b,_⟩ := D.actual_tight hk size
    exact ⟨a,b,(D.direct_test a b).mp rfl⟩
  · rintro ⟨a,b,z⟩
    exact (D.direct_test a b).mpr z
end Hex.Honey.World
