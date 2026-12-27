import Profile
import Prices

/-! The finite set of arithmetic candidates applies uniformly to every k ≥ 3. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

def candidate (k : ℕ) : Prop :=
  Options ((k-3)/4) ((k-3)%4)
    (D.qty 0) (D.qty 6) (D.qty 2) (D.qty 4) (D.qty 5) (D.qty 7) (D.qty 8) (D.qty 10) (D.qty 12)

theorem outer_options (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) : D.candidate k := by
  obtain ⟨a,b,c,d⟩ := D.profile_ledger hk l z
  have := D.total_ends
  have := (D.side_totals hk l z).1
  have := D.count_areas hk l z
  unfold candidate
  apply (prices_exact (by omega)).mp
  unfold Priced
  exact ⟨by omega,by omega,d⟩

theorem optimal_options (hk : 3 ≤ k) (e : forcing D.A=k) (h : D.A.card=H k) :
    D.candidate k := by
  subst k
  exact D.outer_options hk (D.firm (witness_iff D.A)) (D.clean_min rfl h).2.1

theorem no_defects (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (r : (k-3)%4 ≤ 1) (i : D.Area) :
    (D.figures i).D=0 := by
  have v := (D.weight_pattern hk l z).2.1
  by_contra w
  have : 0 < D.positiveRegions.card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero w⟩⟩
  omega

theorem initial_areas (hk : 3 ≤ k) (e : forcing D.A=k) (h : D.A.card=H k) (r : k ≤ 4) :
    Fintype.card D.Area=1 ∧ ∀ i, (D.figures i).q=2*k ∧ (D.figures i).D=0 ∧
      (D.figures i).x=2*k ∧ (D.figures i).y=0 ∧ (D.figures i).z=3*k-5 := by
  have l : Lower (OrderStates D.le) k := e ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min e h).2.1
  have d := D.no_defects hk l z (by omega)
  have a := D.count_areas hk l z
  rw [sum_eq_zero (fun i _ => d i)] at a
  have n : Fintype.card D.Area=1 := by omega
  refine ⟨n,fun i => ?_⟩
  have sub : Subsingleton D.Area := (Fintype.card_le_one_iff_subsingleton.mp n.le)
  have y := D.total_ends
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ v => (v (sub.elim _ _)).elim)] at y
  have := (D.side_totals hk l z).1
  have := d i
  have b := (D.outer_region (by omega) l z i).2.1
  unfold Region.listed at b
  omega

end Hex.Honey.World
