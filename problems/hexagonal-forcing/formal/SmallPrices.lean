import Catalogue
import LeafCases

/-! Extract the actual types of the regions from the necessary profiles
at five and seven, including their multiplicities. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}


theorem read_tag {q : ℕ} (g : 0 < D.qty q) : ∃ i, D.tag i=q := by
  rw [D.qty_card] at g
  obtain ⟨i,w⟩ := card_pos.mp g
  exact ⟨i,(mem_filter.mp w).2⟩

theorem pos_tag {q : ℕ} (g : D.tag i=q) (n : 0 < q) : (D.figures i).q=q := by
  unfold tag at g
  split at g <;> omega

theorem read_hub (hk : 3 ≤ k) (a : Optimal D.A k) (m : 0 < D.qty 0) : ∃ j, j ∈ D.hubs := by
  obtain ⟨j,h⟩ := D.read_tag m
  refine ⟨j,D.atHub.mpr ?_⟩
  have n : 2 ≤ (D.figures j).q := (D.optimal_compact hk a j).two
  unfold tag at h
  split at h <;> omega

def PairType : Prop :=
  Fintype.card D.Area=2 ∧ ∃ j i : D.Area, (D.figures j).q=5 ∧ (D.figures i).q=6

def ForkType (q : ℕ) : Prop :=
  Fintype.card D.Area=3 ∧ ∃ j i l : D.Area,
    j ∈ D.hubs ∧ (D.figures i).q=q ∧ (D.figures l).q=6 ∧ i ≠ l

theorem five_profiles (a : Optimal D.A 5) :
    Fintype.card D.Area=1 ∨ D.PairType ∨ D.ForkType 2 := by
  have f := D.optimal_options (by decide) a.2.2.1 a.2.2.2
  have g := (D.profile_ledger (k:=5) (by decide) (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  norm_num [candidate,Options] at f
  have h : Fintype.card D.Area=1 ∨
      (Fintype.card D.Area=2 ∧ 0<D.qty 5 ∧ 0<D.qty 6) ∨
      (Fintype.card D.Area=3 ∧ 0<D.qty 0 ∧ 0<D.qty 2 ∧ 0<D.qty 6) := by omega
  rcases h with b|⟨b,y,v⟩|⟨b,x,y,v⟩
  · exact .inl b
  · obtain ⟨j,u⟩ := D.read_tag y
    obtain ⟨i,t⟩ := D.read_tag v
    exact .inr (.inl ⟨b,j,i,D.pos_tag u (by decide),D.pos_tag t (by decide)⟩)
  obtain ⟨j,u⟩ := D.read_hub (by decide) a x
  obtain ⟨i,z⟩ := D.read_tag y
  obtain ⟨l,t⟩ := D.read_tag v
  exact .inr (.inr ⟨b,j,i,l,u,D.pos_tag z (by decide),D.pos_tag t (by decide),
    by rintro rfl;omega⟩)

theorem seven_profile (a : Optimal D.A 7) : D.ForkType 6 := by
  have f := D.optimal_options (by decide) a.2.2.1 a.2.2.2
  have g := (D.profile_ledger (k:=7) (by decide) (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  norm_num [candidate,Options] at f
  obtain ⟨j,h⟩ := D.read_hub (by decide) a (by omega)
  have m : 1 < D.qty 6 := by omega
  rw [D.qty_card] at m
  obtain ⟨i,x,l,y,r⟩ := one_lt_card.mp m
  exact ⟨by omega,j,i,l,h,D.pos_tag (mem_filter.mp x).2 (by decide),
    D.pos_tag (mem_filter.mp y).2 (by decide),r⟩
end Hex.Honey.World