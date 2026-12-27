import SmallPrices
import PairTree
import RootTables

/-! Six alternatives at k=6. A four-port region of positive defect
has tag 4 and a different size from a four-port hub. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

def DoubleOrder (p q : ℕ) :=
  Fintype.card D.Area=2 ∧ ∃ i j : D.Area, (D.figures i).q=p ∧ (D.figures j).q=q

def HubOrder (p q : ℕ) :=
  Fintype.card D.Area=3 ∧ ∃ j i l : D.Area, j ∈ D.hubs ∧ D.tag i=p ∧ D.tag l=q

def ShortOrder :=
  Fintype.card D.Area=3 ∧ ∃ j i r : D.Area,
    (D.figures j).q=2 ∧ (D.figures i).q=6 ∧ (D.figures r).q=6 ∧ i ≠ r

theorem pair_from_tags (C : Fintype.card D.Area=2) (x : 0<p) (y : 0<q)
    (a : 0<D.qty p) (b : 0<D.qty q) : D.DoubleOrder p q := by
  obtain ⟨i,w⟩ := D.read_tag a
  obtain ⟨j,v⟩ := D.read_tag b
  exact ⟨C,i,j,D.pos_tag w x,D.pos_tag v y⟩

theorem hub_from_tags (a : Optimal D.A 6) (C : Fintype.card D.Area=3) (f : 0<D.qty 0)
    (x : 0<D.qty p) (y : 0<D.qty q) : D.HubOrder p q := by
  obtain ⟨j,h⟩ := D.read_hub (by decide) a f
  obtain ⟨i,w⟩ := D.read_tag x
  obtain ⟨l,v⟩ := D.read_tag y
  exact ⟨C,j,i,l,h,w,v⟩

theorem six_profiles (a : Optimal D.A 6) :
    Fintype.card D.Area=1 ∨ D.DoubleOrder 5 8 ∨ D.DoubleOrder 7 6 ∨
      D.HubOrder 2 8 ∨ D.HubOrder 4 6 ∨ D.ShortOrder := by
  have f := D.optimal_options (by decide) a.2.2.1 a.2.2.2
  have g := (D.profile_ledger (k:=6) (by decide) (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  norm_num [candidate,Options] at f
  have h : Fintype.card D.Area=1 ∨
      (Fintype.card D.Area=2 ∧ 0<D.qty 5 ∧ 0<D.qty 8) ∨
      (Fintype.card D.Area=2 ∧ 0<D.qty 7 ∧ 0<D.qty 6) ∨
      (Fintype.card D.Area=3 ∧ 0<D.qty 0 ∧ 0<D.qty 2 ∧ 0<D.qty 8) ∨
      (Fintype.card D.Area=3 ∧ 0<D.qty 0 ∧ 0<D.qty 4 ∧ 0<D.qty 6) ∨
      (Fintype.card D.Area=3 ∧ 0<D.qty 2 ∧ 1<D.qty 6) := by omega
  rcases h with c|⟨c,x,y⟩|⟨c,x,y⟩|⟨c,u,x,y⟩|⟨c,u,x,y⟩|⟨c,x,y⟩
  · exact .inl c
  · exact .inr (.inl (D.pair_from_tags c (by decide) (by decide) x y))
  · exact .inr (.inr (.inl (D.pair_from_tags c (by decide) (by decide) x y)))
  · exact .inr (.inr (.inr (.inl (D.hub_from_tags a c u x y))))
  · exact .inr (.inr (.inr (.inr (.inl (D.hub_from_tags a c u x y)))))
  obtain ⟨j,v⟩ := D.read_tag x
  rw [D.qty_card] at y
  obtain ⟨i,b,l,e,d⟩ := one_lt_card.mp y
  have t : D.ShortOrder := ⟨c,j,i,l,D.pos_tag v (by decide),
    D.pos_tag (mem_filter.mp b).2 (by decide),D.pos_tag (mem_filter.mp e).2 (by decide),d⟩
  exact .inr (.inr (.inr (.inr (.inr t))))

theorem more_sizes (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (D.tag i=4 → (D.clip i).card=14 ∧ (D.figures i).z=2) ∧
    ((D.figures i).q=7 → (D.clip i).card=27 ∧ (D.figures i).z=6) ∧
    ((D.figures i).q=8 → (D.clip i).card=31 ∧ (D.figures i).D=0) := by
  have h := D.region_list hk a.2.2.1 a.2.2.2 i
  have e := (D.clip_card (D.optimal_compact hk a i)).2
  unfold Region.listed at h
  unfold tag
  split <;> omega

theorem distinct_hub (h : j ∈ D.hubs) (m : D.tag i=p) (x : 0<p) : i ≠ j := by
  rintro rfl
  simp [tag,D.atHub.mp h] at m
  omega

end Hex.Honey.World
