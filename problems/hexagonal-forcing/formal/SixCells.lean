import CreditMap

/-! Terminal arity in every optimum.  The argument does not need
the global path description of an extremal terminal. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

theorem zero_limit (h : D.Trim t) :
    (D.adjacentAreas t \ D.positiveRegions).card ≤ 2 := by
  by_cases n : (D.room t.val).card ≤ 4
  · have v : (D.adjacentAreas t \ D.positiveRegions).card ≤ (D.adjacentAreas t).card :=
      card_le_card sdiff_subset
    have := D.area_card t
    have := h.size
    omega
  let L := D.adjacentAreas t \ D.positiveRegions
  have adj (i : ↥L) := D.at_area.mp (mem_sdiff.mp i.property).1
  have d (i : ↥L) : (D.figures i.val).D=0 := by
    have a := (mem_sdiff.mp i.property).2
    simp [positiveRegions] at a
    exact a
  have claim (i : ↥L) :
      ∃ F, D.Dock i.val t F ∧ ∃ v, LeafPay (D.room t.val) D.rest F v ∨ DeepPay (D.room t.val) F v := by
    obtain ⟨F,u⟩ := D.dock_exists (h.small _) (adj i)
    exact u.paid h (d i)
  let F := fun i => (claim i).choose
  have a (i : ↥L) : D.Dock i.val t (F i) := (claim i).choose_spec.1
  let credit := fun i => (claim i).choose_spec.2.choose
  have u (i) : LeafPay (D.room t.val) D.rest (F i) (credit i) ∨
      DeepPay (D.room t.val) (F i) (credit i) := (claim i).choose_spec.2.choose_spec
  have inj : Function.Injective credit := by
    intro i j e
    exact Subtype.ext ((a i).paid_once (a j) h (d i) (d j) (by omega) (u i) (by rw [e];exact u j))
  let T := D.room t.val
  let b := D.hue t.val
  have s : univ.image credit ⊆ missed T D.rest b ∪ colour (buried T) b := by
    intro v m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_union.mpr ((u i).imp And.left And.left)
  have g := (card_le_card s).trans (card_union_le ..)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at g
  exact g.trans h.slim.toEndEquality.credit.le

theorem join_limit (h : D.Trim t) (p : D.positiveRegions.card ≤ 1) :
    D.numRegion t ≤ 3 ∧
    (3 ≤ D.numRegion t → (D.adjacentAreas t ∩ D.positiveRegions).card=1) ∧
    (D.positiveRegions.card=0 → D.numRegion t ≤ 2) := by
  have a := D.zero_limit h
  have b := card_sdiff_add_card_inter (D.adjacentAreas t) D.positiveRegions
  have y : (D.adjacentAreas t ∩ D.positiveRegions).card ≤ D.positiveRegions.card :=
    card_le_card inter_subset_right
  rw [D.area_card] at b
  omega

theorem arity (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (t : D.Gate) :
    D.numRegion t ≤ 3 ∧ (D.room t.val).card ≤ 7 := by
  have h : 2 ≤ k := by omega
  by_cases g : D.innerEnd t=0
  · have e := D.trimmed h l z t g
    have p := (D.weight_pattern hk l z).2.2.1
    have := (D.join_limit e p).1
    have := e.size
    omega
  obtain ⟨q,m⟩ := card_pos.mp (Nat.pos_of_ne_zero g)
  obtain ⟨a,b⟩ := in_enclosed.mp m
  obtain ⟨r,_,e⟩ := D.outer_wheel h l z t a b
  rw [e,r,wheel_size]
  decide

theorem clean_min (e : forcing D.A=k) (h : D.A.card=H k) :
    D.centres=0 ∧ D.A.card=H k+D.centres ∧ ∀ t, D.innerEnd t=0 := by
  subst k
  have w : H (forcing D.A)+D.centres ≤ D.A.card := D.outer
  refine ⟨by omega,by omega,fun t => ?_⟩
  have b : D.innerEnd t ≤ D.centres :=
    card_le_card (filter_subset_filter _ (D.room_sub _))
  omega

/-- The six-cell theorem, uniformly in the size and the forcing number.
Every ternary joint has exactly one incident region of positive defect. -/
theorem six_cells (hk : 3 ≤ k) (e : forcing D.A=k) (h : D.A.card=H k) (t : D.Gate) :
    D.numRegion t ≤ 3 ∧ (D.room t.val).card=2*D.numRegion t ∧
    (D.room t.val).card ≤ 6 ∧
    (3 ≤ D.numRegion t → (D.adjacentAreas t ∩ D.positiveRegions).card=1) ∧
    ((k-3)%4 ≤ 1 → (D.room t.val).card ≤ 4) := by
  subst k
  obtain ⟨_,z,b⟩ := D.clean_min rfl h
  have l := D.firm (witness_iff D.A)
  have r := D.trimmed (by omega) l z t (b t)
  obtain ⟨_,x,p,_⟩ := D.weight_pattern hk l z
  obtain ⟨a,c,d⟩ := D.join_limit r p
  have := r.size
  exact ⟨a,r.size,by omega,c,by omega⟩
end Hex.Honey.World
