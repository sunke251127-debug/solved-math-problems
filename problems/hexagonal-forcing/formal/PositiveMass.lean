import FrozenCosts
import FrozenTree
import LawCounts
import MultiFloor

/-! A positive-defect node rules out equality in the secondary bound.
This includes all systems with any ternary contact. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


def DefectTables : Prop :=
  ∀ {D : World} {k} {i : D.Area}, 3≤k → Optimal D.A k →
    ((D.figures i).q=4 → (D.figures i).D=2 → 2≤(D.cold i).card) ∧
    ((D.figures i).q=5 → (D.figures i).D=1 → 11≤(D.cold i).card) ∧
    ((D.figures i).q=7 → (D.figures i).D=1 → 18≤(D.cold i).card)

theorem all_quiet (a : D.Separated) (i : D.Area) : 1≤(D.cold i).card := by
  have y (W : Finset D.Gate) (b : W ⊆ D.joint i) :
      ∃ s ∈ D.rows i, ∀ t ∈ W, ¬D.lit t s := by
    induction W using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => false,D.in_rows.mpr ⟨fun _ _ _ _ _ => id,fun _ _ => rfl⟩,by simp⟩
    | @insert t W h ih =>
      obtain ⟨s,p,g⟩ := ih ((subset_insert ..).trans b)
      by_cases e : D.lit t s
      · have m : t.val ∈ D.scope {i} := D.in_scope.mpr ⟨i,mem_singleton_self _,
          (D.near ..).mpr (D.at_joint.mp (b (mem_insert_self t W))).1⟩
        obtain ⟨v,q⟩ := D.turn_off a m p (D.when_active.mpr e)
        refine ⟨_,v,?_⟩
        intro u r
        rcases mem_insert.mp r with rfl|r
        · exact D.when_cold.mp q
        have n : u.val≠t.val := fun x => h ((show u=t from Subtype.ext x) ▸ r)
        rw [lit,reverse_other n]
        exact g _ r
      refine ⟨s,p,?_⟩
      intro u r
      rcases mem_insert.mp r with rfl|r
      · exact e
      exact g _ r
  obtain ⟨s,m,h⟩ := y _ (Subset.refl _)
  exact card_pos.mpr ⟨s,mem_filter.mpr ⟨m,h⟩⟩

theorem defect_floor (T : DefectTables) (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures r).D) :
    2^((k-3)%4)*(X ((k-3)/4+1)).off≤4*(maxima D.A).card := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  by_cases k6 : k=6
  · subst k
    have v := D.count_areas hk l z
    have y := single_le_sum (f:=fun i => (D.figures i).D)
      (fun i _ => Nat.zero_le _) (mem_univ r)
    dsimp only at y
    have t := (D.multi_floor a (by omega)).1
    change 8*464≤4*(maxima D.A).card
    omega
  have g := (D.gap_rule hk l z r).2.1 w
  have s : Obstacle (D.figures r).q (D.figures r).D (D.cold r).card := by
    have v := D.region_list hk a.2.2.1 a.2.2.2 r
    obtain ⟨j,u,q⟩ := T (i:=r) hk a
    have x := D.all_quiet (D.separated (by omega) l) r
    unfold Region.listed at v
    rcases v with ⟨n,h,_⟩ | ⟨_,_,e⟩
    · exact .inl ⟨n,h,x⟩
    rcases e with ⟨_,h,_⟩|⟨n,h,_⟩|⟨n,h,_⟩|⟨_,h,_⟩|⟨n,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
    · omega
    · exact .inr (.inl ⟨n,h,j n h⟩)
    · exact .inr (.inr (.inl ⟨n,h,u n h⟩))
    · omega
    · exact .inr (.inr (.inr ⟨n,h,q n h⟩))
    all_goals omega
  obtain ⟨c,o,b,h,f,e,m,p⟩ := D.frozen_global hk a g
  have u : 0≤D.demand r := by
    rw [← D.shared_debit hk l z]
    exact sum_nonneg fun v y => (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp y).1)).1
  have v : b≤o := by omega
  have j := D.fee_cast hk a r
  unfold demand at e
  exact (obstacle_mass s (by omega) (by omega) f (by omega) m v (by omega)).trans (Nat.mul_le_mul_left _ p)

theorem scaled_defect (T : DefectTables) (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures r).D) :
    649*(2^((k-3)%4)*Charge.total ((k-3)/4))<362*(maxima D.A).card := by
  have u := (defect_price _ _).trans_le (Nat.mul_le_mul_left _ (D.defect_floor T hk a w))
  omega

theorem strict_defect (T : DefectTables) (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures r).D) :
    2^((k-3)%4)*Charge.total ((k-3)/4)<(maxima D.A).card := by
  have := D.scaled_defect T hk a w
  omega

theorem defect_margin (T : DefectTables) (hk : 3≤k) (a : Optimal D.A k)
    (w : 0<(D.figures r).D) :
    649*J k<362*(maxima D.A).card := by
  have u := Charge.J_upper (r:=(k-3)%4) (by omega) ((k-3)/4)
  rw [show 3+(k-3)%4+4*((k-3)/4)=k by omega] at u
  exact (Nat.mul_le_mul_left 649 u).trans_lt (D.scaled_defect T hk a w)

theorem tree_attains (C : HeavyTables) (T : DefectTables) (hk : 7≤k) (a : Optimal D.A k) :
    Attains (maxima D.A).card (2^((k-3)%4)*Charge.total ((k-3)/4))
      (∀ i, D.BestSite i) := by
  by_cases h : ∀ i, (D.figures i).D=0
  · exact D.flat_mass C hk a h
  push Not at h
  obtain ⟨r,h⟩ := h
  have p := D.strict_defect T (r:=r) (by omega) a (by omega)
  exact ⟨p.le,iff_of_false p.ne' (fun w => h (w r).1)⟩

end Hex.Honey.World
