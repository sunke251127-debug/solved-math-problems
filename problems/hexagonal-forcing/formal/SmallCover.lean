import ChartMIS
import GrowCore

/-! Reducing the first three nontrivial classification problems to closed
finite certificates. -/
namespace Hex.Honey
open Finset
namespace World
open scoped Classical
variable (D : World) {i : D.Area} {k : ℕ}

theorem initial_two (l : Lower (OrderStates D.le) 2)
    (z : D.A.card=H 2+D.centres) (i : D.Area) :
    (D.figures i).q=4 ∧ (D.figures i).D=0 := by
  have v := D.outer_small l ((congrArg (·+D.centres) main_result.2.1) ▸ z)
  have a := v.2.2
  rw [sum_eq_zero (fun i _ => (D.outer_region (by decide) l z i).1)] at a
  have b : (D.figures i).q+4*(D.figures i).D ≤ 4 := by
    apply le_trans _ (show (∑ j, ((D.figures j).q+4*(D.figures j).D)) ≤ 4 by omega)
    exact single_le_sum (f:=fun j => (D.figures j).q+4*(D.figures j).D)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have y := (D.outer_region (by decide) l z i).2.1
  unfold Region.listed at y
  omega

theorem clip_card (h : (D.sector i).Compact) :
    D.clip i ⊆ D.A ∧ (D.clip i).card=
      (D.figures i).x+(D.figures i).y+(D.figures i).z+2*(D.figures i).q := by
  have u (x) (m : x ∈ D.eyes i) : ∃ t : D.Gate, x ∈ D.room t.val := by
    obtain ⟨t,_,b⟩ := (D.sector i).in_visible.mp m
    exact ⟨t,(mem_filter.mp b).1⟩
  have s : D.eyes i ⊆ D.A := by
    intro x n
    obtain ⟨t,m⟩ := u x n
    exact D.room_sub _ m
  have d : Disjoint i.val (D.eyes i) := by
    apply disjoint_left.mpr
    intro x m a
    obtain ⟨t,v⟩ := u x a
    exact disjoint_left.mp (D.diff i t) m v
  exact ⟨union_subset (D.area_sub i) s,(card_union_of_disjoint d).trans
    (congrArg₂ Nat.add (D.sector i).area ((D.sector i).visible_count h).1)⟩

theorem first_clip (hk : 2 ≤ k) (w : k ≤ 4) (e : forcing D.A=k) (g : D.A.card=H k) :
    ∃ i, (D.sector i).Compact ∧ (D.figures i).q=2*k ∧ (D.figures i).D=0 ∧
      (D.sector i).core.card=3*k-5 ∧ D.clip i=D.A := by
  have l : Lower (OrderStates D.le) k := e ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min e g).2.1
  obtain ⟨i⟩ := D.area_non hk l
  have a : (D.figures i).q=2*k ∧ (D.figures i).D=0 := by
    rcases (show k=2 ∨ 3 ≤ k by omega) with h|h
    · rw [h] at l z ⊢
      exact D.initial_two l z i
    exact ⟨((D.initial_areas h e g w).2 i).1,((D.initial_areas h e g w).2 i).2.1⟩
  have h := D.compact_area hk l z i
  have b := (D.outer_region hk l z i).2.1
  unfold Region.listed at b
  have f : H k=9*k-5 := by
    rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with m|m|m <;> rw [m,formula] <;> decide
  have r : (D.sector i).core.card=(D.figures i).z := (D.sector i).bare_card h
  obtain ⟨s,m⟩ := D.clip_card h
  exact ⟨i,h,a.1,a.2,by omega,eq_of_subset_of_card_le s (by omega)⟩
end World

namespace Grow

def Within (T : Stock) (A : Finset Pt) : Prop := ∃ B ∈ T, Congruent B.toFinset A
def Accept (T : Stock) (k : ℕ) (B : List Pt) (U : List Seat) : Prop :=
  Optimal (Seat.model B U).toFinset k → Within T (Seat.model B U).toFinset
def Tests (T : Stock) (k : ℕ) (B : List Pt) : Prop :=
  ∃ L x y, Seat.check (2*k) B L x y=true ∧ Accept T k B (Lanes.lane 0 0 L) ∧
    Accept T k B (Lanes.lane 0 1 L) ∧ Accept T k B (Lanes.lane 1 0 L)

theorem covered {T S : Stock} {A : Finset Pt} {k : ℕ} (h : 2 ≤ k) (w : k ≤ 4)
    (lev : Level (3*k-5) S) (run : ∀ B ∈ S, Tests T k B)
    (opt : Optimal A k) : Within T A := by
  obtain ⟨M,p⟩ := opt.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr opt.1,p⟩
  obtain ⟨i,g,n,d,b,l⟩ := D.first_clip h w opt.2.2.1 opt.2.2.2
  obtain ⟨B,a,c,F,e⟩ := sector _ lev g d b
  obtain ⟨L,x,y,r,t,u,v⟩ := run B a
  have take {U} (m : (D.sector i).Assembly F U) (test : Accept T k B U) : Within T A := by
    have z : Congruent (Seat.model B U).toFinset A :=
      ⟨_,F,l.symm.trans ((D.sector i).cells_of_model F g e m)⟩
    obtain ⟨X,h,q⟩ := test (z.symm.convey opt)
    exact ⟨_,h,q.trans z⟩
  exact ((D.sector i).arranged F g d e n r).2.elim (fun m => take m t)
    (fun b => b.elim (fun m => take m u) (fun m => take m v))

end Grow
end Hex.Honey
