import Charged
import Extend

/-! A port that can be reset has no matching edge across its boundary. Pins in an attached terminal cannot help to distinguish states with the whole port held fixed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}
variable {k l m : ℕ} {Z J : Finset V} {f : State}


theorem Permits.closed (p : Permits P Z b) : Held P Z := by
  let g : State := fun v => if v ∈ Z then b else !b
  have v := p _ (legal_const P (!b)) g (fun _ _ w => if_neg w) (fun _ h => if_pos h)
  intro x y m
  have a := v.2 _ _ m
  simp only [g] at a
  by_cases h : B x ∈ Z <;> by_cases q : W y ∈ Z <;> simp_all

namespace OverlapAt
variable (a : OverlapAt P Q Z)
include a

theorem fixed_part (p : FixedCost P Z k) (h : Legal (overlay P Q Z) f)
    (r : ∀ v ∈ J, Live Q.C v) (s : Finset V)
    (d : (s.filter fun v => ¬ Live Q.C v).card<k) :
    ∃ g, Legal (overlay P Q Z) g ∧
      (∀ v ∈ s, Live (overlay P Q Z).C v → g v=f v) ∧
      (∃ v, Live (overlay P Q Z).C v ∧ g v ≠ f v) ∧ (∀ v ∈ J, g v=f v) := by
  obtain ⟨i,j⟩ := a.legal.mp h
  obtain ⟨g,e,q,⟨v,w,n⟩,u⟩ := p f i _ d
  let g' : State := fun v => if Live Q.C v then f v else g v
  have onP (p) (r : Live P.C p) : g' p=g p := by
    by_cases b : Live Q.C p
    · exact (if_pos b).trans (u p ((a.common _).mp ⟨r,b⟩)).symm
    exact if_neg b
  refine ⟨g',a.legal.mpr ⟨e.eqOn a.lp onP,j.eqOn a.rp (fun _ l => if_pos l)⟩,
    ?_,⟨v,live_union.mpr (.inl w),?_⟩,fun v b => if_pos (r _ b)⟩
  · intro v m b
    by_cases o : Live Q.C v
    · exact if_pos o
    exact (if_neg o).trans (q v (mem_filter.mpr ⟨m,o⟩) ((live_union.mp b).resolve_right o))
  rw [onP _ w]
  exact n

theorem free_terminal (p : FixedCost P Z k) (u : Permits P Z b)
    (r : ∀ v ∈ J, Live Q.C v) (h : Legal (overlay P Q Z) f) :
    FreeAt (overlay P Q Z) J b (k+toll J b f) f := by
  intro s e
  by_cases d : (s.filter fun v => ¬ Live Q.C v).card<k
  · obtain ⟨g,w,z,t,f⟩ := a.fixed_part p h r s d
    exact ⟨g,w,z,t,.inl f⟩
  have x := card_filter_add_card_filter_not (s:=s) (Live Q.C)
  unfold toll at e
  split at e
  · omega
  rename_i l
  have none : s.filter (Live Q.C)=∅ := card_eq_zero.mp (by omega)
  push Not at l
  obtain ⟨v,m,y⟩ := l
  let g : State := fun v => if Live Q.C v then b else f v
  have w : Legal P g := by
    refine u f (a.legal.mp h).1 g (fun _ i j => ?_) (fun _ i => if_pos ((a.common _).mpr i).2)
    exact if_neg (fun t => j ((a.common _).mp ⟨i,t⟩))
  have q : Legal Q g := (legal_const Q b).eqOn a.rp (fun _ i => if_pos i)
  refine ⟨g,a.legal.mpr ⟨w,q⟩,?_,⟨v,live_union.mpr (.inr (r v m)),?_⟩,
    .inr (fun _ i => if_pos (r _ i))⟩
  · intro x z _
    exact if_neg (fun i => notMem_empty x (none ▸ mem_filter.mpr ⟨z,i⟩))
  exact fun t => y (t.symm.trans (if_pos (r _ m)))

end OverlapAt

end Hex.Honey
