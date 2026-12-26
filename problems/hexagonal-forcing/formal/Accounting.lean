import Arrange
import ExpandRegion

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World)

noncomputable def sector (i : D.Area) : Sector D.Gate where
  A := i.val
  T := D.terminals
  flat := D.area_flat i
  solid := D.split.source
  hue t := D.hue t.val
  regular t := D.end_runs (D.gate t) (D.area_sub i) (D.diff i t)
  one t p := (D.interface i t).trans (if_pos p)

noncomputable abbrev figures (i : D.Area) := (D.sector i).data
noncomputable def numContact (t : D.Gate) :=
  ∑ i : D.Area, lengthT i.val (D.room t.val)
noncomputable def numRegion (t : D.Gate) :=
  ∑ i : D.Area, if 0 < segs i.val (D.room t.val) then 1 else 0

theorem uses (t : D.Gate) :
    along (D.room t.val) D.rest=D.numContact t+D.numRegion t := by
  have a := (regions D.rest).boundary_card (D.room t.val) univ
  rw [← show (regions D.rest).merge univ = D.rest from regions_all D.rest]
  exact a.trans ((sum_congr rfl (fun i _ => D.exposure i t)).trans sum_add_distrib)

theorem terminal_cap (t : D.Gate) :
    D.numContact t+D.numRegion t ≤ (D.room t.val).card := by
  rw [← D.uses]
  exact D.end_bound (D.gate t) D.rest_sub (D.room_sep.symm.mono_left (D.terminals.suball t))

noncomputable def costs (t : D.Gate) : Terminal :=
  let A := D.room t.val
  let c := D.hue t.val
  let f := D.end_flat (D.gate t)
  let bal := D.end_balanced (D.gate t)
  let facts := bal.counts f c
  let d : Disjoint A D.rest := D.room_sep.symm.mono_left (D.terminals.suball t)
  let g := D.guarded (D.gate t) D.rest_sub d
  let k := (g.bound d f bal).2
  { b := A.card
    g := deep A c
    d := D.numContact t
    r := D.numRegion t
    n2 := cap A c
    n3 := A.card-1
    halfV := half A c
    missing := (missed A D.rest c).card
    degree_sum := Nat.sub_add_cancel (card_pos.mpr f.non)
    partition := facts.1
    corners := facts.2.1
    incidences := by rw [← D.uses]; exact g.split
    two_tips := by change 2 ≤ (missed A D.rest c).card+deep A c at k; omega
    one_tip := by change 2 ≤ (missed A D.rest c).card+deep A c at k; omega }

theorem all_contacts :
    (∑ t, (D.costs t).d) = ∑ i, ((D.figures i).x + 2*(D.figures i).y) := by
  change (∑ t, D.numContact t) = _
  unfold numContact
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => (D.sector i).counts.2)

theorem all_links :
    (∑ t, (D.costs t).r) = ∑ i, (D.figures i).q := by
  change (∑ t, D.numRegion t) = _
  unfold numRegion
  rw [sum_comm]
  exact sum_congr rfl (fun (i : D.Area) _ => (count_sum (univ : Finset D.Gate)
    (fun t => 0 < segs i.val (D.room t.val))).symm)

theorem total_ends :
    (∑ i, (D.figures i).q)+1=Fintype.card D.Gate+Fintype.card D.Area := by
  rw [add_comm (Fintype.card D.Gate)]
  exact D.tree_count

theorem tiles :
    (∑ t, (D.costs t).b)+∑ i, ((D.figures i).x+(D.figures i).y+(D.figures i).z)=D.A.card := by
  rw [D.area_size,add_comm]
  exact congrArg (· + ∑ t : D.Gate, (D.room t.val).card)
    (sum_congr rfl (fun i _ => (D.sector i).area.symm))

theorem paid (t : D.Gate) : (D.costs t).r ≤ (D.costs t).d := by
  change D.numRegion t ≤ D.numContact t
  apply sum_le_sum
  intro i _
  split
  next p => exact (contact_pos (D.diff i t)).mpr p
  next => exact Nat.zero_le _

theorem coarser :
    5*(∑ i, (D.figures i).q) ≤ 2*D.A.card ∧
    9*Fintype.card D.Gate ≤ 2*D.A.card + 9 + Fintype.card D.Area := by
  have b := sum_le_sum (s:=(univ : Finset D.Gate)) (fun t _ => terminal_bound (D.costs t))
  have p := sum_le_sum (s:=(univ : Finset D.Gate)) (fun t _ => D.paid t)
  have c := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => (D.figures i).budget.1)
  have s := D.tiles
  have a := D.total_ends
  rw [sum_add_distrib,D.all_contacts,D.all_links] at b
  rw [D.all_links,D.all_contacts] at p
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b p s c
  omega

theorem at_least_thirteen (h : 4 ≤ Fintype.card D.Gate) : 13 ≤ D.A.card := by
  have a := D.total_ends
  have b := D.coarser
  omega
end Hex.Honey.World
