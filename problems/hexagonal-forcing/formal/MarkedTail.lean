import LinearRoute
import ExtraRates
import BillStep

/-! Evaluate the marked path, with the direction determined by
the first region of a chosen spanning list. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}
variable {L M : List D.Area} {v w : D.Area}


noncomputable def markers (r : D.Area) (L : List D.Area) := L.map fun x => decide (x=r)

def payRest : List Bool → Bool → Rate → ℕ
  | [], _, _ => 0
  | [b], h, F => ((lastBills b h).map fun a => F a.1 a.2.2).sum
  | b::c::Z, h, F => payRest (c::Z) (!h) (foldBill (innerBills b h) F)

def payAll : List Bool → ℕ → ℕ
  | [], _ => 0
  | b::Z, k => payRest Z true (foldBill (lastBills b false) fun _ m => if m=k then 1 else 0)

theorem drop_region (h : (i::L).Nodup) : (i::L).toFinset.erase i=L.toFinset := by
  rw [List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp h).1)]

theorem tip_removed (a : D.Binary) (d : (i::L).Nodup) (m : j ∈ L) (x : u ∈ D.joint i)
    (y : u ∈ D.joint j) : u ∉ D.ties L.toFinset j := by
  intro e
  have n : i ≠ j := fun h => (List.nodup_cons.mp d).1 (h.symm ▸ m)
  obtain ⟨_,v,w,g,q⟩ := D.in_ties.mp e
  have o := D.at_area.mpr (D.at_joint.mp q).1
  rw [D.neighbours_of a x y n,mem_insert,mem_singleton] at o
  exact (List.nodup_cons.mp d).1 ((o.resolve_right g) ▸ List.mem_toFinset.mp w)

theorem alternate_flag (a : D.TwoKinds) (x : D.nextRegion i j) :
    D.isHub j=(!D.isHub i) := by
  obtain ⟨n,t,y,z⟩ := x
  have b := a.opposite y z n
  by_cases e : j ∈ D.hubs <;> simp [isHub,b,e]

theorem trim_tie (h : D.DistinctHues i) (p : t ∈ D.joint i) (w : t ∉ D.ties S i)
    (m : j ∈ S) (n : i ≠ j) (x : u ∈ D.joint i) (y : u ∈ D.joint j) :
    D.ties S i={u} ∧ t ≠ u := by
  have v := D.in_ties.mpr ⟨x,j,m,n.symm,y⟩
  have ne : t ≠ u := fun e => w (e.symm ▸ v)
  refine ⟨Subset.antisymm ?_ (singleton_subset_iff.mpr v),ne⟩
  intro z g
  have f := (D.in_ties.mp g).1
  have nz : z ≠ t := fun e => w (e ▸ g)
  exact mem_singleton.mpr (card_le_one.mp (D.thin_card h p) _ (mem_erase.mpr ⟨nz,f⟩)
    _ (mem_erase.mpr ⟨ne.symm,x⟩))

theorem marked_tail (a : D.TwoKinds) (v : D.MarkedRates r) (q : ∀ i, D.DistinctHues i)
    (h : (i::L).IsChain D.nextRegion) (d : (i::L).Nodup) (p : t ∈ D.joint i)
    (w : t ∉ D.ties (i::L).toFinset i) (F : Rate) :
    D.payout (i::L).toFinset t F=payRest (D.markers r (i::L)) (D.isHub i) F := by
  induction L generalizing i t F with
  | nil =>
    have b := v i t p t p
    rw [if_pos rfl] at b
    rw [List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact b (fun a => F a.1 a.2.2)
  | cons j L ih =>
    obtain ⟨n,u,x,y⟩ := h.rel_head
    have m : i ∈ (i::j::L).toFinset := by simp
    obtain ⟨b,f⟩ := D.trim_tie (q i) p w (by simp : j ∈ (i::j::L).toFinset) n x y
    have g := v i t p u x
    rw [if_neg f] at g
    have e := D.tip_removed a.binary d (List.mem_cons_self : j ∈ j::L) x y
    rw [D.payout_step m b p F (Or.inl f) g,D.drop_region d,
        ih (List.isChain_cons_cons.mp h).2 (List.nodup_cons.mp d).2 y e,D.alternate_flag a h.rel_head]
    rfl

end Hex.Honey.World
