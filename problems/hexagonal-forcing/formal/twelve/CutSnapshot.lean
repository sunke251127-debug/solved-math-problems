import CutTotals

/-! Recover the count for every side size from a verified list of volumes. The list also contains the incidences on the private terminal blocks. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable (P : Numbering D w) {g : Sheet}

theorem working_eq (g : Sheet) (L : Ledger) (m : ℕ) :
    working g L m=(20-L.length)*hit m 0+((stack L).map (inside g m)).sum := by
  rw [working,stack,Multiset.map_map,Multiset.map_coe,Multiset.sum_coe]
  simp only [Function.comp_def,inside,shares_eq,Multiset.map_coe,Multiset.sum_coe]

theorem tally_work (a : Optimal D.A 10) (r : stack L=actualBook P)
    (f : Fits g (w,L)) (m : ℕ) : tally D m=working g L m := by
  rw [tally_sum a (price_flow P a r f),working_eq,r,actualBook,Multiset.map_map,
    ← sum_sdiff (subset_univ (both D))]
  congr 1
  · rw [← private_count a P r,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun t h => private_one a P g (mem_sdiff.mp h).2 m
  change _=∑ t ∈ both D, inside g m (record P t)
  refine sum_congr rfl (fun t h => ?_)
  rw [inside,shares_read P h,Multiset.map_map]
  rfl

def volumes (g : Sheet) (x : Frame) : List ℕ :=
  List.replicate (20-x.2.length) 2 ++ x.2.flatMap (fun s => (given g s).map (·+2))

theorem at_volume (l : List ℕ) (m : ℕ) :
    (l.map (·+2)).count m=(l.map (hit m)).sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.map_cons,List.count_cons,ih,List.map_cons,List.sum_cons,add_comm]
    simp [hit]

theorem tally_list (a : Optimal D.A 10) (r : stack L=actualBook P)
    (f : Fits g (w,L)) (m : ℕ) : tally D m=(volumes g (w,L)).count m := by
  rw [tally_work P a r f,working,volumes,List.count_append,List.count_replicate,List.count_flatMap]
  simp only [Function.comp_def,at_volume,hit,beq_iff_eq,show 0+2=2 from rfl]
  split <;> simp

abbrev Capsule := Frame × Sheet × List ℕ

def Valid (b : Capsule) := Fits b.2.1 b.1 ∧ b.2.2=volumes b.2.1 b.1

instance validDec (b : Capsule) : Decidable (Valid b) := by
  unfold Valid
  infer_instance

end Sections
end Hex.Honey.Books
