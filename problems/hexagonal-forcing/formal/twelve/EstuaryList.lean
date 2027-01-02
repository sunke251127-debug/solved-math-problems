import EstuaryFlow

/-! Every private terminal gives one side of size two. The other entries are computed by a checked flow, without reconstructing a geometric embedding. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

theorem count_sum (hk : 3≤k) (a : Optimal D.A k) {f : D.Area → D.Gate → ℕ}
    (u : D.SideFlow f) (m : ℕ) :
    tally D m=∑ t, ∑ i ∈ D.adjacentAreas t, hit m (f i t) := by
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro i r
  have v : Holds D i t m ↔ f i t+2=m := by
    constructor
    · rintro ⟨U,V,s,y⟩
      exact (u.card hk a r s).symm.trans y
    intro h
    obtain ⟨U,V,b⟩ := D.tree_cut r
    exact ⟨U,V,b,(u.card hk a r b).trans h⟩
  simp only [hit,v]

theorem solitary_count (hk : 3≤k) (a : Optimal D.A k) (P : Numbering D w)
    (r : stack L=actualBook P) : ((univ : Finset D.Gate) \ both D).card=2*k-L.length := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have h := congrArg Multiset.card r
  simp only [stack,actualBook,Multiset.card_map,Multiset.coe_card,← card_def] at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,z,← h]

theorem single_count (hk : 3≤k) (a : Optimal D.A k) (P : Numbering D w) (g : Sheet)
    (b : t ∉ both D) (m : ℕ) :
    (∑ i ∈ D.adjacentAreas t, hit m (estimate P g i t))=hit m 0 := by
  letI := areas hk a
  have l := D.area_pos t
  have x := mt (shared_iff hk a).mpr b
  have e : (D.adjacentAreas t).card=1 := by rw [D.area_card];omega
  simp [estimate,b,e]


def doses (k : ℕ) (g : Sheet) (x : Frame) : List ℕ :=
  List.replicate (2*k-x.2.length) 2 ++ x.2.flatMap (fun s => (given g s).map (·+2))

theorem numerical (P : Numbering D w)
    (hk : 3≤k) (a : Optimal D.A k) (u : D.A.card=h) (r : stack L=actualBook P)
    (f : FitsAt h g (w,L)) (m : ℕ) : tally D m=(doses k g (w,L)).count m := by
  have z : (doses k g (w,L)).count m=
      (2*k-L.length)*hit m 0+((stack L).map (Sections.inside g m)).sum := by
    rw [doses,List.count_append,List.count_replicate,List.count_flatMap,
      stack,Multiset.map_map,Multiset.map_coe,Multiset.sum_coe]
    simp only [Function.comp_def,Sections.inside,shares_eq,Multiset.map_coe,Multiset.sum_coe,
      at_volume,hit,beq_iff_eq,show 0+2=2 from rfl]
    split <;> simp <;> rfl
  rw [count_sum hk a (balanced P hk a u r f),z,r,actualBook,Multiset.map_map,
    ← sum_sdiff (subset_univ (both D))]
  congr 1
  · rw [← solitary_count hk a P r,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun t e => single_count hk a P g (mem_sdiff.mp e).2 m
  change _=∑ t ∈ both D, Sections.inside g m (record P t)
  refine sum_congr rfl (fun t l => ?_)
  rw [Sections.inside,shares_read P l,Multiset.map_map]
  rfl

def Sound (k h : ℕ) (b : Capsule) :=
  FitsAt h b.2.1 b.1 ∧ b.2.2=doses k b.2.1 b.1

instance (k h : ℕ) (b : Capsule) : Decidable (Sound k h b) := by
  unfold Sound
  infer_instance

theorem read_table {b : Capsule} (hk : 3≤k) (a : Optimal D.A k) (u : D.A.card=h)
    (e : Realizes D b.1) (f : Sound k h b) (m : ℕ) :
    tally D m=b.2.2.count m := by
  obtain ⟨P,r⟩ := e
  rw [f.2]
  exact numerical P hk a u r f.1 m

end Estuary

end Hex.Honey.Books
