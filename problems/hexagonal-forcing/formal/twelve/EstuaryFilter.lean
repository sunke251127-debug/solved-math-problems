import EstuaryGate

/-! Each candidate joins two or three areas at a time. Match its degree and debit sums to the actual area data before testing connectivity. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

variable {p : Roll} {P : Numbering D (widths p)}

def passes (p : Roll) (L : Ledger) (j : ℕ) :=
  cost j L=due p j ∧ degree j L≤ports (atSize (widths p) j) ∧
  (1<p.length → 1≤degree j L) ∧
  (atSize (widths p) j=1 → degree j L=2 → 2≤cost j L)

instance (p : Roll) (L : Ledger) (j : ℕ) : Decidable (passes p L j) := by
  unfold passes
  infer_instance

def screenRow (p : Roll) (L : Ledger) :=
  (List.range p.length).all (fun i => decide (passes p L i))

theorem double_charge (hk : 3≤k) (a : Optimal D.A k) (i : D.Area)
    (x : i.val.card=1) (d : (D.joint i).card=2) : 2≤D.demand i := by
  obtain ⟨_,q,v⟩ := labels D hk a i
  rw [x] at q v
  have b : (D.figures i).q=2 := q.symm
  have z : D.split.neighbors i ⊆ D.joint i :=
    (eq_of_subset_of_card_le (show D.joint i ⊆ D.split.neighbors i from filter_subset ..)
      (by rw [d];exact b.le)).symm.subset
  have h := D.all_shared_target hk a (D.two_sites hk a b) z
  rw [World.demand,World.gap]
  omega

theorem total_field (P : Numbering D w) (hk : 3≤k) (a : Optimal D.A k) (b : stack L=actualBook P)
    (f : ℕ → ℕ) (i : D.Area) :
    field f (P.idx i) L=∑ t ∈ D.joint i, f (D.debit i t).toNat := by
  rw [field_key,b,actualBook,Multiset.map_map]
  change (∑ t ∈ both D, contribution f (P.idx i) (record P t))=_
  have e : ((both D).filter fun t => i ∈ D.adjacentAreas t)=D.joint i := by
    ext t
    rw [mem_filter,shared_iff hk a,D.at_area,D.at_joint,and_comm]
  simp_rw [single_term]
  rw [← sum_filter,e]

theorem pays (b : Assigned P) (hk : 3≤k) (a : Optimal D.A k)
    (e : stack L=actualBook P) (i : D.Area) : cost (P.idx i) L=due p (P.idx i) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have y := assessed b hk a i
  suffices (cost (P.idx i) L:ℤ)=D.demand i by omega
  rw [cost,total_field P hk a e,Nat.cast_sum,← D.shared_debit hk l z i]
  refine sum_congr rfl ?_
  intro t m
  exact Int.toNat_of_nonneg (D.debit_range hk l z (touches m)).1

theorem runs_ok (b : Assigned P) (hk : 3≤k) (a : Optimal D.A k)
    (e : stack L=actualBook P) : screenRow p L=true := by
  apply List.all_eq_true.mpr
  intro j m
  have u : (widths p).length=p.length := List.length_map Prod.fst
  obtain ⟨i,rfl⟩ := P.full j (by rw [u];exact List.mem_range.mp m)
  have h : degree (P.idx i) L=(D.joint i).card := by
    rw [degree,total_field P hk a e]
    simp
  apply decide_eq_true
  rw [passes,P.cell,h,(labels D hk a i).2.1,pays b hk a e]
  refine ⟨rfl,card_le_card (filter_subset ..),?_,?_⟩
  · intro r
    have v := len_eq P
    exact card_pos.mpr (D.joint_exists (by omega) i)
  intro x y
  have vx := double_charge hk a i x y
  have := assessed b hk a i
  omega

end Estuary

end Hex.Honey.Books
