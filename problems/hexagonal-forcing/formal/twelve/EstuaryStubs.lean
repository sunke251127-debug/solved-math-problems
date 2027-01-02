import EstuaryGate

/-! Bound the alphabet before selecting terminals. An area with no debit can never supply one, and a five-cell hub cannot receive a shared port for free. -/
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

def allowable (p : Roll) (i d : ℕ) : Prop :=
  d≤due p i ∧ (atSize (widths p) i=5 → 1≤d)

instance (p : Roll) (i d : ℕ) : Decidable (allowable p i d) := by
  unfold allowable
  infer_instance

def entries (p : Roll) : List Entry :=
  (List.range p.length).flatMap fun i =>
    ([0,1].filter fun d => decide (allowable p i d)).map (i,·)

def possibleStrip (p : Roll) (m : ℕ) (s : Strip) : Prop :=
  (s.map Prod.fst).Nodup ∧ (s.map Prod.snd).sum+1=m ∧
    (m=3 → ∃ e ∈ s, 0<defect (atSize (widths p) e.1))

instance (p : Roll) (m : ℕ) (s : Strip) : Decidable (possibleStrip p m s) := by
  unfold possibleStrip
  infer_instance

def stubs (p : Roll) (m : ℕ) : Ledger :=
  (draw m (entries p)).filter fun s => decide (possibleStrip p m s)

theorem item (b : Assigned P) (s : Short k) (a : Optimal D.A k) (h : 2≤D.numRegion t)
    (u : Entry) (v : u ∈ record P t) : u ∈ entries p := by
  obtain ⟨i,q,rfl⟩ := (record_mem P).mp v
  obtain ⟨_,l,f⟩ := bounded s a q h
  have m := (P.loc i).trans_eq (show (widths p).length=p.length from List.length_map Prod.fst)
  refine List.mem_flatMap.mpr ⟨P.idx i,List.mem_range.mpr m,List.mem_map.mpr
    ⟨(D.debit i t).toNat,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,rfl⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  rw [allowable,P.cell]
  exact ⟨below_due b s.1 a q,by omega⟩

theorem debit_count (P : Numbering D w) (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    ((record P t).map Prod.snd).sum+1=D.numRegion t := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have q := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have z := D.terminal_debit hk l q t
  rw [record,Multiset.map_map]
  change (∑ i ∈ D.adjacentAreas t,(D.debit i t).toNat)+1=D.numRegion t
  have m : ∑ i ∈ D.adjacentAreas t, ((D.debit i t).toNat:ℤ) =
      ∑ i ∈ D.adjacentAreas t, D.debit i t :=
    sum_congr rfl fun _ h => Int.toNat_of_nonneg (D.debit_range hk l q h).1
  rw [← Nat.cast_sum] at m
  omega

theorem actual_stub (b : Assigned P) (z : Short k) (a : Optimal D.A k) (h : 2≤D.numRegion t) :
    ∃ s ∈ stubs p (D.numRegion t), stripKey s=record P t := by
  obtain ⟨s,l,e⟩ := collect (item b z a h)
  rw [record_length] at l
  refine ⟨s,List.mem_filter.mpr ⟨l,decide_eq_true ?_⟩,e⟩
  refine ⟨?_,?_,?_⟩
  · have c := unique_indices P t
    rw [← e,Multiset.map_coe] at c
    exact Multiset.coe_nodup.mp c
  · have c := debit_count P z.1 a t
    rwa [← e,Multiset.map_coe,Multiset.sum_coe] at c
  intro v
  obtain ⟨i,d,r⟩ := D.ternary_root z.1 a ((D.at_fork 3).mpr v)
  have f : (P.idx i,(D.debit i t).toNat) ∈ record P t :=
    (record_mem P).mpr ⟨i,D.at_area.mpr (D.at_joint.mp r).1,rfl⟩
  rw [← e,Multiset.mem_coe] at f
  refine ⟨_,f,?_⟩
  change 0<defect (atSize (widths p) (P.idx i))
  rw [P.cell,(labels D z.1 a i).2.2]
  exact d

end Estuary

end Hex.Honey.Books
