import EstuaryBridge
import TrineOne

/-! In the short range a ternary junction belongs to residue one. Its undepleted contact has positive defect. This eliminates four spurious rows. -/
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

def Screen (x : Frame) : Prop :=
  ∀ s ∈ x.2, s.length=3 → ∃ e ∈ s, e.2=0 ∧ 0<defect (atSize x.1 e.1)

instance (x : Frame) : Decidable (Screen x) := by
  unfold Screen
  infer_instance

theorem necessary (z : Short k) (a : Optimal D.A k) (y : Realizes D x) : Screen x := by
  obtain ⟨P,e⟩ := y
  intro s m l
  obtain ⟨t,_,w⟩ := from_strip P e m
  have v : D.numRegion t=3 := by
    rw [← record_length P,← w,stripKey,Multiset.coe_card,l]
  have j := (D.at_fork 3).mpr v
  have u := D.fork_min z.1 a ⟨t,j⟩
  have q : k%4=1 := by
    unfold Short at z
    omega
  obtain ⟨i,d,r⟩ := D.ternary_root z.1 a j
  have g := (D.residue_one_profile trine_tables z.1 a d q j).2.2.2.2.1
  have f : (P.idx i,(D.debit i t).toNat) ∈ record P t :=
    (record_mem P).mpr ⟨i,D.at_area.mpr (D.at_joint.mp r).1,rfl⟩
  rw [← w,stripKey,Multiset.mem_coe] at f
  refine ⟨_,f,?_,?_⟩
  · change (D.debit i t).toNat=0
    rw [World.debit,g]
    decide
  change 0<defect (atSize x.1 (P.idx i))
  rw [P.cell,(labels D z.1 a i).2.2]
  exact d

def narrow (C : List Capsule) : List Capsule :=
  C.filter (fun b => decide (Screen b.1))

theorem reduced {C : List Capsule} (s : Short k) (u : Covers k (C.map Prod.fst)) :
    Covers k ((narrow C).map Prod.fst) := by
  intro D a
  obtain ⟨x,i,r⟩ := u a
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp i
  exact ⟨_,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨l,decide_eq_true (necessary s a r)⟩,rfl⟩,r⟩

theorem narrowed_sound {C : List Capsule} (v : ∀ b ∈ C, Sound k h b) :
    ∀ b ∈ narrow C, Sound k h b :=
  fun b l => v b (List.mem_filter.mp l).1

end Estuary

end Hex.Honey.Books
