import CutSnapshot

/-! A numerical certificate for oriented cell counts in arbitrary orders and on any numbering of the shared terminals. -/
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

theorem shared_iff (hk : 3≤k) (a : Optimal D.A k) : t ∈ both D ↔ 2≤D.numRegion t := by
  have z := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  rw [both,mem_union,D.at_fork,D.at_fork]
  omega

theorem areas (hk : 3≤k) (a : Optimal D.A k) : Nonempty D.Area :=
  D.area_non (by omega : 2≤k) (a.2.2.1 ▸ D.firm (witness_iff D.A))

def SoundGate (h : ℕ) (g : Sheet) (s : Strip) :=
  (given g s).sum=h*(s.length-1) ∧ ∀ v ∈ given g s, 0<v ∧ v<h

def FitsAt (h : ℕ) (g : Sheet) (x : Frame) :=
  (∀ s ∈ x.2, SoundGate h g s) ∧
  ∀ j ∈ List.range x.1.length, account g x.2 j+atSize x.1 j+2*ports (atSize x.1 j)=h

instance soundGateDec (h : ℕ) (g : Sheet) (s : Strip) : Decidable (SoundGate h g s) := by
  unfold SoundGate
  infer_instance

instance fitsAtDec (h : ℕ) (g : Sheet) (x : Frame) : Decidable (FitsAt h g x) := by
  unfold FitsAt
  infer_instance

variable (P : Numbering D w)

theorem gate_eq (r : stack L=actualBook P) (f : FitsAt h g (w,L)) (e : t ∈ both D) :
    (∑ i ∈ D.adjacentAreas t, estimate P g i t)=h*(D.numRegion t-1) ∧
    ∀ i ∈ D.adjacentAreas t, 0<estimate P g i t ∧ estimate P g i t<h := by
  obtain ⟨s,b,u⟩ := from_gate P r e
  obtain ⟨l,p⟩ := f.1 s b
  have a : s.length=D.numRegion t := by
    rw [← record_length P,← u,stripKey,Multiset.coe_card]
  have z : (given g s : Multiset ℕ)=(D.adjacentAreas t).val.map (fun i => estimate P g i t) :=
    ((shares_eq g s).symm.trans (by rw [u])).trans (shares_read P e)
  constructor
  · rw [a,← Multiset.sum_coe,z] at l
    exact l
  intro i h
  apply p
  apply Multiset.mem_coe.mp
  rw [z]
  exact Multiset.mem_map.mpr ⟨i,h,rfl⟩

theorem balanced (hk : 3≤k) (a : Optimal D.A k) (u : D.A.card=h) (r : stack L=actualBook P)
    (f : FitsAt h g (w,L)) : D.SideFlow (estimate P g) := by
  constructor
  · intro i t b
    rw [u]
    by_cases e : t ∈ both D
    · exact ((gate_eq P r f e).2 i b).2
    rw [estimate,if_neg e,← u]
    exact card_pos.mpr a.1.1
  · intro t
    rw [u]
    by_cases e : t ∈ both D
    · exact (gate_eq P r f e).1
    have x := mt (shared_iff hk a).mpr e
    simp [estimate,e,show D.numRegion t-1=0 by omega]
  intro i
  have b := f.2 (P.idx i) (List.mem_range.mpr (P.loc i))
  change account g L (P.idx i)+atSize w (P.idx i)+2*ports (atSize w (P.idx i))=h at b
  rw [account_eq P g r,P.cell,(labels D hk a i).2.1,add_assoc] at b
  exact b.trans u.symm

end Estuary

end Hex.Honey.Books
