import CutTransport
import TreeRecovery

/-! Encode the proposed flows by a bit set of neighbouring area indices. Neither order on the incidences nor an order on the terminals enters the test. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

abbrev Sheet := List (ℕ × List ℕ)

def flagBit (a : Entry) := 2^a.1
def flagBits (s : Strip) := (s.map flagBit).sum
def stubBits (s : Stub) := (s.map flagBit).sum
def rate (g : Sheet) (h i : ℕ) := ((g.lookup h).getD [])[i]?.getD 0
def given (g : Sheet) (s : Strip) := s.map (fun a => rate g (flagBits s) a.1)
def account (g : Sheet) (L : Ledger) (i : ℕ) :=
  (L.map (fun s => (s.map (markAt (fun _ => rate g (flagBits s) i) i)).sum)).sum

def LegalGate (g : Sheet) (s : Strip) :=
  (given g s).sum=84*(s.length-1) ∧ ∀ v ∈ given g s, 0<v ∧ v<84

def Fits (g : Sheet) (x : Frame) :=
  (∀ s ∈ x.2, LegalGate g s) ∧
  ∀ j ∈ List.range x.1.length, account g x.2 j+atSize x.1 j+2*ports (atSize x.1 j)=84

instance legalGateDec (g : Sheet) (s : Strip) : Decidable (LegalGate g s) := by
  unfold LegalGate
  infer_instance

instance fitsDec (g : Sheet) (x : Frame) : Decidable (Fits g x) := by
  unfold Fits
  infer_instance

noncomputable def estimate (P : Numbering D w) (g : Sheet) (i : D.Area) (t : D.Gate) :=
  if t∈both D then rate g (stubBits (record P t)) (P.idx i) else 0

def payment (g : Sheet) (j : ℕ) (b : Stub) :=
  contribution (fun _ => rate g (stubBits b) j) j b

def shares (g : Sheet) (b : Stub) :=
  b.map fun a => rate g (stubBits b) a.1

theorem bits_eq (s : Strip) : stubBits (stripKey s)=flagBits s := by
  simp [stubBits,stripKey,flagBits]

theorem shares_eq (g : Sheet) (s : Strip) : shares g (stripKey s)=(given g s : Multiset ℕ) := by
  rw [shares,bits_eq]
  simp [stripKey,given]

theorem account_read (g : Sheet) (L : Ledger) (i : ℕ) :
    account g L i=((stack L).map (payment g i)).sum := by
  rw [account,stack,Multiset.map_map,Multiset.map_coe,Multiset.sum_coe]
  simp only [Function.comp_def,payment,stubBits,flagBits,contribution,stripKey,Multiset.map_coe,Multiset.sum_coe]

variable (P : Numbering D w) (g : Sheet)

theorem account_eq (h : stack L=actualBook P) (i : D.Area) :
    account g L (P.idx i)=∑ t ∈ D.split.neighbors i, estimate P g i t := by
  rw [account_read,h,actualBook,Multiset.map_map]
  change (∑ t ∈ both D, payment g (P.idx i) (record P t))=_
  have v : (both D).filter (fun t => i ∈ D.adjacentAreas t)=
      (D.split.neighbors i).filter (fun t => t∈both D) := by
    ext t
    rw [mem_filter,mem_filter,D.at_area,and_comm]
  simp only [payment,single_term,estimate]
  rw [← sum_filter,v,sum_filter]
  refine sum_congr rfl (fun t _ => ?_)
  by_cases b : t∈both D <;> simp [b]

end Sections
end Hex.Honey.Books
