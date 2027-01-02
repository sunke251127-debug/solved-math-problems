import EstuarySplit
import EstuaryRanks
import EstuaryDetect

/-! Join the local charge and connectivity checks into a coverage theorem. It is enough to tabulate one representative of each possible weighted tree. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

variable {p : Roll} {R : List Frame}

def accounts (p : Roll) (n : ℕ) (z : List Ticket) :=
  (lists p n).filter (screenRow p)=z.map Prod.fst

instance (p : Roll) (n : ℕ) (z : List Ticket) : Decidable (accounts p n z) := by
  unfold accounts
  infer_instance

def Cleared (k : ℕ) (R : List Frame) (p : Roll) (n : ℕ) :=
  ∀ L ∈ lists p n, screenRow p L=true →
  ∀ ⦃D : World⦄, Optimal D.A k → ∀ P : Numbering D (widths p), stack L=actualBook P →
    ∃ x ∈ R, Realizes D x

theorem certified {z : List Ticket} (hk : 3≤k) (h : accounts p n z)
    (g : ∀ x ∈ z, test R (widths p) x) : Cleared k R p n := by
  intro L a b D d P e
  have j : L ∈ (lists p n).filter (screenRow p) := List.mem_filter.mpr ⟨a,b⟩
  rw [show _=z.map Prod.fst from h] at j
  obtain ⟨⟨w,u,f⟩,m,rfl⟩ := List.mem_map.mp j
  exact of_ticket (u:=u) (S:=f) P hk d e (g _ m)

theorem completeness (s : Short k) {F : List Roll}
    (h : possible k=F) (g : ∀ p ∈ F, Cleared k R p 0 ∧ Cleared k R p 1) :
    Covers k R := by
  intro D a
  obtain ⟨p,j,P,b⟩ := assigned s.1 a
  rw [h] at j
  obtain ⟨n,q,L,m,e⟩ := graph b s a
  have r : Cleared k R p n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact (g _ j).1
    exact (g _ j).2
  exact r _ m (runs_ok b s.1 a e) a P e

end Estuary

end Hex.Honey.Books
