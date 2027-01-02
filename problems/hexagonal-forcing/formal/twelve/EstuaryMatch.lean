import EstuaryView
import EstuaryNarrow

/-! Identify an exact weighted tree using a partial lower bound on the histogram, with an independently certified optimal drawing. -/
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

variable {b : Capsule} {C : List Capsule} {L : List View} {U : List Pt}

def Occurs (k : ℕ) (b : Capsule) :=
  ∃ D : World, Optimal D.A k ∧ Realizes D b.1

def Isolates (C : List Capsule) (b : Capsule) (l : List ℕ) :=
  ∀ c ∈ C, (∀ m ∈ l, l.count m ≤ c.2.2.count m) → c.1=b.1

instance (C b l) : Decidable (Isolates C b l) := by
  unfold Isolates
  infer_instance

theorem select_frame (z : Covers k (C.map Prod.fst)) (a : Optimal D.A k) :
    ∃ b ∈ C, Realizes D b.1 := by
  obtain ⟨x,m,v⟩ := z a
  obtain ⟨b,p,rfl⟩ := List.mem_map.mp m
  exact ⟨b,p,v⟩

theorem identify (hk : 3≤k) (u : H k=h) (z : Covers k (C.map Prod.fst))
    (g : ∀ c ∈ C, Sound k h c) (a : Optimal U.toFinset k)
    (i : Harbors.Indexed U n) (f : ∀ v ∈ L, View.Test U.toFinset n v)
    (p : (L.map View.anchor).Nodup) (e : Isolates C b (View.sizes L))
    (v : D.A=U.toFinset) : Realizes D b.1 := by
  have d : Optimal D.A k := v.symm ▸ a
  obtain ⟨c,t,r⟩ := select_frame z d
  have l : c.1=b.1 := by
    apply e c t
    intro m _
    rw [← read_table hk d (d.2.2.2.trans u) r (g _ t) m]
    exact View.observe hk d v i f p m
  rw [← l]
  exact r

theorem occurrence (hk : 3≤k) (a : Optimal A k)
    (p : ∀ ⦃D : World⦄, D.A=A → Realizes D b.1) : Occurs k b := by
  obtain ⟨D,e,_⟩ := Harbors.Good.world (A:=A) ⟨k,hk,a⟩
  exact ⟨D,e.symm ▸ a,p e⟩

end Estuary

end Hex.Honey.Books
