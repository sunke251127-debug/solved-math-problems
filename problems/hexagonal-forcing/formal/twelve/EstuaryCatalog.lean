import EstuaryMatch
import CutHitting

/-! Exact incidence classification: every row is realized and every optimal system belongs to exactly one of the listed weighted trees. -/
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

variable {C : List Capsule} {l : List ℕ}

structure Catalog (k : ℕ) (C : List Capsule) : Prop where
  low : 3≤k
  cover : Covers k (C.map Prod.fst)
  sound : ∀ b ∈ C, Sound k (H k) b
  exists_row : ∀ b ∈ C, Occurs k b
  separate : ∃ l, (C.map (probe l)).Nodup

def TreeCount (k n : ℕ) :=
  ∃ F : Fin n → World, (∀ i, Optimal (F i).A k) ∧
    ∀ ⦃D : World⦄, Optimal D.A k → ∃! i : Fin n, CommonTree (F i) D

def sample (C : List Capsule) : Tests := C.map (fun b => b.2.2)

def histogram (l : List ℕ) (m : ℕ) := l.count m

def Represents (k : ℕ) (B : Tests) : Prop := ∀ f : ℕ → ℕ,
  (∃ D : World, Optimal D.A k ∧ tally D=f) ↔ (∃ b ∈ B, histogram b=f)

namespace Catalog
variable {b c : Capsule}

theorem read (g : Catalog k C) (a : Optimal D.A k)
    (m : b ∈ C) (r : Realizes D b.1) : tally D=histogram b.2.2 :=
  funext (read_table g.low a a.2.2.2 r (g.sound b m))

theorem inj (g : Catalog k C) (m : b ∈ C) (p : c ∈ C)
    (e : histogram b.2.2=histogram c.2.2) : b=c := by
  obtain ⟨l,d⟩ := g.separate
  exact List.inj_on_of_nodup_map d m p (List.map_inj_left.mpr fun j _ => congrFun e j)

theorem unique (g : Catalog k C) (a : Optimal D.A k)
    (m : b ∈ C) (r : Realizes D b.1) (p : c ∈ C) (v : Realizes D c.1) : b=c :=
  g.inj m p ((g.read a m r).symm.trans (g.read a p v))

theorem exact_rows (g : Catalog k C) : Represents k (sample C) := by
  intro f
  constructor
  · rintro ⟨D,a,rfl⟩
    obtain ⟨b,m,r⟩ := select_frame g.cover a
    exact ⟨_,List.mem_map.mpr ⟨b,m,rfl⟩,(g.read a m r).symm⟩
  rintro ⟨v,t,rfl⟩
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp t
  obtain ⟨D,a,r⟩ := g.exists_row b m
  exact ⟨D,a,g.read a m r⟩

theorem size (g : Catalog k C) : TreeCount k C.length := by
  have p : ∀ i : Fin C.length, Occurs k (C.get i) :=
    fun i => g.exists_row _ (List.get_mem _ _)
  unfold Occurs at p
  choose F a r using p
  refine ⟨F,a,?_⟩
  intro D b
  obtain ⟨v,m,w⟩ := select_frame g.cover b
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  refine ⟨i,share (r i) w,?_⟩
  intro j e
  have h : C.get j=C.get i := g.unique b (List.get_mem _ _) (retitle e (r j))
    (List.get_mem _ _) w
  obtain ⟨l,d⟩ := g.separate
  exact (d.of_map _).get_inj_iff.mp h

theorem full (g : Catalog k C) : Reconstructs k := by
  obtain ⟨l,d⟩ := g.separate
  exact (detectable g.low rfl g.cover g.sound d).2

end Catalog

end Estuary

end Hex.Honey.Books
