import SkeletonMotion
import CanopyDomain

/-! Reformulate the inverse problem on drawings, eliminating the matching from both the questions and the answers. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


open Canopy Estuary.Lagoon

def Distinguishes (k : ℕ) :=
  ∀ ⦃A B : Finset Pt⦄, Optimal A k → Optimal B k →
    ((∀ m, (Shores.read A m).card=(Shores.read B m).card) ↔ Same A B)

theorem boards {A : Finset Pt} (h : Optimal A k) :
    ∃ D : World, D.A=A := by
  obtain ⟨P,e⟩ := h.2.1
  exact ⟨⟨A,P,flat_iff_holeFree.mpr h.1,e⟩,rfl⟩

theorem complete (h : 3≤k) (r : Reconstructs k) : Distinguishes k := by
  intro A B x y
  obtain ⟨D,rfl⟩ := boards x
  obtain ⟨E,rfl⟩ := boards y
  rw [graph_iff (D:=D) (E:=E) h x h y,r x y,funext_iff]
  simp_rw [Shores.exact_count (D:=D) h x,Shores.exact_count (D:=E) h y]

theorem distinct (h : 3≤k) (v : Confusion k) :
    ∃ A B, Optimal A k ∧ Optimal B k ∧
      (∀ m, (Shores.read A m).card=(Shores.read B m).card) ∧
      ¬Same A B ∧ ¬Congruent A B := by
  obtain ⟨D,E,a,b,t,r⟩ := v
  exact ⟨_,_,a,b,t,mt (graph_iff h a h b).mp r,fun e => r (intrinsic h a h b e)⟩

def Recovers (S : Set ℕ) (l : Finset ℕ) : Prop :=
  ∀ ⦃k n : ℕ⦄, k ∈ S → n ∈ S → ∀ ⦃A B : Finset Pt⦄, Optimal A k → Optimal B n →
    ((∀ m ∈ l, (Shores.read A m).card=(Shores.read B m).card) ↔ k=n ∧ Same A B)

theorem independent (hk : 3≤k) (a : Optimal A k) (hn : 3≤n) (b : Optimal B n)
    (r : Same A B) : k=n ∧ ∀ m, (Shores.read A m).card=(Shores.read B m).card := by
  obtain ⟨D,E,rfl,rfl,z⟩ := r
  exact Iso.invariant hk a hn b z

theorem recover_iff {l : Finset ℕ} : Recovers {k | Canopy.Eligible k} l ↔ Uninformed l := by
  constructor
  · intro p k n h g D E a b e
    have v : ∀ m ∈ l, (Shores.read D.A m).card=(Shores.read E.A m).card := by
      simp_rw [Shores.exact_count h.1 a,Shores.exact_count g.1 b]
      exact e
    obtain ⟨r,c⟩ := (p h g a b).mp v
    exact ⟨r,(graph_iff h.1 a g.1 b).mp c⟩
  intro p k n h g A B a b
  obtain ⟨D,rfl⟩ := boards a
  obtain ⟨E,rfl⟩ := boards b
  constructor
  · intro e
    simp_rw [Shores.exact_count (D:=D) h.1 a,Shores.exact_count (D:=E) g.1 b] at e
    obtain ⟨r,c⟩ := p (D:=D) (E:=E) h g a b e
    exact ⟨r,(graph_iff (D:=D) (E:=E) h.1 a g.1 b).mpr c⟩
  exact fun r m _ => (independent h.1 a g.1 b r.2).2 m

theorem exclude {S : Set ℕ} {l : Finset ℕ} (y : Recovers S l) (e : k ∈ S)
    (h : 3≤k) : ¬ Confusion k := by
  intro c
  obtain ⟨A,B,p,q,t,u,_⟩ := distinct h c
  exact u (((y e e p q).mp (fun m _ => t m)).2)

end Skeleton

end Hex.Honey.Books
