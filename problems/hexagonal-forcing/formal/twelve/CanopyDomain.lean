import EstuaryWidth
import CanopyName

/-! Fixed tests over every order at which reconstruction is possible. In the second interpretation the order is itself part of the answer. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


open Estuary.Lagoon Sections
variable {s : Finset ℕ} {book : ℕ → List Capsule} {orders : List ℕ}

def Eligible (k : ℕ) := 3≤k ∧ Admissible k

def Informed (s : Finset ℕ) := ∀ k, Eligible k → Decodes k s

def Uninformed (s : Finset ℕ) : Prop :=
  ∀ ⦃k n : ℕ⦄, Eligible k → Eligible n → ∀ ⦃D E : World⦄,
    Optimal D.A k → Optimal E.A n →
    (∀ m ∈ s, tally D m=tally E m) → k=n ∧ CommonTree D E

structure Survey (book : ℕ → List Capsule) (orders : List ℕ) : Prop where
  list : ∀ k, k ∈ orders ↔ Eligible k
  atlas : ∀ k, Eligible k → Catalog k (book k)

namespace Survey

theorem informed (h : Survey book orders) :
    Informed s ↔ Decides (series book orders) s := by
  constructor
  · intro t L a
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp a
    have v := (h.list k).mp m
    exact (single (h.atlas k v)).mp (t k v)
  intro z k m
  exact (single (h.atlas k m)).mpr (z _ (List.mem_map.mpr ⟨k,(h.list k).mpr m,rfl⟩))

theorem included (h : Survey book orders) {l : List ℕ} :
    l ∈ (series book orders).flatten →
    ∃ k, Eligible k ∧ ∃ D : World, Optimal D.A k ∧ tally D=histogram l := by
  intro m
  obtain ⟨L,u,v⟩ := List.mem_flatten.mp m
  obtain ⟨k,p,rfl⟩ := List.mem_map.mp u
  have a := (h.list k).mp p
  exact ⟨k,a,((h.atlas k a).exact_rows _).mpr ⟨l,v,rfl⟩⟩

theorem full (h : Survey book orders) (u : Eligible k) (a : Optimal D.A k) :
    ∃ l ∈ (series book orders).flatten, histogram l=tally D := by
  obtain ⟨l,t,e⟩ := ((h.atlas k u).exact_rows _).mp ⟨D,a,rfl⟩
  exact ⟨l,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨k,(h.list k).mpr u,rfl⟩,t⟩,e⟩

theorem unknown (h : Survey book orders) :
    Uninformed s ↔ Decides [(series book orders).flatten] s := by
  rw [once]
  constructor
  · intro z u r v t e
    obtain ⟨k,i,D,a,d⟩ := h.included r
    obtain ⟨n,j,E,b,f⟩ := h.included t
    obtain ⟨rfl,q⟩ := z i j a b (fun m y => by rw [d,f];exact e m y)
    rw [← d,← f]
    exact ((h.atlas k i).full a b).mp q
  intro z k n i j D E a b e
  obtain ⟨u,r,d⟩ := h.full i a
  obtain ⟨v,t,f⟩ := h.full j b
  have g : tally D=tally E := by
    rw [← d,← f]
    exact z u r v t (fun m y => by rw [← d,← f] at e;exact e m y)
  have q := identify_order i.1 a j.1 b g
  subst n
  exact ⟨rfl,((h.atlas k i).full a b).mpr g⟩

end Survey

end Canopy

end Hex.Honey.Books
