import EstuaryExtent

/-! One language for a prescribed order, a testing menu usable for every order, and testing an unlabelled drawing whose order is unknown. -/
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

namespace Lagoon
variable {s : Finset ℕ} {Y : Tests} {V : List Tests} {u v : List ℕ} {C : List Capsule}


def Decodes (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ ⦃D E : World⦄, Optimal D.A k → Optimal E.A k →
    (∀ m ∈ s, tally D m=tally E m) → CommonTree D E

def Band (k : ℕ) := 3≤k ∧ k≤13

def Portable (s : Finset ℕ) := ∀ k, Band k → Decodes k s

def Blind (s : Finset ℕ) : Prop :=
  ∀ ⦃k n : ℕ⦄, Band k → Band n → ∀ ⦃D E : World⦄, Optimal D.A k → Optimal E.A n →
    (∀ m ∈ s, tally D m=tally E m) → k=n ∧ CommonTree D E

def Splits (B : Tests) (s : Finset ℕ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, (∀ m ∈ s, u.count m=v.count m) → histogram u=histogram v

def Decides (V : List Tests) (s : Finset ℕ) : Prop := ∀ B ∈ V, Splits B s

theorem single (a : Catalog k C) : Decodes k s ↔ Splits (sample C) s := by
  constructor
  · intro t u r v h e
    obtain ⟨D,p,d⟩ := (a.exact_rows _).mpr ⟨u,r,rfl⟩
    obtain ⟨E,q,f⟩ := (a.exact_rows _).mpr ⟨v,h,rfl⟩
    rw [← d,← f]
    apply (a.full p q).mp
    apply t p q
    intro m i
    rw [d,f]
    exact e m i
  intro t D E p q e
  obtain ⟨u,r,d⟩ := (a.exact_rows _).mp ⟨D,p,rfl⟩
  obtain ⟨v,h,f⟩ := (a.exact_rows _).mp ⟨E,q,rfl⟩
  apply (a.full p q).mpr
  rw [← d,← f]
  exact t u r v h (fun m i => by rw [← d,← f] at e;exact e m i)

variable {book : ℕ → List Capsule} {orders : List ℕ}

def Tables (book : ℕ → List Capsule) (orders : List ℕ) :=
  (∀ k, k ∈ orders ↔ Band k) ∧ ∀ k, Band k → Catalog k (book k)

def series (book : ℕ → List Capsule) (orders : List ℕ) :=
  orders.map (fun k => sample (book k))

theorem known (h : Tables book orders) :
    Portable s ↔ Decides (series book orders) s := by
  constructor
  · intro t L a
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp a
    have v := (h.1 k).mp m
    exact (single (h.2 k v)).mp (t k v)
  intro z k m
  exact (single (h.2 k m)).mpr (z _ (List.mem_map.mpr ⟨k,(h.1 k).mpr m,rfl⟩))

theorem pick (h : Tables book orders) {l : List ℕ} (m : l ∈ (series book orders).flatten) :
    ∃ k, Band k ∧ ∃ D : World, Optimal D.A k ∧ tally D=histogram l := by
  obtain ⟨L,u,v⟩ := List.mem_flatten.mp m
  obtain ⟨k,p,rfl⟩ := List.mem_map.mp u
  have a := (h.1 k).mp p
  exact ⟨k,a,((h.2 k a).exact_rows _).mpr ⟨l,v,rfl⟩⟩

theorem project (h : Tables book orders) (u : Band k) (a : Optimal D.A k) :
    ∃ l ∈ (series book orders).flatten, histogram l=tally D := by
  obtain ⟨l,t,e⟩ := ((h.2 k u).exact_rows _).mp ⟨D,a,rfl⟩
  exact ⟨l,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨k,(h.1 k).mpr u,rfl⟩,t⟩,e⟩

theorem unknown (h : Tables book orders) :
    Blind s ↔ Splits (series book orders).flatten s := by
  constructor
  · intro z u r v t e
    obtain ⟨k,i,D,a,d⟩ := pick h r
    obtain ⟨n,j,E,b,f⟩ := pick h t
    obtain ⟨rfl,q⟩ := z i j a b (fun m y => by rw [d,f];exact e m y)
    rw [← d,← f]
    exact ((h.2 k i).full a b).mp q
  intro z k n i j D E a b e
  obtain ⟨u,r,d⟩ := project h i a
  obtain ⟨v,t,f⟩ := project h j b
  have g : tally D=tally E := by
    rw [← d,← f]
    exact z u r v t (fun m y => by rw [← d,← f] at e;exact e m y)
  have q := identify_order i.1 a j.1 b g
  subst n
  exact ⟨rfl,((h.2 k i).full a b).mpr g⟩

theorem once : Decides [Y] s ↔ Splits Y s := by
  simp [Decides]

end Lagoon

end Estuary

end Hex.Honey.Books
