import SkeletonDomain

/-! An arbitrary set of possible orders. The same fixed indices are used throughout. A true label means that the order is supplied to the decoder. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Orchard
open Sections Estuary Estuary.Lagoon Canopy Skeleton
variable {S T : Set ℕ} {l w domain : List ℕ} {book : ℕ → List Capsule}
  {s : Finset ℕ} {b : Bool} {n m : ℕ} {X Y : Tests}

def Members (l : List ℕ) : Set ℕ := {k | k ∈ l}

def Labelled (S : Set ℕ) (s : Finset ℕ) := ∀ k ∈ S, Decodes k s

def Works (b : Bool) (S : Set ℕ) (s : Finset ℕ) :=
  if b then Labelled S s else Recovers S s

def Budget (b : Bool) (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, Works b S s ∧ s.card ≤ n

theorem shrink (t : S ⊆ T) (p : Works b T s) : Works b S s := by
  cases b
  · change Recovers T s at p
    change Recovers S s
    exact fun _ _ h g => p (t h) (t g)
  change Labelled T s at p
  change Labelled S s
  exact fun k e => p k (t e)

theorem restrict (t : S ⊆ T) (p : Budget b T n) : Budget b S n := by
  obtain ⟨s,h,w⟩ := p
  exact ⟨s,shrink t h,w⟩

def readout (b : Bool) (book : ℕ → List Capsule) (l : List ℕ) : List Tests :=
  if b then series book l else [(series book l).flatten]

def Available (book : ℕ → List Capsule) (l : List ℕ) : Prop :=
  ∀ k ∈ l, Catalog k (book k)

theorem read_one (a : Available book l) :
    Labelled (Members l) s ↔ Decides (series book l) s := by
  constructor
  · intro g L h
    obtain ⟨k,t,rfl⟩ := List.mem_map.mp h
    exact (single (a k t)).mp (g k t)
  exact fun g k t => (single (a k t)).mpr (g _ (List.mem_map.mpr ⟨k,t,rfl⟩))

theorem row (a : Available book l) (h : w ∈ (series book l).flatten) :
    ∃ k ∈ l, ∃ D : World, Optimal D.A k ∧ tally D=histogram w := by
  obtain ⟨L,u,v⟩ := List.mem_flatten.mp h
  obtain ⟨k,p,rfl⟩ := List.mem_map.mp u
  exact ⟨k,p,((a k p).exact_rows _).mpr ⟨w,v,rfl⟩⟩

theorem pick_row (a : Available book l) (h : k ∈ l) (r : Optimal D.A k) :
    ∃ w ∈ (series book l).flatten, histogram w=tally D := by
  obtain ⟨w,t,e⟩ := ((a k h).exact_rows _).mp ⟨D,r,rfl⟩
  exact ⟨w,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨k,h,rfl⟩,t⟩,e⟩

theorem read_any (a : Available book l) :
    Recovers (Members l) s ↔ Decides [(series book l).flatten] s := by
  rw [once]
  constructor
  · intro z u r v t e
    obtain ⟨k,i,D,p,d⟩ := row a r
    obtain ⟨n,j,E,q,f⟩ := row a t
    have x := (a k i).low
    have y := (a n j).low
    have m : ∀ w ∈ s, (Shores.read D.A w).card=(Shores.read E.A w).card := by
      intro w h
      rw [Shores.exact_count x p,Shores.exact_count y q,d,f]
      exact e w h
    obtain ⟨rfl,c⟩ := (z i j p q).mp m
    rw [← d,← f]
    exact ((a k i).full p q).mp ((graph_iff x p y q).mp c)
  intro z k n i j A B p q
  obtain ⟨D,rfl⟩ := boards p
  obtain ⟨E,rfl⟩ := boards q
  have x := (a k i).low
  have y := (a n j).low
  constructor
  · intro e
    obtain ⟨u,r,d⟩ := pick_row a i p
    obtain ⟨v,t,f⟩ := pick_row a j q
    have g : tally D=tally E := by
      rw [← d,← f]
      apply z u r v t
      intro w h
      have u := e w h
      rw [Shores.exact_count x p,Shores.exact_count y q,← d,← f] at u
      exact u
    have v := identify_order x p y q g
    subst n
    exact ⟨rfl,(graph_iff x p y q).mpr (((a k i).full p q).mpr g)⟩
  exact fun r w _ => (independent x p y q r.2).2 w

theorem read_all (a : Available book l) :
    Works b (Members l) s ↔ Decides (readout b book l) s := by
  cases b
  · exact read_any a
  exact read_one a

end Orchard

end Hex.Honey.Books
