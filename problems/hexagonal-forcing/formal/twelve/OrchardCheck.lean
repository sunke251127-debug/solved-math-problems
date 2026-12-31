import OrchardDomain
import OrchardDual

/-! Lower certificates use pairs of realized rows. Upper certificates check an explicit choice on all rows of a larger domain. Together they give an exact answer for every subset. -/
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

abbrev Blocker := List ℕ × List Trial
abbrev Choice := List ℕ × List ℕ

def keep (domain out : List ℕ) := domain.filter (fun k => !out.contains k)

def Reject (b : Bool) (book : ℕ → List Capsule) (n : ℕ) (z : Blocker) :=
  (∀ v ∈ z.2, ProofPair (readout b book z.1) v) ∧ search n (demands z.2)=[]

def Accept (b : Bool) (book : ℕ → List Capsule) (domain : List ℕ) (n : ℕ)
    (z : Choice) :=
  z.2.length≤n ∧ Lagoon.Enough (readout b book (keep domain z.1)) z.2.length z.2

instance (b book n z) : Decidable (Reject b book n z) := by
  unfold Reject
  infer_instance

instance (b book d n z) : Decidable (Accept b book d n z) := by
  unfold Accept
  infer_instance

def Avoid (S : Set ℕ) (X : Tests) := ¬Includes S X

theorem reject (z : Blocker) (h : Reject b book n z) (a : Available book z.1) :
    ¬Budget b (Members z.1) n := by
  rintro ⟨s,v,t⟩
  obtain ⟨u,e,_⟩ := search_complete (Lagoon.must_hit ((read_all a).mp v) h.1) t
  rw [h.2] at e
  contradiction

theorem accept (z : Choice) (h : Accept b book domain n z)
    (a : Available book (keep domain z.1)) :
    Budget b (Members (keep domain z.1)) n := by
  obtain ⟨p,w⟩ := solved h.2
  exact ⟨_,(read_all a).mpr p,w.le.trans h.1⟩

def Admitted (S : Set ℕ) := S ⊆ {k | Canopy.Eligible k}

theorem criterion {L : List Blocker} {U : List Choice} {d : ℕ}
    (a : Survey book domain)
    (p : ∀ z ∈ L, Reject b book n z)
    (q : ∀ z ∈ U, Accept b book domain n z)
    (c : branch d (L.map Prod.fst) (U.map Prod.fst)=true)
    (e : Admitted S) :
    Budget b S n ↔ Avoid S (L.map Prod.fst) := by
  constructor
  · rintro y ⟨l,t,v⟩
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp t
    have f : Available book z.1 := fun k j => a.atlas k (e (v k j))
    exact reject z (p z h) f (restrict (show Members z.1 ⊆ S from fun {_} j => v _ j) y)
  intro y
  obtain ⟨l,t,v⟩ := (Orchard.union (S:=S) c).resolve_left y
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp t
  have f : Available book (keep domain z.1) :=
    fun k j => a.atlas k ((a.list k).mp (List.mem_filter.mp j).1)
  apply restrict _ (accept z (q z h) f)
  intro k j
  have u : k ∉ z.1 := fun r => v k r j
  exact List.mem_filter.mpr ⟨(a.list k).mpr (e j),by simp [u]⟩

def Small (X : Tests) (n : ℕ) := ∀ l ∈ X, l.length≤n

instance (X n) : Decidable (Small X n) := by
  unfold Small
  infer_instance

theorem locality (x : Small X m)
    (p : ∀ T, Admitted T → (Budget b T n ↔ Avoid T X)) (e : Admitted S) :
    Budget b S n ↔ ∀ l : List ℕ, l.length≤m → Members l ⊆ S → Budget b (Members l) n := by
  refine ⟨fun a _ _ h => restrict h a,?_⟩
  intro h
  apply (p S e).mpr
  rintro ⟨l,t,v⟩
  have g : Members l ⊆ S := fun {_} j => v _ j
  exact (p _ (fun {_} j => e (g j))).mp (h l (x l t) g) ⟨l,t,fun _ j => j⟩

end Orchard

end Hex.Honey.Books
