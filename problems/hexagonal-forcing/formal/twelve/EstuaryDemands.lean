import EstuaryUnify
import CutSelection

/-! Short separating lists are optimal among all finite sets of coordinates, including arbitrarily large ones. -/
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


variable {Q : Tests} {T : List Trial} {l : List ℕ}

def ProofPair (V : List Tests) (p : Trial) :=
  (∃ a ∈ V, p.1 ∈ a ∧ p.2.1 ∈ a) ∧
  (∃ m ∈ p.2.2, p.1.count m ≠ p.2.1.count m) ∧
  ∀ m ∈ p.1 ++ p.2.1, m ∈ p.2.2 ∨ p.1.count m=p.2.1.count m

def Observe (l u : List ℕ) := l.map (histogram u)

def Enough (V : List Tests) (n : ℕ) (l : List ℕ) :=
  l.length=n ∧ l.Nodup ∧ ∀ a ∈ V, (a.map (Observe l)).Nodup

instance (V p) : Decidable (ProofPair V p) := by
  unfold ProofPair
  infer_instance
instance (V n l) : Decidable (Enough V n l) := by
  unfold Enough
  infer_instance

theorem hits_one (a : Decides V s) (t : ProofPair V (u,v,l)) :
    ∃ m ∈ l, m ∈ s := by
  obtain ⟨⟨b,y,i,j⟩,⟨m,_,z⟩,w⟩ := t
  by_contra! q
  apply z
  apply congrFun (a b y u i v j _) m
  intro x h
  by_cases c : x ∈ u++v
  · exact (w x c).resolve_left (fun b => q x b h)
  simp only [List.mem_append,not_or] at c
  rw [List.count_eq_zero_of_not_mem c.1,List.count_eq_zero_of_not_mem c.2]

theorem must_hit (a : Decides V s) (p : ∀ t ∈ T, ProofPair V t) :
    Sections.Meets s (demands T) := by
  intro l h
  obtain ⟨⟨u,v,l⟩,t,rfl⟩ := List.mem_map.mp h
  exact hits_one a (p _ t)

theorem solved (a : Enough V n l) : Decides V l.toFinset ∧ l.toFinset.card=n := by
  refine ⟨?_,(List.toFinset_card_of_nodup a.2.1).trans a.1⟩
  intro b h u i v j e
  have q : Observe l u=Observe l v :=
    List.map_inj_left.mpr fun m t => e m (List.mem_toFinset.mpr t)
  exact congrArg histogram (List.inj_on_of_nodup_map (a.2.2 b h) i j q)

def Optimum (P : Finset ℕ → Prop) (n : ℕ) (Q : Tests) : Prop :=
  ∀ s : Finset ℕ, (P s ∧ s.card≤n) ↔ (s.card=n ∧ ∃ l ∈ Q, s=l.toFinset)

theorem determine (p : ∀ t ∈ T, ProofPair V t)
    (q : ∀ z ∈ search n (demands T), Found Q z)
    (g : ∀ l ∈ Q, Enough V n l) : Optimum (Decides V) n Q := by
  intro s
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,v,w⟩ := search_complete (must_hit a p) b
    obtain ⟨l,m,t⟩ := q x v
    have c := (solved (g l m)).2
    have e : l.toFinset=s := by
      apply eq_of_subset_of_card_le _ (b.trans_eq c.symm)
      exact fun j y => w (List.mem_toFinset.mpr (t j (List.mem_toFinset.mp y)))
    exact ⟨e ▸ c,l,m,e.symm⟩
  rintro ⟨b,l,m,rfl⟩
  exact ⟨(solved (g l m)).1,b.le⟩

theorem rephrase {P R : Finset ℕ → Prop} (a : Optimum P n Q)
    (h : ∀ s, R s ↔ P s) : Optimum R n Q := by
  intro s
  rw [h]
  exact a s

theorem smallest {P : Finset ℕ → Prop} (a : Optimum P n Q)
    (m : l ∈ Q) (w : l.toFinset.card=n) : IsLeast {d : ℕ | ∃ s, P s ∧ s.card=d} n := by
  refine ⟨⟨l.toFinset,((a _).mpr ⟨w,l,m,rfl⟩).1,w⟩,?_⟩
  rintro j ⟨s,t,rfl⟩
  by_contra! e
  exact e.ne ((a _).mp ⟨t,e.le⟩).1

end Lagoon

end Estuary

end Hex.Honey.Books
