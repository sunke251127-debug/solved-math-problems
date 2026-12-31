import CutTests

/-! Lower bound and classification of equality for a family of allowed counters. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

def Found (C : Tests) (l : List ℕ) := ∃ u ∈ C, ∀ m ∈ u, m ∈ l
def Good (n : ℕ) (ban u : List ℕ) := u.Nodup ∧ u.length=n ∧
  (∀ m ∈ u, m ∉ ban) ∧ (album.map (probe u)).Nodup

instance foundDec (C : Tests) (l : List ℕ) : Decidable (Found C l) := by
  unfold Found
  infer_instance

instance goodDec (n : ℕ) (ban u : List ℕ) : Decidable (Good n ban u) := by
  unfold Good
  infer_instance

variable {s : Finset ℕ} {ban u : List ℕ} {C : Tests} {n : ℕ} {ts : List Trial}

theorem wins (h : Good n ban u) :
    Resolves u.toFinset ∧ Avoids u.toFinset ban ∧ u.toFinset.card=n :=
  ⟨resolves_of_nodup h.2.2.2,fun m a => h.2.2.1 m (List.mem_toFinset.mp a),
    (List.toFinset_card_of_nodup h.1).trans h.2.1⟩

theorem narrow (t : ∀ r ∈ ts, Sound ban r)
    (q : ∀ z ∈ search n (demands ts), Found C z)
    (g : ∀ z ∈ C, Good n ban z)
    (d : Discriminates s) (av : Avoids s ban) (a : s.card≤n) :
    ∃ z ∈ C, s=z.toFinset := by
  obtain ⟨l,h,b⟩ := search_complete (meets_all d av t) a
  obtain ⟨z,w,f⟩ := q l h
  have e := (wins (g z w)).2.2
  refine ⟨z,w,(eq_of_subset_of_card_le ?_ (a.trans_eq e.symm)).symm⟩
  intro m p
  exact b (List.mem_toFinset.mpr (f m (List.mem_toFinset.mp p)))

def Sharp (n : ℕ) (ban : List ℕ) (C : Tests) :=
  ∀ s : Finset ℕ, (Resolves s ∧ Avoids s ban ∧ s.card≤n) ↔
    (s.card=n ∧ ∃ z ∈ C, s=z.toFinset)

theorem sharp (t : ∀ r ∈ ts, Sound ban r)
    (q : ∀ z ∈ search n (demands ts), Found C z)
    (g : ∀ z ∈ C, Good n ban z) : Sharp n ban C := by
  intro s
  constructor
  · rintro ⟨r,av,b⟩
    obtain ⟨z,w,rfl⟩ := narrow t q g (necessary r) av b
    exact ⟨(wins (g z w)).2.2,z,w,rfl⟩
  rintro ⟨c,z,w,rfl⟩
  exact ⟨(wins (g z w)).1,(wins (g z w)).2.1,c.le⟩

end Sections
end Hex.Honey.Books
