import MinorBags

/-! Small, decidable lower certificates for treewidth. Each branch
is entered in reverse growth order. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {C : Finset α}

theorem singleton_branch (G : Net α β) (E : Finset β) (m : v ∈ A) : G.Branch A E {v} := by
  refine ⟨singleton_nonempty _,singleton_subset_iff.mpr m,?_⟩
  intro Y _ x _ a h y _ d
  rwa [(mem_singleton.mp d).trans (mem_singleton.mp a).symm]

theorem Branch.extend [DecidableEq α] (b : G.Branch A E C) (m : v ∈ A)
    (s : G.Cross E {v} C) : G.Branch A E (insert v C) := by
  refine ⟨insert_nonempty ..,insert_subset m b.sub,?_⟩
  intro Y go
  have base := b.linked Y (fun e t l r => go e t (mem_insert_of_mem l) (mem_insert_of_mem r))
  have conn : ∃ z ∈ C, Y v ↔ Y z := by
    obtain ⟨e,t,j⟩ := s
    rcases j with ⟨l,r⟩|⟨l,r⟩
    · obtain rfl := mem_singleton.mp l
      exact ⟨_,r,go e t (mem_insert_self ..) (mem_insert_of_mem r)⟩
    obtain rfl := mem_singleton.mp r
    exact ⟨_,l,(go e t (mem_insert_of_mem l) (mem_insert_self ..)).symm⟩
  obtain ⟨z,d,q⟩ := conn
  have uniform (u) (a : u ∈ insert v C) : Y u ↔ Y z := by
    rcases mem_insert.mp a with rfl|w
    · exact q
    exact ⟨fun y => base u (b.sub w) w y z (b.sub d) d,fun y => base z (b.sub d) d y u (b.sub w) w⟩
  exact fun x _ h y z _ a => (uniform z a).mpr ((uniform x h).mp y)

variable [DecidableEq α]
def growTest (G : Net α β) (A : Finset α) (E : Finset β) : List α → Bool
  | [] => false
  | [x] => decide (x ∈ A)
  | x::y::t => decide (x ∈ A) && G.growTest A E (y::t) && decide (G.Cross E {x} (y::t).toFinset)

theorem grow_sound (l : List α) (h : G.growTest A E l) : G.Branch A E l.toFinset := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    rw [List.toFinset_cons]
    cases t with
    | nil =>
      simp only [growTest,decide_eq_true_eq] at h
      simpa using singleton_branch G E h
    | cons y t =>
      rw [growTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      exact (ih h.1.2).extend h.1.1 h.2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def modelTest (G : Net α β) (A : Finset α) (E : Finset β) (n : ℕ) (f : ι → List α) :=
  (∀ i, G.growTest A E (f i)=true) ∧
  (∀ i j, i ≠ j → Disjoint (f i).toFinset (f j).toFinset) ∧
  (∀ i, n < (univ.filter (fun j => i=j ∨ G.Cross E (f i).toFinset (f j).toFinset)).card)

instance (G : Net α β) (A : Finset α) (E : Finset β) (n : ℕ) (f : ι → List α) :
    Decidable (G.modelTest A E n f) := by unfold modelTest; infer_instance

theorem model_bound [Nonempty ι] {w} (h : G.HasWidth A E w)
    (f : ι → List α) (m : G.modelTest A E n f) : n ≤ w :=
  minor_bound h (fun i => (f i).toFinset) (fun i => grow_sound _ (m.1 i)) m.2.1
    (fun i => ⟨_,m.2.2 i,fun _ a => (mem_filter.mp a).2⟩)
end Net
end Hex
