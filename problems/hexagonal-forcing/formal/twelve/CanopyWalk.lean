import CanopyRoot

/-! Starting at the exceptional star, add an untreated ordinary hub incident with a visited target. Repetitions of targets are provisionally allowed. -/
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
variable {L : List (ℕ × ℕ)} {p : ℕ}


def wires (m : ℕ) : List (ℕ × ℕ) := (List.range m).map fun j => (0,j+1)

def dropPair (L : List (ℕ × ℕ)) (m p : ℕ) :=
  L ++ [(m,p),(m,m+1)]

inductive Walk (D : World) (r : D.Area) : ℕ → List D.Area → List (ℕ × ℕ) → Prop
  | initial : Walk D r 0 (r :: (D.downstream r).toList) (wires (D.downstream r).card)
  | next {n p S L i u j} : Walk D r n S L → i ∈ D.hubSet r → i ∉ S →
      S[p]?=some u → D.downstream i={u,j} →
      Walk D r (n+1) (S ++ [i,j]) (dropPair L S.length p)

namespace Walk

theorem root (a : Walk D r n S L) : r ∈ S := by
  induction a with
  | initial => exact List.mem_cons_self
  | next _ _ _ _ _ ih => exact List.mem_append_left _ ih

theorem lengths (a : Walk D r n S L) :
    S.length=1+(D.downstream r).card+2*n ∧ L.length+1=S.length := by
  induction a with
  | initial => simp [wires,add_comm]
  | next _ _ _ _ _ ih =>
    simp only [dropPair,List.length_append,List.length_cons,List.length_nil]
    omega

theorem used (a : Walk D r n S L) : n≤(S.toFinset ∩ D.hubSet r).card := by
  induction a with
  | initial => exact Nat.zero_le _
  | @next n p S L i u j a m f _ _ ih =>
    have e : insert i (S.toFinset ∩ D.hubSet r) ⊆ (S++[i,j]).toFinset ∩ D.hubSet r := by
      refine insert_subset (mem_inter.mpr ⟨List.mem_toFinset.mpr (by simp),m⟩) ?_
      exact fun x t => mem_inter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp (mem_inter.mp t).1)),(mem_inter.mp t).2⟩
    have h := card_le_card e
    rw [card_insert_of_notMem (fun h => f (List.mem_toFinset.mp (mem_inter.mp h).1))] at h
    omega

end Walk

def Reached (S : List D.Area) (L : List (ℕ × ℕ)) (i : D.Area) :=
  ∀ j ∈ D.downstream i, ∃ t ∈ L, S[t.1]?=some i ∧ S[t.2]?=some j

theorem Reached.extend {T : List D.Area} (h : Reached S L i) (m p : ℕ) :
    Reached (S++T) (dropPair L m p) i := by
  intro j r
  obtain ⟨e,v,a,b⟩ := h j r
  refine ⟨e,List.mem_append_left _ v,?_,?_⟩
  · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).choose]
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).choose]

theorem Walk.reached (s : D.Rooted r) (a : Walk D r n S L) (v : i ∈ S) : Reached S L i := by
  induction a generalizing i with
  | initial =>
    rcases List.mem_cons.mp v with h|h
    · subst i
      intro j y
      obtain ⟨p,q⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr y)
      refine ⟨(0,p.val+1),List.mem_map.mpr ⟨p.val,List.mem_range.mpr ?_,rfl⟩,rfl,?_⟩
      · simpa using p.isLt
      simp only [List.getElem?_cons_succ]
      exact List.getElem?_eq_some_iff.mpr ⟨p.isLt,q⟩
    intro j m
    rw [s.sink_out (s.root_out (Finset.mem_toList.mp h))] at m
    exact (notMem_empty _ m).elim
  | @next n p S L h u j a t f b e ih =>
    have old {x} (w : x ∈ S) : Reached (S++[h,j]) (dropPair L S.length p) x :=
      (ih w).extend _ _
    rcases List.mem_append.mp v with x|x
    · exact old x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with d|d
    · subst h
      intro z l
      rw [e,mem_insert,mem_singleton] at l
      have q : (S++[i,j])[S.length]?=some i := by simp
      rcases l with rfl|rfl
      · exact ⟨(S.length,p),by simp [dropPair],q,by
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).choose];exact b⟩
      exact ⟨(S.length,S.length+1),by simp [dropPair],q,by simp⟩
    subst j
    have y : i ∈ D.downstream h := by rw [e];simp
    rcases (s.on_arrow y).2 with rfl|g
    · exact old a.root
    intro z l
    rw [s.sink_out g] at l
    exact (notMem_empty _ l).elim

end Canopy

end Hex.Honey.Books
