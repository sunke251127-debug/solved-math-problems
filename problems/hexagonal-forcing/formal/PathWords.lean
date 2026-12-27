import TollRead

/-! An ordered list of n+1 amounts, with their sum fixed by k.
The actual area list includes one zero-fee connector between two
consecutive entries of this list. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

variable {W U : List ℕ}
namespace Charge

theorem inter_sum (W : List ℕ) : (W.intersperse 0).sum=W.sum := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    cases W with
    | nil => rfl
    | cons b W => rw [List.intersperse_cons₂,List.sum_cons,List.sum_cons,
        ih,zero_add,List.sum_cons,List.sum_cons,List.sum_cons]

theorem inter_last (z : W ≠ []) (a : ℕ) :
    (W ++ [a]).intersperse 0=W.intersperse 0 ++ [0,a] := by
  induction W with
  | nil => contradiction
  | cons b W ih =>
    cases W with
    | nil => rfl
    | cons c W =>
      rw [List.cons_append,List.cons_append,List.intersperse_cons₂,List.intersperse_cons₂]
      simp only [List.cons_append] at ih
      rw [List.cons_append,List.cons_append,ih (List.cons_ne_nil _ _)]

theorem inter_reverse (W : List ℕ) :
    W.reverse.intersperse 0=(W.intersperse 0).reverse := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    cases W with
    | nil => rfl
    | cons b W =>
      rw [List.reverse_cons,inter_last (by simp),ih,List.intersperse_cons₂,
        List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

end Charge

namespace World
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {L M : List D.Area}

def Reading (n : ℕ) (W : List ℕ) := ∃ L, D.Traversal n L ∧ L.map D.fee=W.intersperse 0

theorem Reading.backwards {D : World} (p : D.Reading n W) : D.Reading n W.reverse := by
  obtain ⟨L,b,h⟩ := p
  exact ⟨_,b.other,by rw [List.map_reverse,h,inter_reverse]⟩

theorem Reading.exact {D : World} (p : D.Reading n W) (hk : 3≤k) (a : Optimal D.A k) :
    W.length=n+1 ∧ W.sum=(k-3)%4 := by
  obtain ⟨L,b,h⟩ := p
  have sz := congrArg List.length h
  rw [List.length_map,b.size,List.length_intersperse] at sz
  refine ⟨by omega,?_⟩
  rw [← inter_sum,← h,← List.sum_toFinset D.fee b.simple,b.full,D.sum_fee hk a]

theorem interleaves (q : ∀ i, D.PathSite i) (b : D.TwoKinds)
    (l : (i::L).IsChain D.nextRegion) (f : D.isHub i=false)
    (w : L.length=2*n) : ∃ W : List ℕ, (i::L).map D.fee=W.intersperse 0 := by
  induction n generalizing i L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (l:=L) (by omega)
    subst L
    exact ⟨[D.fee i],rfl⟩
  | succ n ih =>
    match L with
    | [] => simp at w
    | [j] => simp at w;omega
    | j::r::L =>
      have k := (List.isChain_cons_cons.mp l).2
      have h := D.alternate_flag b l.rel_head
      rw [f,Bool.not_false] at h
      have z := D.alternate_flag b k.rel_head
      rw [h,Bool.not_true] at z
      have u := (q j).kind
      rw [if_pos (show j ∈ D.hubs from of_decide_eq_true h)] at u
      simp only [List.length_cons] at w
      obtain ⟨V,e⟩ := ih (List.isChain_cons_cons.mp k).2 z (by omega)
      cases V with
      | nil => simp at e
      | cons a V =>
        refine ⟨D.fee i::a::V,?_⟩
        rw [List.map_cons,List.map_cons,u,e,List.intersperse_cons₂]

theorem reading_of_traversal (hk : 7≤k) (a : Optimal D.A k) (q : ∀ i, D.PathSite i)
    (b : D.Traversal n L) : ∃ W : List ℕ, L.map D.fee=W.intersperse 0 := by
  have z := b.size
  cases L with
  | nil => simp at z
  | cons i L =>
    obtain ⟨_,_,p⟩ := D.first_block hk a q b
    rw [List.length_cons] at z
    exact D.interleaves (n:=n) q (D.path_kinds (by omega) a q) b.linear p (by omega)

theorem has_reading (hk : 7≤k) (a : Optimal D.A k) (q : ∀ i, D.PathSite i) :
    ∃ W : List ℕ, D.Reading ((k-3)/4) W := by
  obtain ⟨_,_,b,i,j,L,_,_,_,_,d,e,u,v⟩ := D.ordered_path hk a q
  have l : D.Traversal ((k-3)/4) (i::L) :=
    ⟨d,e,by rw [List.length_cons,u],D.route_chain v⟩
  obtain ⟨W,g⟩ := D.reading_of_traversal hk a q l
  exact ⟨W,_,l,g⟩

theorem read_word (s : SingleSix) (v : BigTests) (hk : 7≤k) (a : Optimal D.A k)
    (q : ∀ i, D.PathSite i) (b : D.Reading ((k-3)/4) W) :
    frequency D.A=readFull (W.intersperse 0) := by
  obtain ⟨L,u,e⟩ := b
  rw [← e]
  exact D.read_cost hk a q (D.size_rates s v hk a q) (by omega) u

end World
end Hex.Honey
