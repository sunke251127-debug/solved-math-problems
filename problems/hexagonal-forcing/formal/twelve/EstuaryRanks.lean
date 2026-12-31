import EstuaryStubs
import EstuarySelect

/-! A cut separates any pair of areas incident with a common terminal. Thus a second terminal cannot contain that pair. In particular binary records can be chosen without repetitions. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

theorem single_port {u : D.Gate} (n : i≠j) (p : i ∈ D.adjacentAreas t)
    (q : j ∈ D.adjacentAreas t) (b : i ∈ D.adjacentAreas u)
    (c : j ∈ D.adjacentAreas u) : t=u := by
  obtain ⟨U,V,a,l,g⟩ := D.tree_cut p
  have x := ((g j t (D.at_area.mp q)).mp a).resolve_right (fun h => n h.1.symm)
  have y := (g j u (D.at_area.mp c)).mpr (.inl x)
  exact (((g i u (D.at_area.mp b)).mp y).resolve_left l).2.symm

theorem inject_gate (P : Numbering D w) {u : D.Gate}
    (d : 2≤D.numRegion t) (e : record P t=record P u) : t=u := by
  have h {i} (p : i ∈ D.adjacentAreas t) : i ∈ D.adjacentAreas u := by
    have c : (P.idx i,(D.debit i t).toNat) ∈ record P u := by
      rw [← e]
      exact (record_mem P).mpr ⟨i,p,rfl⟩
    obtain ⟨j,q,f⟩ := (record_mem P).mp c
    exact P.inj (congrArg Prod.fst f) ▸ q
  obtain ⟨i,p,j,q,n⟩ := one_lt_card.mp
    (show 1<(D.adjacentAreas t).card by rw [D.area_card];exact d)
  exact single_port n p q (h p) (h q)

variable {p : Roll} {P : Numbering D (widths p)}

theorem incidents (b : Assigned P) (s : Short k) (a : Optimal D.A k)
    (m : ℕ) (h : 2≤m) :
    ∃ L ∈ choices (D.forks m).card (stubs p m),
      stack L=(D.forks m).val.map (record P) := by
  let u := (D.forks m).val.map (record P)
  have f : ∀ x ∈ u, ∃ l ∈ stubs p m, stripKey l=x := by
    intro x v
    obtain ⟨t,y,rfl⟩ := Multiset.mem_map.mp v
    have j := (D.at_fork m).mp y
    rw [← j]
    exact actual_stub b s a (j.symm ▸ h)
  have n : u.Nodup := by
    apply Multiset.Nodup.map_on _ (D.forks m).nodup
    intro t v q _ e
    apply inject_gate P _ e
    rwa [(D.at_fork m).mp v]
  have c : u.card=(D.forks m).card := Multiset.card_map ..
  rw [← c]
  exact collect_unique stripKey n f

def lists (p : Roll) (n : ℕ) :=
  (choices n (stubs p 3)).flatMap fun t =>
    (choices (p.length-1-2*n) (stubs p 2)).map fun r => t++r

theorem graph (b : Assigned P) (s : Short k) (a : Optimal D.A k) :
    ∃ n ∈ [0,1], ∃ L ∈ lists p n, stack L=actualBook P := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have x := (D.fork_count s.1 l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  obtain ⟨B,m,f⟩ := incidents b s a 2 (by decide)
  obtain ⟨T,y,g⟩ := incidents b s a 3 (by decide)
  have u := (small_junctions s a).1
  have e := len_eq P
  rw [widths,List.length_map] at e
  have z : p.length-1-2*(D.forks 3).card=(D.forks 2).card := by omega
  refine ⟨(D.forks 3).card,?_,T++B,List.mem_flatMap.mpr
    ⟨T,y,List.mem_map.mpr ⟨B,?_,rfl⟩⟩,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  · rwa [z]
  rw [stack_append,f,g,actualBook,together,Multiset.map_add]

end Estuary

end Hex.Honey.Books
