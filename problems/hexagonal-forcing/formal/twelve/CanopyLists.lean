import CanopyWalk

/-! A short program enumerates the ends of the previous construction. Each ordinary step inserts the labels five and ten. -/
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


abbrev Program := List ℕ × List (ℕ × ℕ)

def values (S : List D.Area) := S.map fun i => i.val.card

def options (w : List ℕ) := (List.range w.length).filter fun i => decide (atSize w i≠5)

def next (p : Program) (i : ℕ) : Program :=
  (p.1++[5,10],dropPair p.2 p.1.length i)

def enumerate (x z : ℕ) : ℕ → List Program
  | 0 => [(x :: List.replicate z 10,wires z)]
  | n+1 => (enumerate x z n).flatMap (fun p => (options p.1).map (next p))

theorem Center.target (c : Center D k r) (m : j ∈ D.downstream i) : j.val.card≠5 := by
  intro h
  have b := (at_five c.low c.opt).mp h
  obtain ⟨n,t,x,y,e⟩ := (D.at_downstream c.rooted.binary).mp m
  have v := c.rooted.pair_flow x y n.symm
  have l : Lower (OrderStates D.le) k := c.opt.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,g,u⟩ := D.side_totals c.low l (D.clean_min c.opt.2.2.1 c.opt.2.2.2).2.1
  have z : D.valence j t≤0 := D.hub_weight c.rooted.sep l g u
    (D.hue_port c.rooted.sep (touches y)) (D.joint_shared y) b
  omega

theorem Center.child (c : Center D k r) (m : i ∈ D.sinkSet r) : i.val.card=10 := by
  obtain ⟨y,h⟩ := D.in_sinkSet.mp m
  have u := (c.rooted.six y h).1
  have := ordinary_size c.low c.opt i (c.flat i) (by omega)
  omega

theorem Center.issue (c : Center D k r) (q : S[p]?=some u)
    (m : u ∈ D.downstream i) : p ∈ options (values S) := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp q
  rw [options,List.mem_filter]
  refine ⟨List.mem_range.mpr (by simpa [values] using l),decide_eq_true ?_⟩
  simp only [atSize,values,List.getElem?_map,q,Option.map_some,Option.getD_some]
  exact c.target m

theorem Walk.plan (c : Center D k r) (a : Walk D r n S L) (h : S.Nodup) :
    (values S,L) ∈ enumerate r.val.card (D.downstream r).card n := by
  induction a with
  | initial =>
    have v : values (D.downstream r).toList=List.replicate (D.downstream r).card 10 := by
      have u : values (D.downstream r).toList=
          (D.downstream r).toList.map (Function.const D.Area 10) :=
        List.map_congr_left fun _ t => c.child (c.rooted.root_out (Finset.mem_toList.mp t))
      rw [u,List.map_const,Finset.length_toList]
    change (r.val.card :: values (D.downstream r).toList, _) ∈ _
    rw [v,enumerate]
    exact List.mem_cons_self
  | @next n p S L i u j a e _ q t ih =>
    have x := List.nodup_append.mp h
    have y : j≠r := by
      rintro rfl
      exact x.2.2 j a.root j (by simp) rfl
    have v := (c.rooted.on_arrow (show j ∈ D.downstream i by rw [t];simp)).2.resolve_left y
    have g := (at_five c.low c.opt).mpr (D.in_hubSet.mp e).2
    rw [enumerate,List.mem_flatMap]
    refine ⟨(values S,L),ih x.1,List.mem_map.mpr ⟨p,
      c.issue q (show u ∈ D.downstream i by rw [t];simp),?_⟩⟩
    simp [values,Canopy.next,g,c.child v]

end Canopy

end Hex.Honey.Books
