import Tally12

/-! Exact matrix sizes and diagonal sizes are computed from separated row segments. Individual exclusions are justified by actual collisions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def countRows (b : Bool) (L M : List Panel) :=
  (L.map fun x => (M.filter (Allowed b x)).length).sum

def countFixed (b : Bool) (L M : List Panel) :=
  (L.map fun x => ((M.filter (Allowed b x)).filter (diagonal b x)).length).sum

structure Charted (b : Bool) (L M : List Panel) (n k : ℕ) : Prop where
  exact : ∀ x ∈ L, ∀ y ∈ M, Apart x.cells.toFinset y.cells.toFinset → clearPair x y=true
  rows : countRows b L M=n
  fixed : countFixed b L M=k

theorem Charted.add {p q : ℕ} (a : Charted b L M n k) (t : Charted b N M p q) :
    Charted b (L++N) M (n+p) (k+q) := by
  have c : countRows b (L++N) M=countRows b L M+countRows b N M := by
    simp [countRows]
  have d : countFixed b (L++N) M=countFixed b L M+countFixed b N M := by
    simp [countFixed]
  exact ⟨fun _ i => (List.mem_append.mp i).elim (a.exact _) (t.exact _),
    by rw [c,a.rows,t.rows],by rw [d,a.fixed,t.fixed]⟩

theorem Charted.checked {C : List (List (ℕ × ℕ))}
    (a : certified L M C=true) (f : countRows b L M=n) (t : countFixed b L M=k) :
    Charted b L M n k :=
  ⟨fun _ i _ j => clear_of_apart a i j,f,t⟩

theorem rows_length (b : Bool) (D : List Pt) (L M : List Panel) :
    (layouts b D L M).length=countRows b L M := by
  simp [layouts,countRows,List.length_flatMap]
  rfl

theorem number_chosen (D : List Pt) (b : Bool) (L M : List Panel) (c : Bool) (f : Test)
    (p : ∀ x ∈ L, ∀ y ∈ M, Allowed b x y=true →
      chosen f (D++x.cells++y.cells)=(diagonal b x y && c)) :
    ((layouts b D L M).filter (chosen f)).length=if c then countFixed b L M else 0 := by
  induction L with
  | nil => simp [layouts,countFixed]
  | cons x L ih =>
    have t := ih (fun z u => p z (List.mem_cons_of_mem _ u))
    let X := M.filter (Allowed b x)
    have q : ((X.map (fun y => D++x.cells++y.cells)).filter (chosen f)).length=
        if c then (X.filter (diagonal b x)).length else 0 := by
      have eq : X.filter (fun y => chosen f (D++x.cells++y.cells))=
          X.filter (fun y => diagonal b x y && c) := by
        apply List.filter_congr
        intro y i
        obtain ⟨z,u⟩ := List.mem_filter.mp i
        exact p _ (List.mem_cons_self ..) _ z u
      rw [List.filter_map,List.length_map,Function.comp_def,eq]
      cases c <;> simp
    change (((X.map fun y => D++x.cells++y.cells)++layouts b D L M).filter (chosen f)).length=_
    rw [List.filter_append,List.length_append,q,t]
    cases c <;> simp [countFixed,X]

end Saddle
end Grow
end Hex.Honey
