import PathLedger12

/-! Both columns have the right labels. A misplaced entry would be found in the opposite column by coverage, contradicting the disjointness of the two lists. -/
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

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


open World

variable {pages : List PathPage} {d : Bool → ℕ}

def PathCover (pages : List PathPage) :=
  ∀ b A, Class12 (pathKind b) A → Within (pages.flatMap fun x => x.series.stock b) A

theorem path_count (u : ∀ p ∈ pages, PageProof V₁ V₂ p)
    (v : (pages.map PathPage.center).Nodup)
    (n : ∀ b, (pages.map (fun p => p.series.amount b)).sum=d b)
    (h : PathCover pages) (b : Bool) :
    CountsClasses (Class12 (pathKind b)) (d b) := by
  have r := joinPages u v n
  let M := PathSeries.sum PathPage.series pages d
  have w : Roster (Class12 (pathKind b)) (M.stock b) := by
    refine ⟨?_,r.apart b,h b⟩
    intro E i
    obtain ⟨p,j,t⟩ := List.mem_flatMap.mp i
    have f := ((u p j).center b E t).1
    cases b
    · rcases f with a|a
      · exact a
      obtain ⟨J,k,q⟩ := h true E.toFinset a
      exact (r.cross E i J k q.symm).elim
    rcases f with a|a
    · obtain ⟨J,k,q⟩ := h false E.toFinset a
      exact (r.cross J k E i q).elim
    exact a
  exact w.number (fun e x => e.class12 x) (r.size b)

theorem both_paths (u : ∀ p ∈ pages, PageProof V₁ V₂ p)
    (v : (pages.map PathPage.center).Nodup)
    (x : (pages.map (fun p => p.series.amount false)).sum=n)
    (y : (pages.map (fun p => p.series.amount true)).sum=k)
    (h : PathCover pages) :
    CountsClasses (Class12 .path6) n ∧ CountsClasses (Class12 .end8) k := by
  let d := fun b : Bool => if b then k else n
  have g : ∀ b, (pages.map (fun p => p.series.amount b)).sum=d b := by
    intro b
    cases b
    · exact x
    exact y
  exact ⟨path_count u v g h false,path_count u v g h true⟩

end Saddle
end Grow
end Hex.Honey
