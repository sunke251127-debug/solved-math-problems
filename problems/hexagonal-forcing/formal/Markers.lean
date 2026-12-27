import Signal

/-! Columns with a single cell persist. A reversal must make the
same choice of linear part at every such column. -/
namespace Hex.Honey.Charge
open Series Finset
variable {A C : Finset Pt} {P : Plate} {i : Fin 6} {w d l : ℤ} {p : Pt} {b : Bool}

def Marked (A : Finset Pt) := ∀ p, single A p → p.1 ≤ -3 ∧ prior A p
def Allows (A : Finset Pt) (b : Bool) := ∀ p, single A p → nextPair A p b

theorem center_iff (g : MoreTile P i) (a : Framed A w d l) (h : -P.w<p.1) :
    single (P.put A) p ↔ p=center P := by
  obtain ⟨_,_,_,_,_,u,v,_⟩ := g.check
  have y : single (P.put A) p ↔ single P.body p := by
    rw [single,single,head a h]
    exact and_congr_right (fun _ => ⟨fun k q m e => k q ((head a (h.trans_eq e.symm)).mpr m) e,
      fun k q m e => k q ((head a (h.trans_eq e.symm)).mp m) e⟩)
  rw [y]
  exact ⟨fun h => v _ h.1 h,fun h => h.symm ▸ u⟩

theorem old_iff (g : MoreTile P i) (h : p.1 ≤ 0) :
    single (P.put A) (p-P.exit) ↔ single A p := by
  rw [single,single,g.check.1.tail h]
  apply and_congr_right
  intro _
  constructor
  · intro k q m e
    apply sub_left_inj.mp
    exact k _ ((g.check.1.tail (e.trans_le h)).mpr m) (by simp [e])
  intro k q m e
  have d : (q+P.exit).1=p.1 := by simp only [Prod.fst_sub] at e; simp [e]
  have u := k _ ((g.check.1.tail (d.trans_le h)).mp (by simpa)) d
  exact eq_sub_of_add_eq u

theorem Marked.put (x : Marked A) (g : MoreTile P i) (a : Framed A w d (-1)) :
    Marked (P.put A) := by
  intro p u
  have big := g.check.2.2.2.1
  by_cases v : -P.w < p.1
  · rw [(center_iff g a v).mp u]
    refine ⟨by simp only [center];omega,mem_put.mpr (.inr ?_),mem_put.mpr (.inr ?_)⟩
    · simpa [center,Plate.exit,show 3-P.w+ -3+P.w=0 by omega] using a.last
    simpa [center,Plate.exit,show 3-P.w+ -3+P.w=0 by omega] using a.bottom
  have z : (p+P.exit).1 ≤ 0 := by simp only [Prod.fst_add,Plate.exit];omega
  obtain ⟨d,h,t⟩ := x (p+P.exit) ((old_iff g z).mp (by simpa using u))
  exact ⟨by omega,mem_put.mpr (.inr (by rwa [add_right_comm])),
    mem_put.mpr (.inr (by rwa [add_right_comm]))⟩

theorem Allows.head (g : MoreTile P i) (a : Framed A w d l) (s : Allows (P.put A) b) :
    pureTag i b := by
  have h : -P.w < (center P).1 := by simp only [center];omega
  have y := s (center P) ((center_iff g a h).mpr rfl)
  apply g.check.2.2.2.2.2.2.2 b
  have left (j : ℤ) : center P+(3,j) ∈ P.put A ↔ center P+(3,j) ∈ P.body :=
    Series.head a (by simp only [Prod.fst_add];omega)
  cases b <;> simpa only [nextPair,Bool.false_eq_true,if_false,if_true,left] using y

theorem Allows.tail (g : MoreTile P i) (x : Marked A) (s : Allows (P.put A) b) : Allows A b := by
  intro p h
  have z := (x p h).1
  have y := s (p-P.exit) ((old_iff g (by omega)).mpr h)
  have carry (j : ℤ) : p-P.exit+(3,j) ∈ P.put A ↔ p+(3,j) ∈ A := by
    rw [sub_add_eq_add_sub,g.check.1.tail (by simp only [Prod.fst_add];omega)]
  cases b <;> simpa only [nextPair,Bool.false_eq_true,if_false,if_true,carry] using y

namespace Atlas
variable (D : Atlas 0)

theorem marked (W : Signal 0) : Marked (D.draw W) := by
  induction W with
  | beginAt i =>
    intro p h
    exact ((D.first.spec i).check.2.2.2.2.1 rfl _ h.1 h).elim
  | add i W ih => exact ih.put (D.step.spec i) (D.geometry W).1

theorem pure_of_allowed {W : Signal 0} (s : Allows (D.draw W) b) : W.pure b := by
  induction W with
  | beginAt _ => trivial
  | add i W ih => exact ⟨s.head (D.step.spec i) (D.geometry W).1,
      ih (s.tail (D.step.spec i) (D.marked W))⟩

end Atlas
end Hex.Honey.Charge
