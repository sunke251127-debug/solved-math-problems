import PollenSharp
import PathRestrict

/-! Making more answer positions unavailable cannot improve the optimal bill. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}

variable {L U : List ℕ} {x y z : ℕ}

theorem hide_bill (b : L ⊆ U) (p : Scale) (t : Plan) :
    bill p L (t.hide U)=bill p U t := by
  simp only [bill,paid,Plan.hidden b]

theorem hide_wall (b : L ⊆ U) (v : Wall U t h) :
    Wall L (t.hide U) h := by
  have w := (time_iff (L:=U) (t:=t) (d:=h)).mpr v
  apply (time_iff (L:=L) (t:=t.hide U) (d:=h)).mp
  intro i m
  rw [Plan.hidden b]
  exact w i m

theorem hide_answers (b : L ⊆ U) (c : Answers p U t) :
    Answers p L (t.hide U) := by
  rw [answers_iff] at c ⊢
  intro i m
  rw [Plan.hidden b]
  exact c i m

theorem Limit.hide (l : Limit p L d x y z) (b : L ⊆ U) : Limit p U d x y z := by
  intro t h c w
  have g := l (t.hide U) h (hide_answers b c) (hide_wall b w)
  rw [hide_bill b,Plan.first_hide] at g
  exact g

theorem Sharp.lower_unrestricted (v : Sharp p L d x y z) (t : Plan) (a : Answers p L t) :
    z≤bill p L t ∧ (bill p L t=z → t.first=some p.best) := by
  obtain ⟨h,b⟩ := always L t
  have s : Wall L t (h+d+2) := fun A l => (b A l).trans (by omega)
  have r : quote d x y z (h+d+2)=z := by simp [quote,show ¬h+d+2≤d by omega,show ¬h+d+2≤d+1 by omega]
  have f := ((v.exact_cost _ _).mp ⟨t,a,s,le_refl _⟩).2
  rw [r] at f
  exact ⟨f,fun e => v.first t _ a s (e.trans r.symm)⟩

def BestDepth (p : Scale) (L : List ℕ) (w h : ℕ) :=
  Feasible p L h w ∧ ∀ k, Feasible p L k w → h≤k

theorem Sharp.one_later (v : Sharp p L d x z z) (e : z<x) :
    BestDepth p L z (d+1) := by
  constructor
  · apply (v.exact_cost _ _).mpr
    simp [quote]
  intro k f
  obtain ⟨u,g⟩ := (v.exact_cost _ _).mp f
  unfold quote at g
  split at g <;> omega

theorem Sharp.two_later (v : Sharp p L d x y z) (e : z<x) (f : z<y) :
    BestDepth p L z (d+2) := by
  constructor
  · apply (v.exact_cost _ _).mpr
    unfold quote
    split_ifs <;> omega
  intro k g
  obtain ⟨u,w⟩ := (v.exact_cost _ _).mp g
  unfold quote at w
  split_ifs at w <;> omega

end Books.Sections.Policy.Pollen
end Hex.Honey
