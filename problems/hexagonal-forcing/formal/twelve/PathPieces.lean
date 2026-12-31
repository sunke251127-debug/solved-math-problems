import PathCode12

/-! Edge choices from the two directed forms of a five-area path. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem long_choice (a : Optimal D.A 12) (s : D.Rooted r)
    (w : h ∈ D.hubSet r) (l : D.downstream h={j,i}) (p : i ∈ D.sinkSet r)
    (x : (D.joint i).card≤1) :
    ∃ t, Nonempty (D.Leg j t 0 D.StandardSix) ∧ t ∈ D.joint h ∧ j≠h := by
  obtain ⟨g,t,u,v,_⟩ := (D.at_downstream s.binary).mp
    (show j ∈ D.downstream h by rw [l];simp)
  refine ⟨t,D.make_long12 a s w g.symm v u ?_,u,g⟩
  intro b m n
  rw [l,mem_insert,mem_singleton] at m
  rw [m.resolve_left n]
  exact ⟨p,x⟩

theorem far_choice (z : D.Binary) (f : D.downstream h={j,i}) (g : i≠j)
    (d : (D.joint h).card=2) (w : (D.joint i).card≤1) :
    ∃ u, ∃ y : D.FarLeg j u, y.hub=h ∧ y.tip=i ∧
      u ∈ D.zeroPorts y.hub ∧ y.post ∈ D.zeroPorts y.hub := by
  obtain ⟨l,u,x,b,v⟩ := (D.at_downstream z).mp (show j ∈ D.downstream h by rw [f];simp)
  exact ⟨u,D.second_leg z x b v l (by rw [f];simp) g d w⟩

theorem arms_distinct (s : D.Binary) (a : D.Leg j t 0 D.StandardSix) (y : D.FarLeg j u)
    (x : t ∈ D.joint h) (n : j≠h) (f : h≠y.hub) : t≠u := by
  rintro rfl
  exact f ((D.other_unique s a.link x n.symm).symm.trans
    (D.other_unique s y.link y.inner y.diff))

theorem triple_ne (l : ({i,j,h} : Finset D.Area).card=3) :
    j≠i ∧ h≠i ∧ j≠h := by
  have p (x y : D.Area) : ({x,y} : Finset D.Area).card≤2 :=
    (card_insert_le _ _).trans (by simp)
  have w (x y : D.Area) (z : ({i,j,h} : Finset D.Area) ⊆ {x,y}) : False := by
    have := (card_le_card z).trans (p x y)
    omega
  refine ⟨fun e => w i h ?_,fun e => w i j ?_,fun e => w i j ?_⟩
  · rw [e]
    simp
  · rw [e]
    simp [insert_subset_iff]
  rw [e]
  simp

end Hex.Honey.World
