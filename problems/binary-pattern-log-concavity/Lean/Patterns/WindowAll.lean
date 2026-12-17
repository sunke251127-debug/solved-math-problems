import Patterns.WindowWords

/-! No upper bound on the length, all split points and all weights. -/

noncomputable section
namespace Patterns.Weighted.Window

def allFrom (b s : Bool) (p : ℕ) (hp : 1 ≤ p) : Box :=
  ⟨b,s,p,p,hp,le_rfl,0,1,le_rfl,zero_le_one,le_rfl⟩

theorem allFrom_iff (b s : Bool) (p : ℕ) (hp : 1 ≤ p) (w : Family) :
    (allFrom b s p hp).accepts w ↔ w.base=b ∧ w.start=s ∧ p ≤ w.a+w.b := by
  simp [Box.accepts,allFrom,w.hz,w.hz']

def classConstant (b s : Bool) (p : ℕ) (hp : 1 ≤ p) (useDegree : Bool) (K : ℕ) :=
  (allFrom b s p hp).best useDegree K

theorem allFrom_sInf (b s : Bool) (p : ℕ) (hp : 1 ≤ p)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), (w.base=b ∧ w.start=s ∧ p ≤ w.a+w.b) ∧
      1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ Box.region w n k ∧ x = w.gap useDegree n k} =
      classConstant b s p hp useDegree K := by
  simpa only [allFrom_iff, Nat.zero_le, true_and] using
    (allFrom b s p hp).words_sInf useDegree K hK 0

theorem three_up : classConstant true false 1 le_rfl false 1 = 7/8 := by
  norm_num [classConstant,allFrom,Box.best,Box.near,Box.low,Box.weight,Box.clip,Box.two,
    Box.shift,Family.best,Family.correction,Family.model,cutoff,column,scale,gamma,mass,det]

theorem three_down : classConstant false true 1 le_rfl false 1 = 3/4 := by
  norm_num [classConstant,allFrom,Box.best,Box.near,Box.low,Box.weight,Box.clip,Box.two,
    Box.shift,Family.best,Family.correction,Family.model,cutoff,column,scale,gamma,mass,det]

theorem four_all (b s : Bool) :
    classConstant b s 2 (by decide) false 1 =
      (if b then (if s then 1/3 else 47/49) else (if s then 45/49 else 3/4)) := by
  cases b <;> cases s <;>
    norm_num [classConstant,allFrom,Box.best,Box.near,Box.low,Box.weight,Box.two,
      Box.shift,Family.best,Family.correction,Family.model,cutoff,column,scale,gamma,mass,det]

end Patterns.Weighted.Window
