import Patterns.ScoreThreeForms
import Patterns.ScoreTwoRows

/-!
# Literal word counts around score three

Direction I needs a fifth tiling row for the upper neighbor.
The reference parameter is left free so that the comparison can
also be made at a smaller pattern cutoff.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open First FiniteAxis SingleScore ScoreTwo

variable {Z : ℝ} (w : Family Z) (m : Model Z) {p : ℕ}

theorem five (hp : 1 ≤ p) (s n : ℕ) :
    row m p s n 5 0 =
      shifted n (s+5) 0 - 5*shifted n (s+5) p + 10*shifted n (s+5) (2*p) -
      10*shifted n (s+5) (3*p) + 5*shifted n (s+5) (4*p) - shifted n (s+5) (5*p) +
      4*m.z*(shifted n (s+3) p - 3*shifted n (s+3) (2*p) +
        3*shifted n (s+3) (3*p) - shifted n (s+3) (4*p)) +
      3*m.z^2*(shifted n (s+1) (2*p) - shifted n (s+1) (3*p)) +
      m.boundary * (shifted n (s+4) 0 - 4*shifted n (s+4) p +
        6*shifted n (s+4) (2*p) - 4*shifted n (s+4) (3*p) + shifted n (s+4) (4*p) +
        3*m.z*(shifted n (s+2) p - 2*shifted n (s+2) (2*p) + shifted n (s+2) (3*p)) +
        m.z^2*shifted n s (2*p)) := by
  rw [step m hp s n 3 0,four m hp,step m hp (s+1) n 2 (0+p)]
  simp only [step m hp _ _ 1, two m hp, one m hp,zero_add,
    show p+p=2*p by omega,show p+2*p=3*p by omega,show 2*p+p=3*p by omega,
    show 2*p+2*p=4*p by omega,show 3*p+p=4*p by omega,show 3*p+2*p=5*p by omega]
  ring

def comparison (P n : ℕ) :=
  difference P w.z (w.words n 2) (w.words n 3) (w.words n 4)

theorem formula_I (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = false) :
    comparison w P n =
      let p := w.a+w.b
      let N := n-1
      dirI P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) (N-5*p:ℕ) w.z := by
  have hr : w.model.rowShift = 1 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 1 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 1 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,five w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    dirI,pairDown,tripDown,quartDown,pair,trip,quart]

theorem formula_II (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = true) :
    comparison w P n =
      let p := w.a+w.b
      let N := n-1
      dirII P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 1 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 1 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    dirII,pair,trip,quart,lineUp,pairUp,tripUp]

theorem formula_III (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = false) :
    comparison w P n =
      let p := w.a+w.b
      let N := n
      dirIII P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    dirIII,pair,trip,quart]

theorem formula_IV (P n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    comparison w P n =
      let p := w.a+w.b
      let N := n
      dirIV P N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,
    dirIV,pairUp,tripUp,quartUp]

end Patterns.Weighted.ScoreThree
