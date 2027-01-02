import Patterns.ScoreThreeLengths

/-!
# Comparing two score-three gaps without division

Use the triple of counts as the interface between word enumeration
and polynomial sign tests. Its central entry is positive for every
eligible length at a positive activity.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis First FiniteAxis SingleScore ScoreTwo

structure Triple where
  lo : ℝ
  mid : ℝ
  hi : ℝ

namespace Triple

def gap (a : Triple) : ℝ := 4*(1 - a.lo*a.hi/a.mid^2)

def step (a b : Triple) : ℝ :=
  a.lo*a.hi*b.mid^2 - b.lo*b.hi*a.mid^2

theorem signs {a b : Triple} (ha : 0 < a.mid) (hb : 0 < b.mid) :
    (a.gap < b.gap ↔ 0 < a.step b) ∧ (a.gap = b.gap ↔ a.step b = 0) ∧
    (b.gap < a.gap ↔ a.step b < 0) := by
  have hm : 0 < a.mid^2*b.mid^2 := by positivity
  have he : (b.gap-a.gap)*(a.mid^2*b.mid^2) = 4*a.step b := by
    unfold gap step
    field_simp
    ring
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩⟩
  · linarith only [he,mul_pos (sub_pos.mpr h) hm]
  · exact sub_pos.mp (pos_of_mul_pos_left (by linarith only [he,h]) hm.le)
  · rw [h,sub_self,zero_mul] at he
    linarith only [he]
  · rw [h,mul_zero] at he
    exact (sub_eq_zero.mp ((mul_eq_zero_iff_right hm.ne').mp he)).symm
  · linarith only [he,mul_neg_of_neg_of_pos (sub_neg.mpr h) hm]
  exact sub_neg.mp (neg_of_mul_neg_left (by linarith only [he,h]) hm.le)

def basic (n x y v w z : ℝ) : Triple :=
  ⟨pair n x y z,trip n x y v z,quart n x y v w z⟩

def up (n x y v w z : ℝ) : Triple :=
  ⟨pairUp n x y z,tripUp n x y v z,quartUp n x y v w z⟩

variable {Z : ℝ} (w : Family Z)

def literal (n : ℕ) : Triple := ⟨w.words n 2,w.words n 3,w.words n 4⟩

theorem iii (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = false) :
    literal w n =
      let p := w.a+w.b
      basic n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) (n-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [literal,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,basic,pair,trip,quart]

theorem iv (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    literal w n =
      let p := w.a+w.b
      up n (n-p:ℕ) (n-2*p:ℕ) (n-3*p:ℕ) (n-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [literal,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s2,s3,s4,s5,s6,s7,s8,s9,up,pairUp,tripUp,quartUp]

end Triple

def Track.entries : Track → ℝ → ℝ → Triple
  | .asc, i, z => Triple.basic (10+i) (9+i) (8+i) (7+i) (6+i) z
  | .desc, i, z => Triple.up (8+i) (7+i) (6+i) (5+i) (4+i) z
  | .longer, i, z => Triple.up (18+i) (16+i) (14+i) (12+i) (10+i) z

variable {d : Track} {P i : ℕ} {c : Center} {z : ℝ}

theorem Placed.entries_eq (h : Placed d P c (d.offset+i)) (hz : 0 ≤ z) :
    Triple.literal (c.atWeight z hz) c.n = d.entries i z := by
  let w := c.atWeight z hz
  have hp : w.a+w.b = d.param := h.actual
  have hb : w.base = d.base := h.base
  have hu : w.start = d.base := h.start
  have hn := h.length
  cases d with
  | asc =>
    rw [Triple.iii w c.n c.hn hb hu,Track.entries]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.offset,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega
  | desc =>
    rw [Triple.iv w c.n c.hn hb hu,Track.entries]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.offset,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega
  | longer =>
    rw [Triple.iv w c.n c.hn hb hu,Track.entries]
    dsimp only
    rw [hp]
    norm_num [Track.origin,Track.offset,Track.param] at hn ⊢
    congr 1 <;> norm_cast <;> omega

def Track.G (d : Track) (z : ℝ) (i : ℕ) : ℝ := (d.entries i z).gap

theorem Placed.gap_eq (h : Placed d P c (d.offset+i)) (hz : 0 ≤ z) :
    c.gap z = d.G z i := by
  rw [Center.gap,h.score,Track.G,← h.entries_eq hz]
  norm_num [Triple.gap,Triple.literal,Center.atWeight,Center.row,Family.words]

theorem Track.mid_pos (d : Track) (hz : 0 < z) (i : ℕ) : 0 < (d.entries i z).mid := by
  rw [← (d.word_placed i).entries_eq hz.le]
  exact (d.word_placed i).supported hz

end Patterns.Weighted.ScoreThree
