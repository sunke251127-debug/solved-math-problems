import Patterns.LongCounts

/-! A single ordinary count example for all four orientations and
all splits of the extra pattern into two positive runs. -/

namespace Patterns.Weighted.LongRow
open FiniteRow

theorem unit_winner (w : Family) (n p g o a b J K m : ℕ) (hn : 1 ≤ n)
    (hp : w.a+w.b=p) (hp' : 2 ≤ p) (hg : n < p*(g+1))
    (ho : w.offset=o) (ha : w.model.rowShift=a)
    (hb : w.model.degreeShift=b) (hz : w.z=1)
    (hj : K ≤ J) (hv : 2*J+1 ≤ n) (hm : n < 2*(K+m)+(if w.base then 1 else 0))
    (hw : wins (value n p g o a b) J K m=true) :
    Down.Winner w n K J := by
  let f := value n p g o a b
  have eq (k : ℕ) : (f k:ℝ)=w.words n k :=
    unit_count w n p g o a b k hn hp hp' hg ho ha hb hz
  have pos (k : ℕ) (h : 0 < w.words n k) : 0 < f k := by
    rwa [← Nat.cast_pos (α:=ℝ),eq]
  have gap (k : ℕ) :
      w.gap false n k = ((k:ℝ)+1)*(1-(f (k-1):ℝ)*f (k+1)/(f k:ℝ)^2) := by
    simp only [Family.gap, Bool.false_eq_true, if_false, eq]
  have sup (k : ℕ) := (words_support w (by omega) n k hn).2
  have hjw := (sup J).mpr (by split <;> omega)
  refine ⟨hj,hjw,?_⟩
  intro k hk hk' hne
  have h := (sup k).mp hk'
  rw [gap,gap]
  exact wins_strict f J K m k hw (pos _ hjw) (pos _ hk') hk (by omega) hne

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private theorem cert_up10 :
    wins (value 420 85 4 1 1 0) 12 9 201=true := by
  decide +kernel

theorem jump_up10 (w : Family) (hp : w.a+w.b=85) (hb : w.base=true) (hs : w.start=false)
    (hz : w.z=1) : Down.Winner w 420 9 12 := by
  exact unit_winner w 420 85 4 1 1 0 12 9 201 (by decide) hp (by decide) (by decide)
    (by simp [Family.offset,hb,hs]) (by simp [Family.model,hb,hs])
    (by simp [Family.model,hb,hs]) hz (by decide) (by decide) (by rw [hb]; decide) cert_up10

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private theorem cert_down01 :
    wins (value 420 85 4 1 0 0) 14 9 202=true := by
  decide +kernel

theorem jump_down01 (w : Family) (hp : w.a+w.b=85) (hb : w.base=false) (hs : w.start=true)
    (hz : w.z=1) : Down.Winner w 420 9 14 := by
  exact unit_winner w 420 85 4 1 0 0 14 9 202 (by decide) hp (by decide) (by decide)
    (by simp [Family.offset,hb,hs]) (by simp [Family.model,hb,hs])
    (by simp [Family.model,hb,hs]) hz (by decide) (by decide) (by rw [hb]; decide) cert_down01

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private theorem cert_up01 :
    wins (value 420 85 4 0 0 0) 14 9 202=true := by
  decide +kernel

theorem jump_up01 (w : Family) (hp : w.a+w.b=85) (hb : w.base=false) (hs : w.start=false)
    (hz : w.z=1) : Down.Winner w 420 9 14 := by
  exact unit_winner w 420 85 4 0 0 0 14 9 202 (by decide) hp (by decide) (by decide)
    (by simp [Family.offset,hb,hs]) (by simp [Family.model,hb,hs])
    (by simp [Family.model,hb,hs]) hz (by decide) (by decide) (by rw [hb]; decide) cert_up01

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private theorem cert_down10 :
    wins (value 420 85 4 0 0 1) 11 9 201=true := by
  decide +kernel

theorem jump_down10 (w : Family) (hp : w.a+w.b=85) (hb : w.base=true) (hs : w.start=true)
    (hz : w.z=1) : Down.Winner w 420 9 11 := by
  exact unit_winner w 420 85 4 0 0 1 11 9 201 (by decide) hp (by decide) (by decide)
    (by simp [Family.offset,hb,hs]) (by simp [Family.model,hb,hs])
    (by simp [Family.model,hb,hs]) hz (by decide) (by decide) (by rw [hb]; decide) cert_down10

end Patterns.Weighted.LongRow
