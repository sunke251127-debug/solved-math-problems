import Patterns.SpaceStable

/-!
# At most k lengths per column and an integer comparison at each

The code is twice the middle degree plus the side bit. Only a tie
in the comparison of the slopes requires the full polynomial test.
The two pattern splits with the same total use the same lists.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint FiniteAxis.IntPoly Filter

variable {P K m v i : ℕ} {c : Center}

def position (b : Bool) (p k i : ℕ) :=
  2*k+(if b then 1 else 0)+(p-2)*(i/2)+(p-4+i%2)

theorem base_shift (c : Center) :
    c.k+degreeShift c+(c.k+rowShift c) = 2*c.k+(if c.base then 1 else 0) := by
  cases hb : c.base <;> cases hs : c.start <;> simp [degreeShift,rowShift,hb,hs] <;> omega

theorem Strip.code (h : Strip c m v) :
    2*m+v < c.k ∧ position c.base c.p c.k (2*m+v) = c.n := by
  have hv := h.side
  have hs := h.slots
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  refine ⟨by omega,?_⟩
  rw [position,show (2*m+v)/2=m by omega,show (2*m+v)%2=v by omega,← base_shift c,h.length]

def compareAt (P K : ℕ) (c : Center) (m v : ℕ) : Bool :=
  let a := threshold c m v
  let b := pressure P K c m v
  if a < b then true else if a = b then lateTest P K c else false

theorem Strip.compare_iff (h : Strip c m v) (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) :
    compareAt P K c m v = true ↔ lateTest P K c = true := by
  simp only [compareAt]
  rcases lt_trichotomy (threshold c m v) (pressure P K c m v) with ht|ht|ht
  · rw [if_pos ht]
    exact iff_of_true rfl ((permanent hp).mp (h.wins hp hk hc ht).frequently).2
  · rw [if_neg (not_lt.mpr ht.ge),if_pos ht]
  rw [if_neg (not_lt.mpr ht.le),if_neg ht.ne']
  exact ⟨fun he => by cases he,fun he =>
    (ht.not_ge (h.needed hp ((permanent hp).mpr ⟨hc,he⟩))).elim⟩

def probe (P K : ℕ) (c : Center) (i : ℕ) : Bool :=
  if 2*(i/2)+3 ≤ c.k+rowShift c ∧ 2 ≤ c.p-4+i%2 then compareAt P K c (i/2) (i%2)
  else false

theorem probe_sound (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hw : 5 ≤ c.p)
    (hn : position c.base c.p c.k i = c.n) (he : probe P K c i = true) :
    lateTest P K c = true := by
  unfold probe at he
  split at he
  · rename_i hg
    have hs : Strip c (i/2) (i%2) := ⟨hw,hg.1,by omega,hg.2,by rw [base_shift]; exact hn.symm⟩
    exact (hs.compare_iff hp hk hc).mp he
  contradiction

theorem Strip.probe (h : Strip c m v) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (he : lateTest P K c = true) :
    Space.probe P K c (2*m+v) = true := by
  have hv := h.side
  rw [Space.probe,show (2*m+v)/2=m by omega,show (2*m+v)%2=v by omega,if_pos ⟨h.slots,h.room⟩]
  exact (h.compare_iff hp hk hc).mpr he

end Patterns.Weighted.Space
