import Patterns.DimerPad

/-! A lifted cone has two free legs singled out. A comparison
at full length and log-concavity two legs lower give the two hypotheses
of the product lemma. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def Lifted (p h : ℕ) (us : List Grid.Corner) (X : Coeffs) :=
  ∃ Y, Cone p h (h-2) us Y ∧ X=pad Y

variable {p h l : ℕ} {us : List Grid.Corner} {X Y : Coeffs} {z : ℝ}

theorem Cone.pad (hx : Cone p h l us X) :
    Cone p h (l+2) us (Dimer.pad X) := by
  rw [Dimer.pad,Length.assoc]
  exact hx.extra.extra

theorem Lifted.base {u : Grid.Corner} (hh : 2 ≤ h) (hu : u ∈ us)
    (he : 0 ≤ u.edge) (ha : 0 ≤ u.single) (hb : 0 ≤ u.mixed) (hc : 0 ≤ u.double) :
    Lifted p h us (corner p h h u) := by
  refine ⟨_,Cone.base hu he ha hb hc,?_⟩
  rw [pad,Length.assoc,corner_extra,corner_extra,show h-2+1+1=h by omega]

theorem Lifted.add (hx : Lifted p h us X) (hy : Lifted p h us Y) :
    Lifted p h us (X+Y) := by
  obtain ⟨X,hX,rfl⟩ := hx
  obtain ⟨Y,hY,rfl⟩ := hy
  exact ⟨_,hX.add hY,(Length.add_right _ _ _).symm⟩

theorem Lifted.scale (hx : Lifted p h us X) (hz : 0 ≤ z) :
    Lifted p h us (z • X) := by
  obtain ⟨X,hX,rfl⟩ := hx
  exact ⟨_,hX.scale hz,(right_scale _ _ _).symm⟩

theorem Lifted.room (hx : Lifted p h us X) (hp : 3 ≤ p) (hh : 3 ≤ h)
    (hk : Grid.Good (Grid.turn h (h-2)) us) (hs : Grid.Good (Grid.tilt h h 0) us) :
    Room X := by
  obtain ⟨Y,hy,rfl⟩ := hx
  have ht := hy.pad
  rw [Nat.sub_add_cancel (by omega : 2 ≤ h)] at ht
  exact ⟨ht.slope hp (by omega) hs, Y,hy.kernel hp (by omega) hk,rfl⟩

theorem block_no_delay (p l : ℕ) : block p l 0 0=parts unitPart l := by
  rw [block_base,zero_mul]
  funext i
  simp [point_mul]

theorem block_step (p l m i : ℕ) :
    step p ⊛ block p l m i=block p (l+1) (m+1) i := by
  rw [step,Length.assoc,block_outer,block_inner]

theorem block_domino (p l m i : ℕ) :
    domino p ⊛ block p l m i=block p (l+2) m (i+1) := by
  rw [domino_mul,Length.assoc,Length.assoc,block_outer,block_outer,block_delay]

theorem step_block (p : ℕ) : step p=block p 1 1 0 := by
  rw [block_inner,block_no_delay,parts_one,step]

theorem domino_block (p : ℕ) : domino p=block p 2 0 1 := by
  rw [block_base,parts_two,one_mul,domino_mul]

def pair (p : ℕ) (z : ℝ) := step p ⊛ step p+z • domino p

def raised (p : ℕ) (z : ℝ) := pair p z+unitPart ⊛ step p

def altered (p : ℕ) := step p+unitPart

theorem pair_block (p : ℕ) (z : ℝ) :
    pair p z=block p 2 2 0+z • block p 2 0 1 := by
  rw [pair,domino_block]
  conv_lhs =>
    lhs
    rhs
    rw [step_block]
  rw [block_step]

theorem raised_block (p : ℕ) (z : ℝ) :
    raised p z=block p 2 2 0+z • block p 2 0 1+block p 2 1 0 := by
  rw [raised,pair_block,step_block,block_outer]

end Patterns.Weighted.Dimer
