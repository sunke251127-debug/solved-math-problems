import Patterns.SpaceProbe

/-!
# One representative for every split of the extra pattern

The integer list comparison uses the orientation, p, n and k.
To test a code we can take the entire excess on the first side.
We keep all original splits in the theorem on literal failures.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint FiniteAxis.IntPoly

variable {P K J p k i : ℕ} {b u : Bool} {c : Center}

def sample (b u : Bool) (p k i : ℕ) (hp : 5 ≤ p) (hk : 1 ≤ k) : Center :=
  ⟨b,u,p,0,position b p k i,k,by omega,by unfold position; omega,hk⟩

def entry (P K : ℕ) (b u : Bool) (p k i : ℕ) : Bool :=
  if h : 5 ≤ p ∧ P ≤ p ∧ 1 ≤ k ∧ K ≤ k then
    probe P K (sample b u p k i h.1 h.2.2.1) i
  else false

theorem entry_sound (hp : 1 ≤ P) (hk : 1 ≤ K) (hi : k ≤ J)
    (he : entry P K b u p k i = true) :
    ∃ c : Center, c.k ≤ J ∧ c.fits P K ∧ lateTest P K c = true := by
  unfold entry at he
  split at he
  · rename_i h
    let c := sample b u p k i h.1 h.2.2.1
    have hc : c.fits P K := ⟨h.2.1,h.2.2.2⟩
    exact ⟨c,hi,hc,probe_sound hp hk hc h.1 (i:=i) rfl he⟩
  contradiction

theorem sample_same (hw : 5 ≤ c.p) (hn : position c.base c.p c.k i = c.n) (P K : ℕ) :
    lateTest P K (sample c.base c.start c.p c.k i hw c.hk) = lateTest P K c := by
  simp only [lateTest,encode,sample,Center.p,Nat.add_zero,show
    position c.base (c.a+c.b) c.k i = c.n from hn]

theorem entry_complete (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hs : possible P K c) (he : lateTest P K c = true) :
    ∃ i < c.k, entry P K c.base c.start c.p c.k i = true := by
  obtain ⟨m,v,h,_⟩ := hs
  obtain ⟨hi,hn⟩ := h.code
  refine ⟨_,hi,?_⟩
  rw [entry,dif_pos (show 5 ≤ c.p ∧ P ≤ c.p ∧ 1 ≤ c.k ∧ K ≤ c.k from
    ⟨h.wide,hc.1,c.hk,hc.2⟩)]
  let d := sample c.base c.start c.p c.k (2*m+v) h.wide c.hk
  have hd : Strip d m v := ⟨h.wide,h.slots,h.side,h.room,hn.trans h.length⟩
  exact hd.probe hp hk ⟨hc.1,hc.2⟩ ((sample_same h.wide hn P K).trans he)

end Patterns.Weighted.Space
