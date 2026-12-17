import Patterns.LengthMinimum

/-! Interval support in the number of parts. No assumption on
finite support is needed. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s t u n i : ℕ}

theorem Kernel.extend_one (hm : Kernel m) (hs : 1 ≤ s)
    (hn : 0 < parts m s n) (hi : 0 < m i) : 0 < parts m (s+1) (i+n) :=
  (convolve_pos_iff hm.nn (hm.factors s hs).reg.nn).mpr ⟨i,n,rfl,hi,hn⟩

theorem Kernel.parts_interval (hm : Kernel m) (hs : 1 ≤ s)
    (hst : s ≤ t) (htu : t ≤ u)
    (hl : 0 < parts m s n) (hr : 0 < parts m u n) : 0 < parts m t n := by
  have ht := hs.trans hst
  have hx : ∃ a, 0 < m a := by
    by_contra! h
    have he : m = 0 := funext fun a => le_antisymm (h a) (hm.nn _)
    obtain _|k := s
    · omega
    simp [parts,convolve,he] at hl
  obtain ⟨a,ha⟩ := hx
  have hb (k : ℕ) (hk : s ≤ k) : ∃ v, n ≤ v ∧ 0 < parts m k v := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨n,le_rfl,hl⟩
    | succ k hsk ih =>
      obtain ⟨v,hv,hp⟩ := ih
      exact ⟨a+v,by omega,hm.extend_one (hs.trans hsk) hp ha⟩
  have hc (k : ℕ) (hk : t ≤ k) (j : ℕ) (hj : 0 < parts m k j) :
      ∃ v, v ≤ j ∧ 0 < parts m t v := by
    induction k,hk using Nat.le_induction generalizing j with
    | base => exact ⟨j,le_rfl,hj⟩
    | succ k htk ih =>
      obtain ⟨i,b,he,_,hp⟩ := (convolve_pos_iff hm.nn
        (hm.factors k (ht.trans htk)).reg.nn).mp hj
      obtain ⟨v,hv,hp⟩ := ih b hp
      exact ⟨v,by omega,hp⟩
  obtain ⟨x,hx,hp⟩ := hb t hst
  obtain ⟨y,hy,hq⟩ := hc u htu n hr
  exact (hm.factors t ht).reg.between hq hp hy hx

theorem Kernel.bottom (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s) :
    0 < parts m s s := by
  induction s,hs using Nat.le_induction with
  | base => simpa only [parts_one] using h
  | succ s hs ih =>
    simpa only [add_comm 1 s] using hm.extend_one hs ih h

theorem Kernel.down (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : 0 < parts m s n) (hl : s ≤ i) (hu : i ≤ n) :
    0 < parts m s i :=
  (hm.factors s hs).reg.between (hm.bottom h hs) hn hl hu

theorem Kernel.next (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : 0 < parts m s n) (hi : s+1 ≤ i) (hu : i ≤ n+1) :
    0 < parts m (s+1) i :=
  hm.down h (by omega) (hm.extend_one hs hn h) hi (by omega)

end Patterns.Length
