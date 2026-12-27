import EightShort

/-! Three or four active discount factors force strict inequality.
A same-hue pair has a four-row overlap. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable {D : World} {i : D.Area} {t u v w : D.Gate}
variable {K R : Finset D.Gate}

namespace ShortEight
variable (a : D.ShortEight i)
include a

theorem three_low (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (b : u ∉ ({v,w} : Finset D.Gate)) (n : v ≠ w) (e : D.hue v.val=D.hue w.val) :
    254520 ≤ D.income (D.rows i) {u,v,w} := by
  have g := D.cash_two i n
  rw [a.1,a.2.1 _ q,a.2.1 _ r,a.2.2.1 _ q _ r n,if_pos e] at g
  have z := a.hot_bound p {v,w}
  rw [show ({v,w} : Finset D.Gate).card=2 by simp [n]] at z
  have := D.rebate_full i b
  omega

theorem three (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (b : u ∉ ({v,w} : Finset D.Gate)) (n : v ≠ w) (e : D.hue v.val=D.hue w.val) :
    D.BestCorner i {u,v,w} := by
  have g := a.three_low p q r b n e
  have k : ({u,v,w} : Finset D.Gate).card=3 := by rw [card_insert_of_notMem b];simp [n]
  have z : (Y 3 0).sum=125808 := by decide
  have y := D.two_unique (K:={u,v,w})
  rw [BestCorner,k]
  exact ⟨by omega,iff_of_false (by omega) (fun p => by have := y p;omega)⟩

theorem four (s : t ∈ D.joint i) (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (c : t ∉ ({u,v,w} : Finset D.Gate)) (b : u ∉ ({v,w} : Finset D.Gate))
    (m : t ≠ u) (n : v ≠ w) (h : D.hue t.val=D.hue u.val) (e : D.hue v.val=D.hue w.val) :
    D.BestCorner i {t,u,v,w} := by
  have g := a.three_low p q r b n e
  have f := a.agree_bound s p m h {v,w} b
  have d : ({v,w} : Finset D.Gate).card=2 := by simp [n]
  rw [d] at f
  have := D.rebate_full i c
  have k : ({t,u,v,w} : Finset D.Gate).card=4 := by
    rw [card_insert_of_notMem c,card_insert_of_notMem b,d]
  have z : (Y 4 0).sum=1570176 := by decide
  have y := D.two_unique (K:={t,u,v,w})
  rw [BestCorner,k]
  exact ⟨by omega,iff_of_false (by omega) (fun p => by have := y p;omega)⟩

theorem test (q : K ⊆ D.joint i) : D.BestCorner i K := by
  by_cases d : D.UniqueOn K
  · have b := D.two_unique d
    rcases (show K.card=0 ∨ K.card=1 ∨ K.card=2 by omega) with h|h|h
    · rw [card_eq_zero.mp h];exact a.nil
    · obtain ⟨t,rfl⟩ := card_eq_one.mp h
      exact a.one (q (mem_singleton_self _))
    obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp h
    exact a.two (q (by simp)) (q (by simp)) n
  unfold UniqueOn at d
  push Not at d
  obtain ⟨v,m,w,l,e,n⟩ := d
  let R := (K.erase v).erase w
  have y : R ⊆ D.joint i := (erase_subset ..).trans ((erase_subset ..).trans q)
  have o (u) (h : u ∈ R) : D.hue v.val ≠ D.hue u.val := by
    intro z
    have b := a.2.2.2 _ (q m) _ (q l) _ (y h) e z
    obtain ⟨u1,g⟩ := mem_erase.mp h
    exact ((b.resolve_left n).elim (fun r => (mem_erase.mp g).1 r.symm) (fun r => u1 r.symm))
  have z (u) (h : u ∈ R) (t) (p : t ∈ R) : D.hue u.val=D.hue t.val :=
    (show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (o _ h) (o _ p)
  have b (u) (h : u ∈ R) : u ∉ ({v,w} : Finset D.Gate) := by
    simp [(mem_erase.mp h).1,(mem_erase.mp (mem_erase.mp h).2).1]
  have g : K=R ∪ {v,w} := by
    rw [union_insert,union_singleton,show insert w R=K.erase v from
      insert_erase (mem_erase.mpr ⟨n.symm,l⟩),insert_erase m]
  rw [g]
  rcases a.up_to_two y z with h|⟨u,h⟩|⟨t,u,c,h⟩
  · rw [h,empty_union];exact a.two (q m) (q l) n
  · have r : u ∈ R := by simp [h]
    rw [h,singleton_union]
    exact a.three (y r) (q m) (q l) (b _ r) n e
  have r : t ∈ R := by simp [h]
  have s : u ∈ R := by simp [h]
  rw [h,insert_union,singleton_union]
  exact a.four (y r) (y s) (q m) (q l) (by simp [c,b _ r]) (b _ s) c n (z _ r _ s) e

end ShortEight
end Hex.Honey.World
