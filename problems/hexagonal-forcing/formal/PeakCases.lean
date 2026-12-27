import PeakRule

/-! Uniform scaling for all peak sizes. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate} {scale : ℕ}

def PeakCorner (i : D.Area) (scale : ℕ) (K : Finset D.Gate) :=
  2*scale*(Y K.card 0).sum ≤ D.income (D.rows i) K ∧
    (D.income (D.rows i) K=2*scale*(Y K.card 0).sum ↔ D.UniqueOn K)

namespace Peak
variable {D} (a : D.Peak i scale)
include a

theorem hot_bound (p : t ∈ D.joint i) (K : Finset D.Gate) :
    D.income (D.hot i t) K ≤ (16*scale)*14^K.card := by
  simpa only [a.2.1 t p] using D.income_max (D.hot i t) K

theorem agree_bound (p : t ∈ D.joint i) (q : u ∈ D.joint i) (n : t ≠ u)
    (m : D.hue t.val=D.hue u.val) (K : Finset D.Gate) (b : u ∉ K) :
    D.income (D.hot i t) (insert u K) ≤ (180*scale)*14^K.card := by
  have r := D.rebate_one (i:=i) (show D.hot i t ⊆ D.rows i from filter_subset ..) u
  rw [a.2.1 _ p,a.2.2.1 t p u q n,if_pos m] at r
  have e : D.income (D.hot i t) {u}=180*scale := by omega
  rw [← e,income,income,sum_mul]
  apply sum_le_sum
  intro s _
  rw [D.low_step b,show ({u} : Finset D.Gate)=insert u ∅ from rfl,D.low_step (notMem_empty u)]
  simp only [show D.lowWeight ∅ s=1 by simp [lowWeight],mul_one]
  exact Nat.mul_le_mul_left _ (D.low_max K s)

theorem up_to_two (q : K ⊆ D.joint i)
    (h : ∀ u ∈ K, ∀ v ∈ K, D.hue u.val=D.hue v.val) :
    K=∅ ∨ (∃ v, K={v}) ∨ ∃ v w, v ≠ w ∧ K={v,w} := by
  rcases lt_or_ge 1 K.card with m|m
  · obtain ⟨u,b,v,c,n⟩ := one_lt_card.mp m
    refine .inr (.inr ⟨_,_,n,Subset.antisymm ?_
      (insert_subset b (singleton_subset_iff.mpr c))⟩)
    intro w d
    have y := a.2.2.2 _ (q b) _ (q c) _ (q d) (h _ b _ c) (h _ b _ d)
    exact mem_insert.mpr ((y.resolve_left n).imp Eq.symm (fun e => mem_singleton.mpr e.symm))
  rcases (show K.card=0 ∨ K.card=1 by omega) with b|b
  · exact .inl (card_eq_zero.mp b)
  exact .inr (.inl (card_eq_one.mp b))

theorem nil : D.PeakCorner i scale ∅ := by
  rw [PeakCorner,D.cash,a.1,card_empty]
  have h : (Y 0 0).sum=64 := by decide
  rw [h]
  exact ⟨by omega,iff_of_true (by omega) (by simp [UniqueOn])⟩

theorem one (p : t ∈ D.joint i) : D.PeakCorner i scale {t} := by
  have g := D.cash_one i t
  rw [a.1,a.2.1 _ p] at g
  rw [PeakCorner,card_singleton]
  have : (Y 1 0).sum=808 := by decide
  rw [this]
  exact ⟨by omega,iff_of_true (by omega) (by simp [UniqueOn])⟩

variable (pos : 0 < scale)
include pos

theorem two (p : u ∈ D.joint i) (q : v ∈ D.joint i) (n : u ≠ v) : D.PeakCorner i scale {u,v} := by
  have g := D.cash_two i n
  rw [a.1,a.2.1 _ p,a.2.1 _ q,a.2.2.1 _ p _ q n] at g
  rw [PeakCorner,show ({u,v} : Finset D.Gate).card=2 by simp [n]]
  have h : D.UniqueOn {u,v} ↔ D.hue u.val ≠ D.hue v.val := by
    refine ⟨fun f e => n (f _ (by simp) _ (by simp) e),fun b => ?_⟩
    simp [UniqueOn,b,Ne.symm b]
  rw [h]
  have : (Y 2 0).sum=10080 := by decide
  rw [this]
  split at g <;> rename_i z
  · exact ⟨by omega,iff_of_false (by omega) (fun h => h z)⟩
  exact ⟨by omega,iff_of_true (by omega) z⟩

omit pos in
theorem three_low (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (b : u ∉ ({v,w} : Finset D.Gate)) (n : v ≠ w) (e : D.hue v.val=D.hue w.val) :
    254520*scale ≤ D.income (D.rows i) {u,v,w} := by
  have g := D.cash_two i n
  rw [a.1,a.2.1 _ q,a.2.1 _ r,a.2.2.1 _ q _ r n,if_pos e] at g
  have z := a.hot_bound p {v,w}
  rw [show ({v,w} : Finset D.Gate).card=2 by simp [n]] at z
  have := D.rebate_full i b
  omega

theorem three (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (b : u ∉ ({v,w} : Finset D.Gate)) (n : v ≠ w) (e : D.hue v.val=D.hue w.val) :
    D.PeakCorner i scale {u,v,w} := by
  have g := a.three_low p q r b n e
  have k : ({u,v,w} : Finset D.Gate).card=3 := by rw [card_insert_of_notMem b];simp [n]
  have z : (Y 3 0).sum=125808 := by decide
  have y := D.two_unique (K:={u,v,w})
  rw [PeakCorner,k,z]
  exact ⟨by omega,iff_of_false (by omega) (fun p => by have := y p;omega)⟩

theorem four (s : t ∈ D.joint i) (p : u ∈ D.joint i) (q : v ∈ D.joint i) (r : w ∈ D.joint i)
    (c : t ∉ ({u,v,w} : Finset D.Gate)) (b : u ∉ ({v,w} : Finset D.Gate))
    (m : t ≠ u) (n : v ≠ w) (h : D.hue t.val=D.hue u.val) (e : D.hue v.val=D.hue w.val) :
    D.PeakCorner i scale {t,u,v,w} := by
  have g := a.three_low p q r b n e
  have f := a.agree_bound s p m h {v,w} b
  have d : ({v,w} : Finset D.Gate).card=2 := by simp [n]
  rw [d] at f
  have := D.rebate_full i c
  have k : ({t,u,v,w} : Finset D.Gate).card=4 := by
    rw [card_insert_of_notMem c,card_insert_of_notMem b,d]
  have z : (Y 4 0).sum=1570176 := by decide
  have y := D.two_unique (K:={t,u,v,w})
  rw [PeakCorner,k,z]
  exact ⟨by omega,iff_of_false (by omega) (fun p => by have := y p;omega)⟩

theorem test (q : K ⊆ D.joint i) : D.PeakCorner i scale K := by
  by_cases d : D.UniqueOn K
  · have b := D.two_unique d
    rcases (show K.card=0 ∨ K.card=1 ∨ K.card=2 by omega) with h|h|h
    · rw [card_eq_zero.mp h];exact a.nil
    · obtain ⟨t,rfl⟩ := card_eq_one.mp h
      exact a.one (q (mem_singleton_self _))
    obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp h
    exact a.two pos (q (by simp)) (q (by simp)) n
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
  · rw [h,empty_union];exact a.two pos (q m) (q l) n
  · have r : u ∈ R := by simp [h]
    rw [h,singleton_union]
    exact a.three pos (y r) (q m) (q l) (b _ r) n e
  have r : t ∈ R := by simp [h]
  have s : u ∈ R := by simp [h]
  rw [h,insert_union,singleton_union]
  exact a.four pos (y r) (y s) (q m) (q l) (by simp [c,b _ r]) (b _ s) c n (z _ r _ s) e

end Peak
end Hex.Honey.World
