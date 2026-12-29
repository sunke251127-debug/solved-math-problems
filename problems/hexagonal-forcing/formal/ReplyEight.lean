import DoubleBill

/-! With eight contacts and two choices per ordinary row, the
message has twice the original scale. Comparing the total alone
would miss a same-colour pair involving the outgoing port. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}

def PassedEight (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :=
  D.ShortEight i ∧ K.card ≤ 1 ∧ ∀ v ∈ K, D.hue t.val ≠ D.hue v.val

def EightThrough (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :=
  Comparison (D.reply i t (D.lowWeight K)) (times 2 (Y K.card 0)) (D.PassedEight i t K)

namespace ShortEight
variable {D} (a : D.ShortEight i)
include a

theorem zero (p : t ∈ D.joint i) : D.EightThrough i t ∅ := by
  obtain ⟨x,y⟩ := D.reply_ends i t ∅
  rw [D.cash,a.1] at x
  rw [D.cash,a.2.1 t p] at y
  have l : D.reply i t (D.lowWeight ∅)=times 2 (Y (∅ : Finset D.Gate).card 0) := by
    apply Branch.ext
    · change _=112
      unfold Vec.sum at x
      omega
    exact y
  exact ⟨by rw [l];exact ⟨le_rfl,le_rfl⟩,iff_of_true l ⟨a,by simp,by simp⟩⟩

theorem single (p : t ∈ D.joint i) (q : u ∈ D.joint i) (n : t ≠ u) :
    D.EightThrough i t {u} := by
  obtain ⟨x,y⟩ := D.reply_ends i t {u}
  have g := D.cash_one i u
  rw [a.1,a.2.1 _ q] at g
  have h := D.rebate_one (i:=i) (show D.hot i t ⊆ D.rows i from filter_subset ..) u
  rw [a.2.1 _ p,a.2.2.1 t p u q n] at h
  have w : D.PassedEight i t {u} ↔ D.hue t.val ≠ D.hue u.val := by
    simp [PassedEight,a]
  rw [EightThrough,w,card_singleton]
  have v : (Y 1 0).off=696 ∧ (Y 1 0).sum=808 := by decide
  have r : (D.reply i t (D.lowWeight {u})).off +
      (D.reply i t (D.lowWeight {u})).on=(D.reply i t (D.lowWeight {u})).sum := rfl
  apply Comparison.twice
  · omega
  · omega
  by_cases b : D.hue t.val=D.hue u.val
  · rw [if_pos b] at h
    exact iff_of_false (fun y => by omega) (fun y => y b)
  rw [if_neg b] at h
  exact iff_of_true (by omega) b

theorem send_pair (p : t ∈ D.joint i) (q : u ∈ D.joint i) (r : v ∈ D.joint i)
    (n : t ≠ u) (d : u ≠ v)
    (y : D.hue u.val=D.hue v.val ∨ D.hue t.val=D.hue u.val) : D.EightThrough i t {u,v} := by
  obtain ⟨x,z⟩ := D.reply_ends i t {u,v}
  have g := D.cash_two i d
  rw [a.1,a.2.1 _ q,a.2.1 _ r,a.2.2.1 _ q _ r d] at g
  have e : ({u,v} : Finset D.Gate).card=2 := by simp [d]
  rw [EightThrough,e]
  have j : (Y 2 0).off=8688 ∧ (Y 2 0).sum=10080 := by decide
  apply Comparison.strict _ _ (fun b => by have := b.2.1;omega)
  · change 2*(Y 2 0).off < _
    unfold Vec.sum at x
    rcases y with s|s
    · have b := a.hot_bound p {u,v}
      rw [e] at b
      rw [if_pos s] at g
      omega
    have b := a.agree_bound p q n s {v} (by simp [d])
    rw [card_singleton] at b
    omega
  rw [times_sum]
  omega

theorem send_three (p : t ∈ D.joint i) (q : u ∈ D.joint i) (r : v ∈ D.joint i)
    (l : w ∈ D.joint i) (n : t ≠ u) (d : v ≠ w) (g : u ∉ ({v,w} : Finset D.Gate))
    (m : D.hue t.val=D.hue u.val) (y : D.hue v.val=D.hue w.val) :
    D.EightThrough i t {u,v,w} := by
  have e : ({v,w} : Finset D.Gate).card=2 := by simp [d]
  have b := a.hot_bound q {v,w}
  have f := a.agree_bound p q n m {v,w} g
  rw [e] at b f
  have h := D.cash_two i d
  rw [a.1,a.2.1 _ r,a.2.1 _ l,a.2.2.1 _ r _ l d,if_pos y] at h
  have c := D.rebate_full i g
  have k : ({u,v,w} : Finset D.Gate).card=3 := by rw [card_insert_of_notMem g,e]
  obtain ⟨x,z⟩ := D.reply_ends i t {u,v,w}
  have j : (Y 3 0).off=108432 ∧ (Y 3 0).sum=125808 := by decide
  rw [EightThrough,k]
  apply Comparison.strict _ _ (fun b => by have := b.2.1;omega)
  · change 2*(Y 3 0).off < _
    unfold Vec.sum at x
    omega
  rw [times_sum]
  omega

theorem through (p : t ∈ D.joint i) (q : K ⊆ D.joint i) (n : t ∉ K) : D.EightThrough i t K := by
  have away {R : Finset D.Gate} (s : R ⊆ D.joint i)
      (h : ∀ u ∈ R, D.hue t.val ≠ D.hue u.val) :=
    a.up_to_two s (fun u x v y =>
      (show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (h _ x) (h _ y))
  by_cases y : ∃ u ∈ K, D.hue t.val=D.hue u.val
  · obtain ⟨u,l,g⟩ := y
    have b : t ≠ u := fun e => n (e.symm ▸ l)
    have z (v) (w : v ∈ K.erase u) : D.hue t.val ≠ D.hue v.val := by
      intro h
      obtain ⟨d,m⟩ := mem_erase.mp w
      have v := a.2.2.2 _ p _ (q l) _ (q m) g h
      exact ((v.resolve_left b).elim (fun e => n (e.symm ▸ m)) (fun e => d e.symm))
    have r : K.erase u ⊆ D.joint i := (erase_subset ..).trans q
    rw [← insert_erase l]
    rcases away r z with e|⟨v,e⟩|⟨v,w,d,e⟩
    · rw [e]
      exact a.single p (q l) b
    · have m : v ∈ K.erase u := by simp [e]
      rw [e]
      exact a.send_pair p (q l) (r m) b (mem_erase.mp m).1.symm (.inr g)
    have f : v ∈ K.erase u := by simp [e]
    have h : w ∈ K.erase u := by simp [e]
    have v0 : u ∉ ({v,w} : Finset D.Gate) := by rw [← e];simp
    rw [e]
    exact a.send_three p (q l) (r f) (r h) b d v0 g
      ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (z _ f) (z _ h))
  push Not at y
  rcases away q y with rfl|⟨u,rfl⟩|⟨u,v,d,rfl⟩
  · exact a.zero p
  · exact a.single p (q (mem_singleton_self _)) (by simpa using n)
  have f : u ∈ ({u,v} : Finset D.Gate) := by simp
  have h : v ∈ ({u,v} : Finset D.Gate) := by simp
  exact a.send_pair p (q f) (q h) (fun e => n (e.symm ▸ f)) d
    (.inl ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (y _ f) (y _ h)))

end ShortEight
end Hex.Honey.World
