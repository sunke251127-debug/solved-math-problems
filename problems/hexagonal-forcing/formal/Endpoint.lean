import SmallEndpoint
import MenuResult

/-! Exhaustion of the endpoint cases, for any number of incident
branches at the large pieces. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}
namespace SmallRows
variable {D} (a : D.SmallRows i)
include a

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

theorem test (p : t ∈ D.joint i) (q : K ⊆ D.joint i) (n : t ∉ K) : D.TestsAt i t K := by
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
      exact a.two p (q l) (r m) b (mem_erase.mp m).1.symm (.inr g)
    have f : v ∈ K.erase u := by simp [e]
    have h : w ∈ K.erase u := by simp [e]
    have v0 : u ∉ ({v,w} : Finset D.Gate) := by rw [← e];simp
    rw [e]
    exact a.three p (q l) (r f) (r h) b d v0 g
      ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (z _ f) (z _ h))
  push Not at y
  rcases away q y with rfl|⟨u,rfl⟩|⟨u,v,d,rfl⟩
  · exact a.zero p
  · exact a.single p (q (mem_singleton_self _)) (by simpa using n)
  have f : u ∈ ({u,v} : Finset D.Gate) := by simp
  have h : v ∈ ({u,v} : Finset D.Gate) := by simp
  exact a.two p (q f) (q h) (fun e => n (e.symm ▸ f)) d
    (.inl ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b=c by decide) _ _ _ (y _ f) (y _ h)))

end SmallRows

theorem endpoint (a : D.Regular) (g : i ∉ D.hubs) (p : t ∈ D.joint i)
    (q : K ⊆ D.joint i) (n : t ∉ K) : D.TestsAt i t K :=
  (a.big _ g).elim (fun v => v.test p q n) (fun v => D.large_test v p q)

end Hex.Honey.World
