import CubeLink

/-! Each undirected core edge owns its private labels.
The first accepted core may even be chosen after learning the surviving
core set for free, and a continuation may use either direction of an edge. -/
namespace Screening.Cube
open Finset
abbrev Labels := V → V → Finset ℕ

structure Private (P : Labels) (ell : ℕ) (C : Family) (k : ℕ) : Prop where
  rev : ∀ x y, P x y = P y x
  size : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3*d x y ≤ 2*k → (P x y).card = ell
  owner : ∀ a b x y : V, ∀ i ∈ P a b, i ∈ P x y →
    (a=x ∧ b=y) ∨ (a=y ∧ b=x)

def paidPairs (P : Labels) (Q : Finset ℕ) (C : Family) (k : ℕ) : Pairs :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ 3*d p.1 p.2 ≤ 2*k ∧ P p.1 p.2 ⊆ Q

variable {P : Labels} {ell k : ℕ} {C : Family} {Q : Finset ℕ}

lemma Private.num (a : Private P ell C k) (Q : Finset ℕ) :
    ell * (paidPairs P Q C k).card ≤ 2*Q.card := by
  let L := paidPairs P Q C k
  have two (i : ℕ) : (L.filter (fun p => i ∈ P p.1 p.2)).card ≤ 2 := by
    by_cases e : (L.filter (fun p => i ∈ P p.1 p.2)).Nonempty
    · obtain ⟨⟨x,y⟩,m⟩ := e
      have s : L.filter (fun p => i ∈ P p.1 p.2) ⊆ {(x,y),(y,x)} := by
        rintro ⟨v,w⟩ u
        rcases a.owner v w x y i (mem_filter.mp u).2 (mem_filter.mp m).2 with
          ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      have b := card_insert_le (x,y) ({(y,x)} : Pairs)
      exact (card_le_card s).trans (by simpa using b)
    · simp [not_nonempty_iff_eq_empty.mp e]
  have each (p : V × V) (u : p ∈ L) :
      ∑ i ∈ Q, (if i ∈ P p.1 p.2 then 1 else 0) = ell := by
    obtain ⟨r,h,g,s⟩ := mem_filter.mp u
    obtain ⟨m,n⟩ := mem_product.mp r
    have y : Q.filter (fun i => i ∈ P p.1 p.2) = P p.1 p.2 := by
      ext i
      exact mem_filter.trans ⟨And.right,fun t => ⟨s t,t⟩⟩
    rw [← sum_filter,y]
    simp [a.size p.1 m p.2 n h g]
  calc
    _ = ∑ _ ∈ L, ell := by simp [L,Nat.mul_comm]
    _ = ∑ p ∈ L, ∑ i ∈ Q, (if i ∈ P p.1 p.2 then 1 else 0) :=
      (sum_congr rfl each).symm
    _ = ∑ i ∈ Q, ∑ p ∈ L, (if i ∈ P p.1 p.2 then 1 else 0) := sum_comm
    _ ≤ ∑ _ ∈ Q, 2 := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      simpa using two i
    _ = _ := by simp [Nat.mul_comm]

/-- Restrict to the world with just four surviving cores and one unasked
private refusal. No paid answer distinguishes the refused private label. -/
def Safe (P : Labels) (Q : Finset ℕ) (C : Family) (k : ℕ) : Prop :=
  ∀ S ⊆ C, S.card = 4 → ∃ h ∈ S, ∀ i ∉ Q,
    ∃ y ∈ S, h ≠ y ∧ 3*d h y ≤ 2*k ∧ i ∉ P h y

lemma distanceSym (x y : V) : d x y = d y x := by
  unfold d
  rw [symmDiff_comm]

lemma eqzero (x : V) : d x x = 0 := by simp [d]

theorem conflict (a : Private P ell C k) (s : Safe P Q C k) :
    Joined k ((C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧
      3*d p.1 p.2 ≤ 2*k ∧ p ∉ paidPairs P Q C k)) := by
  rintro ⟨x,y⟩ m ⟨u,v⟩ n
  obtain ⟨r,h,g,l⟩ := mem_filter.mp m
  obtain ⟨t,f,e,j⟩ := mem_filter.mp n
  obtain ⟨xc,yc⟩ := mem_product.mp r
  obtain ⟨uc,vc⟩ := mem_product.mp t
  change x ≠ y at h
  change u ≠ v at f
  have w : ¬ P x y ⊆ Q := fun z => l (mem_filter.mpr ⟨r,h,g,z⟩)
  have z : ¬ P u v ⊆ Q := fun p => j (mem_filter.mpr ⟨t,f,e,p⟩)
  obtain ⟨i,ix,iq⟩ := not_subset.mp w
  obtain ⟨j,ju,jq⟩ := not_subset.mp z
  by_contra bad
  change ¬ Touch k x y u v at bad
  unfold Touch at bad
  push Not at bad
  obtain ⟨xu,xv,yu,yv⟩ := bad
  have diff (a b : V) (h : 2*k < 3*d a b) : a ≠ b := by
    rintro rfl
    simp [eqzero] at h
  have hx := diff x u xu
  have hy := diff x v xv
  have hu := diff y u yu
  have hv := diff y v yv
  let S : Family := {x,y,u,v}
  have sub : S ⊆ C := by
    simp only [S,insert_subset_iff,singleton_subset_iff]
    exact ⟨xc,yc,uc,vc⟩
  have size : S.card = 4 := by
    simp [S,h,f,hx,hy,hu,hv]
  obtain ⟨v0,hm,ok⟩ := s S sub size
  have ixy := ix
  have juv := ju
  rw [a.rev] at ixy juv
  rw [distanceSym x u] at xu
  rw [distanceSym x v] at xv
  rw [distanceSym y u] at yu
  rw [distanceSym y v] at yv
  have ux := xu
  have vx := xv
  have uy := yu
  have vy := yv
  rw [distanceSym] at ux vx uy vy
  obtain ⟨b,bm,p,bh,bi⟩ := ok i iq
  obtain ⟨c,cm,q,ch,cj⟩ := ok j jq
  simp only [S,mem_insert,mem_singleton] at hm bm cm
  grind

theorem bridge (U : V) (ch : C ⊆ U.powerset)
    (a : Private P ell C U.card) (s : Safe P Q C U.card) :
    (ell : ℚ) * ((C.card : ℚ)^2 - C.card - C.card * (19/10 : ℚ)^U.card -
    z^3*(3987/1000 : ℚ)^U.card) ≤ 2*Q.card :=
  cost U C ch (paidPairs P Q C U.card) ell Q.card (a.num Q) (conflict a s)

end Screening.Cube
