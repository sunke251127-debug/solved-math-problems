import RectSys
import RectRec

namespace Screening.Rect

def Fixed (A : Test) (Q : F) (i : ℕ) :=
  ∀ R ⊆ Q, R.card < i → A (Q \ R) R

variable {A Y Z : Test} {L U V P Q R S : F} {x i h j t : ℕ}

theorem stronger (ha : Hard i h L A) (p : 0 < h)
    (ih : ∀ Q ⊆ L, Fixed A Q i → size i h ≤ Q.card)
    (q : Q ⊆ L) (f : Fixed A Q (i+1)) : size i h + 1 ≤ Q.card := by
  have ar := f ∅ (by simp) (by simp)
  rw [Finset.sdiff_empty] at ar
  have u := ha.minYes _ ar
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have e : Fixed A (Q.erase x) i := by
    intro R r k
    have b : R ⊆ Q := Finset.Subset.trans r (Finset.erase_subset _ _)
    have xn : x ∉ R := by grind
    have eq : insert x (Q.erase x \ R) = Q \ R := by ext d; simp; grind
    have dd : Q.erase x \ R = Q \ insert x R := by ext d; simp; grind
    apply ha.law.drop _ _ x
    · rw [eq]; exact f R b (by omega)
    · rw [dd]; exact f _ (Finset.insert_subset hx b) (by rw [Finset.card_insert_of_notMem xn]; omega)
  have w := ih _ (Finset.Subset.trans (Finset.erase_subset _ _) q) e
  rw [Finset.card_erase_of_mem hx] at w
  omega

theorem size1 (h : ℕ) : size 1 h = h := by
  induction h with
  | zero => simp [size]
  | succ h ih => rw [size,size]; simp only [Nat.zero_add]; omega

theorem single (ha : Hard i h L A) (q : Q ⊆ L) (f : Fixed A Q i) : size i h ≤ Q.card := by
  induction ha generalizing Q with
  | @zero j V B a => cases j <;> simp [size]
  | @one h L A ok low =>
    have a := f ∅ (by simp) (by simp)
    rw [Finset.sdiff_empty] at a
    rw [size1]
    exact low _ a
  | @node i h x U V A Y Z a s y z left right =>
    have u := s.left
    have v := s.right
    have l := left (Finset.inter_subset_right (s₁ := Q) (s₂ := U)) (by
      intro R r k
      have b := f R (Finset.Subset.trans r Finset.inter_subset_left) k
      have t := (s.req _ _ b).1.resolve_left (by grind)
      have e : (Q \ R) ∩ U = (Q ∩ U) \ R := by ext d; simp; grind
      have g : R ∩ U = R := by ext d; simp; grind
      rwa [e,g] at t)
    have rf : ∀ j, (if x ∈ Q then j ≤ i+1 else j ≤ i+2) → Fixed Z (Q ∩ V) j := by
      intro j a R r k
      have nt : x ∉ R := by grind
      have b : R ⊆ Q := Finset.Subset.trans r Finset.inter_subset_left
      let D := if x ∈ Q then insert x R else R
      have m : D ⊆ Q := by unfold D; split <;> grind
      have w : D.card < i+2 := by
        unfold D; split
        · rw [Finset.card_insert_of_notMem nt]; split at a <;> omega
        · split at a <;> omega
      have t := (s.req _ _ (f D m w)).2.resolve_left (by unfold D; split <;> grind)
      have e : (Q \ D) ∩ V = (Q ∩ V) \ R := by unfold D; split <;> ext d <;> simp <;> grind
      have g : D ∩ V = R := by unfold D; split <;> ext d <;> simp <;> grind
      rwa [e,g] at t
    have c := splitCount s q
    rw [size]
    change 1 + size (i+1) (h+1) + size (i+2) h ≤ Q.card
    split at c
    · have r := right Finset.inter_subset_right (rf (i+1) (by split <;> omega))
      omega
    · rename_i nx
      have r := stronger z (by omega) (fun _ a b => right a b) Finset.inter_subset_right (rf (i+2) (by simp [nx]))
      omega

end Screening.Rect
