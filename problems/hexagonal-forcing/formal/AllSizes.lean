import Actual
import Thirteen
import Extend

namespace Hex.Honey
open Cases13 Finset

-- At a chosen value, we can vary a different source or sink.
def alternative (v : Fin 8) (b : Bool) (i : Fin 8) :=
  if b then decide (i ≠ (if v=0 then 1 else 0))
  else decide (i = (if v=6 then 7 else 6))

attribute [local instance 2500] Hex.Table.bounded

theorem two_sides : ∀ v : Fin 8, ∀ b : Bool, t2.links.Valid (alternative v b) ∧
    alternative v b v = b ∧ alternative v b (if b then (if v=0 then 1 else 0)
      else (if v=6 then 7 else 6)) ≠ b := by
  unfold Links.Valid
  decide +kernel

theorem source13 (g : Fin 8 → Bool) (a : t2.links.Valid g) (u : g 0=true)
    (v : g 1=true) : ∀ j, g j=true := by
  have go : ∀ i : Fin 8, i=0 ∨ i=1 ∨
      ∃ e : Fin 12, t2.links.src e < i ∧ t2.links.dst e=i := by decide +kernel
  have all (n : ℕ) (r : n<8) : g ⟨n,r⟩=true := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases go ⟨n,r⟩ with t|t|⟨e,x,y⟩
      · rw [t];exact u
      · rw [t];exact v
      · rw [← y]
        exact a e (ih _ x (t2.links.src e).isLt)
  exact fun i => all i.val i.isLt

theorem thirteen : OpenEnd t2.patch 13 2 := by
  have t := t2.toMesh.physical proof13.valid
  refine ⟨⟨disk13,t,?_,?_⟩,end13,seam13⟩
  · refine ⟨{t2.representative 0,t2.representative 1},
      (card_insert_le _ _).trans (by simp),?_,?_⟩
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (t2.rep proof13 0).1
      · exact (t2.rep proof13 1).1
    intro f hf _ s v hv
    obtain ⟨g,leg,eq⟩ := t2.read proof13 _ hf
    have a (i : Fin 8) (hi : i=0 ∨ i=1) : g i=true := by
      obtain ⟨l,r⟩ := t2.rep proof13 i
      have q := eq _ l
      rw [r] at q
      rw [← q]
      apply s
      rcases hi with rfl|rfl <;> simp
    exact (eq v hv).trans (source13 g leg (a 0 (Or.inl rfl)) (a 1 (Or.inr rfl)) _)
  · intro f hf S sz
    obtain ⟨g,leg,eq⟩ := t2.read proof13 _ hf
    let I := S.image t2.block
    have small : I.card < 2 := card_image_le.trans_lt sz
    have atMost : ∃ i : Fin 8, ∀ j ∈ I, j=i := by
      rcases I.eq_empty_or_nonempty with r|⟨i,m⟩
      · exact ⟨0,by simp [r]⟩
      refine ⟨i,?_⟩
      intro j h
      by_contra ne
      have sub : ({j,i} : Finset (Fin 8)) ⊆ I := by simp [insert_subset_iff,h,m]
      have := card_le_card sub
      simp [ne] at this
      omega
    obtain ⟨i,uniq⟩ := atMost
    obtain ⟨ok,yes,no⟩ := two_sides i (g i)
    obtain ⟨q,vq,same,diff⟩ : ∃ q, t2.links.Valid q ∧ q i=g i ∧ q ≠ g := by
      by_cases all : (fun _ : Fin 8 => g i)=g
      · refine ⟨_,ok,yes,?_⟩
        intro he
        rw [he] at no
        exact no (congrFun all _).symm
      · exact ⟨fun _ => g i,fun _ => id,rfl,all⟩
    refine ⟨_,t2.write proof13 vq,?_,?_⟩
    · intro x hx live
      rw [Function.comp_apply,eq x live,uniq _ (mem_image_of_mem _ hx),same]
    · by_contra! none
      apply diff
      funext j
      obtain ⟨l,r⟩ := t2.rep proof13 j
      have e := none _ l
      rwa [Function.comp_apply,eq _ l,r] at e

/-- Exact realizability at every allowable size, including k=1 and k=2. -/
theorem all_sizes (k h : ℕ) (pos : 1 ≤ k) (sz : sizeFormula k ≤ h) :
    ∃ P : Patch, Disk P.C h ∧ Perfect P ∧
      (∃ A : Finset Pt, A.card=h ∧ ∀ a, a ∈ A ↔ P.C a) ∧
      ∀ n, Witness P.C n ↔ k ≤ n := by
  suffices ∃ P, Attained P h k by
    obtain ⟨P,a⟩ := this
    exact ⟨P,a.disk,a.pm,a.disk.size,a.threshold⟩
  by_cases eq : k=1
  · subst k
    exact ⟨_,band_one (show 0<h from sz)⟩
  obtain ⟨P,w⟩ : ∃ P, OpenEnd P (sizeFormula k) k := by
    by_cases b : k=2
    · subst k;exact ⟨_,thirteen⟩
    obtain ⟨P,r⟩ := build_exact k (by omega)
    exact ⟨P,r.beginning⟩
  obtain ⟨Q,g⟩ := extend w (h-sizeFormula k)
  rw [Nat.add_sub_of_le sz] at g
  exact ⟨Q,g⟩
end Hex.Honey
