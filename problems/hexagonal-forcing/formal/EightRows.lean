import MenuTypes

/-! Local root tables on the eight-end optimal clips. All counts
refer to the original region, with its actual shared terminals. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

def ShortEight (i : D.Area) :=
  (D.rows i).card=128 ∧ (∀ t ∈ D.joint i, (D.hot i t).card=16) ∧
    (∀ t ∈ D.joint i, ∀ u ∈ D.joint i, t ≠ u →
      (D.hot i t ∩ D.hot i u).card=if D.hue t.val=D.hue u.val then 4 else 0) ∧
    ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, ∀ v ∈ D.joint i,
      D.hue t.val=D.hue u.val → D.hue t.val=D.hue v.val → t=u ∨ t=v ∨ u=v

def WideEight (i : D.Area) :=
  108 ≤ (D.cold i).card ∧ ∃ e : ℕ, 128+e<(D.rows i).card ∧
    ∀ t ∈ D.joint i, (D.hot i t).card ≤ e

end Hex.Honey.World

namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

def shortTest (L : List Tag) (P : List (Fin m × Bool)) :=
  L.length=128 ∧ (∀ p ∈ P, one L p=16) ∧
    (∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 → two L p q=if p.2=q.2 then 4 else 0) ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.2=q.2 → p.2=r.2 → p.1=q.1 ∨ p.1=r.1 ∨ q.1=r.1

def wideTest (L : List Tag) (P : List (Fin m × Bool)) (e : ℕ) :=
  108 ≤ quiet L P ∧ 128+e<L.length ∧ ∀ p ∈ P, one L p ≤ e

variable {B : List Pt} {e : ℕ}

def EightRule (B : List Pt) :=
  ∀ {D : World} {i : D.Area} {k : ℕ}, 3 ≤ k → Optimal D.A k → D.target i=4 →
    (D.joint i).Nonempty → Congruent B.toFinset (D.clip i) → D.ShortEight i ∨ D.WideEight i

theorem Verified.eight (a : Verified B R 4 L P)
    (z : P=[] ∨ shortTest L P ∨ ∃ e, wideTest L P e) : EightRule B := by
  rintro D i k hk opt y g ⟨c,F,h⟩
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key (D.optimal_compact hk opt i) C F h.symm
  have w (t) (m : t ∈ D.joint i) := a.flag K hk opt (by omega) m
  rcases z with rfl|⟨l,x,p,u⟩|⟨e,l,x,p⟩
  · obtain ⟨t,m⟩ := g
    exact (List.not_mem_nil (w t m)).elim
  · left
    refine ⟨(a.size K).trans l,fun t m => (a.lit K m).trans (x _ (w _ m)),?_,?_⟩
    · intro t m v n d
      rw [a.both K m n,p _ (w _ m) _ (w _ n) (fun z => d (K.flag_inj m n z))]
      simp only [K.same_tint]
    intro t m v n q j r s
    exact (u _ (w _ m) _ (w _ n) _ (w _ j) (K.same_tint.mpr r) (K.same_tint.mpr s)).imp
      (K.flag_inj m n) (Or.imp (K.flag_inj m j) (K.flag_inj n j))
  exact .inr ⟨l.trans (a.off K w),e,by rw [a.size K];exact x,
    fun _ h => (a.lit K h).le.trans (p _ (w _ h))⟩

end Hex.Honey.Charge
