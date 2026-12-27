import MenuStats
import ClipFlat

/-! The three types of local estimates used below. In the small six-port
case there are at most two shareable ends of either polarity. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b : D.Block} {S T : Finset D.Area}

def HubRows (i : D.Area) :=
  (D.rows i).card=12 ∧ (∀ t ∈ D.joint i, (D.hot i t).card=2) ∧
    ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, D.hue t.val ≠ D.hue u.val →
      (D.hot i t ∩ D.hot i u).card=0

def SmallRows (i : D.Area) :=
  (D.rows i).card=64 ∧ (∀ t ∈ D.joint i, (D.hot i t).card=8) ∧
    (∀ t ∈ D.joint i, ∀ u ∈ D.joint i, t ≠ u →
      (D.hot i t ∩ D.hot i u).card=if D.hue t.val=D.hue u.val then 2 else 0) ∧
    ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, ∀ v ∈ D.joint i,
      D.hue t.val=D.hue u.val → D.hue t.val=D.hue v.val → t=u ∨ t=v ∨ u=v

def LargeRows (i : D.Area) :=
  54 ≤ (D.cold i).card ∧ ∃ e : ℕ, 64+3*e<(D.rows i).card ∧
    ∀ t ∈ D.joint i, (D.hot i t).card ≤ e

theorem target_three (h : D.StandardSix i) : D.target i=3 := by
  rw [target,sum_congr rfl (h.2.2 true).2,sum_const,(h.2.2 true).1]
  decide

end Hex.Honey.World

namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

def smallTest (L : List Tag) (P : List (Fin m × Bool)) :=
  L.length=64 ∧ (∀ p ∈ P, one L p=8) ∧
    (∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 → two L p q=if p.2=q.2 then 2 else 0) ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.2=q.2 → p.2=r.2 → p.1=q.1 ∨ p.1=r.1 ∨ q.1=r.1

def largeTest (L : List Tag) (P : List (Fin m × Bool)) (e : ℕ) :=
  54 ≤ quiet L P ∧ 64+3*e<L.length ∧ ∀ p ∈ P, one L p ≤ e

def hubTest (L : List Tag) (P : List (Fin m × Bool)) :=
  L.length=12 ∧ (∀ p ∈ P, one L p=2) ∧
    ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 → two L p q=0

variable {B : List Pt} {e : ℕ}

def SixRule (B : List Pt) :=
  ∀ {D : World} {i : D.Area} {k : ℕ}, 3 ≤ k → Optimal D.A k → D.StandardSix i →
    (D.joint i).Nonempty → Congruent B.toFinset (D.clip i) → D.SmallRows i ∨ D.LargeRows i

theorem Verified.six (a : Verified B R 3 L P)
    (z : P=[] ∨ smallTest L P ∨ ∃ e, largeTest L P e) : SixRule B := by
  rintro D i k hk opt y g ⟨c,F,h⟩
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key (D.optimal_compact hk opt i) C F h.symm
  have w (t) (m : t ∈ D.joint i) := a.flag K hk opt (D.target_three y).ge m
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

def HubRule (B : List Pt) :=
  ∀ {D : World} {i : D.Area}, (D.sector i).Compact → D.Separated →
    Congruent B.toFinset (D.clip i) → D.HubRows i

theorem Verified.hub (a : Verified B R 0 L P) (z : hubTest L P) : HubRule B := by
  rintro D i h d ⟨c,F,y⟩
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  have w (t) (m : t ∈ D.joint i) : K.flag t ∈ P := by
    apply a.keep
    exact ⟨K.flag_end d (D.at_joint.mp m).1,fun _ _ _ => Nat.zero_le _⟩
  refine ⟨(a.size K).trans z.1,fun t m => (a.lit K m).trans (z.2.1 _ (w _ m)),?_⟩
  intro t m u n b
  rw [a.both K m n]
  exact z.2.2 _ (w _ m) _ (w _ n) (mt K.same_tint.mp b)

end Hex.Honey.Charge
