import CountDesk
import EightBounds

/-! Reserve counts for the second extremum. For the sharp clips we
recover the single and pair activations by inclusion-exclusion. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false

namespace World
variable (D : World) {i : D.Area} {t u : D.Gate}

def Peak (i : D.Area) (z : ℕ) :=
  (D.rows i).card=128*z ∧ (∀ t ∈ D.joint i, (D.hot i t).card=16*z) ∧
    (∀ t ∈ D.joint i, ∀ u ∈ D.joint i, t ≠ u →
      (D.hot i t ∩ D.hot i u).card=if D.hue t.val=D.hue u.val then 4*z else 0) ∧
    ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, ∀ v ∈ D.joint i,
      D.hue t.val=D.hue u.val → D.hue t.val=D.hue v.val → t=u ∨ t=v ∨ u=v

def Beyond (i : D.Area) (z : ℕ) :=
  108*z ≤ (D.cold i).card ∧ 128*z < (D.rows i).card ∧
    ∀ t ∈ D.joint i, 128*z < (D.reserve i {t}).card

theorem rest_one (i : D.Area) (t : D.Gate) :
    (D.reserve i {t}).card+(D.hot i t).card=(D.rows i).card := by
  have e : D.reserve i {t}=D.rows i \ D.hot i t := by
    ext s
    simp [reserve,hot]
    tauto
  rw [e]
  exact card_sdiff_add_card_eq_card (filter_subset ..)

theorem rest_two (i : D.Area) (t u : D.Gate) :
    (D.reserve i {t,u}).card+(D.hot i t).card+(D.hot i u).card=
      (D.rows i).card+(D.hot i t ∩ D.hot i u).card := by
  have e : D.reserve i {t,u}=D.rows i \ (D.hot i t ∪ D.hot i u) := by
    ext s
    simp [reserve,hot]
    tauto
  have a := card_sdiff_add_card_eq_card (show D.hot i t ∪ D.hot i u ⊆ D.rows i from
    union_subset (filter_subset ..) (filter_subset ..))
  rw [e]
  have b := card_union_add_card_inter (D.hot i t) (D.hot i u)
  omega

theorem beyond_of_quiet {z} (a : 128*z < (D.cold i).card) : D.Beyond i z := by
  refine ⟨by omega,a.trans_le (card_le_card (filter_subset ..)),?_⟩
  exact fun t h => a.trans_le (card_le_card (D.reserve_anti i (singleton_subset_iff.mpr h)))

end World

namespace Charge
variable {m n k z : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}
variable {A : List Pt} {H : List (CountRow m)} {W : Finset D.Gate}

def loadAt (H : List (CountRow m)) (P : List (Fin m × Bool)) :=
  Matrix.lookupMass H (slotMask P)

theorem Desk.exact (a : Desk A R H) (K : D.Key i R.rel c)
    (d : D.Separated) (s : W ⊆ D.joint i)
    (q : P.toFinset=W.image K.flag) (e : 0 < loadAt H P) :
    (D.reserve i W).card=loadAt H P := by
  unfold loadAt Matrix.lookupMass at e ⊢
  cases h : H.find? (fun x => x.free == slotMask P) with
  | none =>
    rw [h] at e
    exact (Nat.lt_irrefl 0 e).elim
  | some p =>
    have u := List.find?_some h
    exact a.measure K d s q (List.mem_of_find?_eq_some h) (beq_iff_eq.mp u)

def peakTest (H : List (CountRow m)) (P : List (Fin m × Bool)) (z : ℕ) :=
  loadAt H []=128*z ∧ (∀ p ∈ P, loadAt H [p]=112*z) ∧
    (∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 → loadAt H [p,q]=if p.2=q.2 then 100*z else 96*z) ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.2=q.2 → p.2=r.2 → p.1=q.1 ∨ p.1=r.1 ∨ q.1=r.1

def beyondTest (H : List (CountRow m)) (P : List (Fin m × Bool)) (z : ℕ) :=
  108*z ≤ loadAt H P ∧ 128*z < loadAt H [] ∧ ∀ p ∈ P, 128*z < loadAt H [p]

theorem Desk.peak (a : Desk A R H) (K : D.Key i R.rel c) (d : D.Separated)
    (w : ∀ t ∈ D.joint i, K.flag t ∈ P) (pos : 0 < z)
    (f : peakTest H P z) : D.Peak i z := by
  obtain ⟨l,r,p,u⟩ := f
  have e : D.reserve i ∅=D.rows i := by ext;simp [World.reserve]
  have len : (D.rows i).card=128*z := by
    rw [← e,a.exact K d (empty_subset _) (P:=[]) (by simp) (by omega),l]
  have single (t) (m : t ∈ D.joint i) : (D.hot i t).card=16*z := by
    have y := r _ (w _ m)
    have b := D.rest_one i t
    rw [a.exact K d (singleton_subset_iff.mpr m) (P:=[K.flag t]) (by simp) (by omega)] at b
    omega
  refine ⟨len,single,?_,?_⟩
  · intro t m v b h
    have y := p _ (w _ m) _ (w _ b) (fun x => h (K.flag_inj m b x))
    simp only [K.same_tint] at y
    have g := D.rest_two i t v
    have j : ({t,v} : Finset D.Gate) ⊆ D.joint i :=
      insert_subset m (singleton_subset_iff.mpr b)
    rw [single t m,single v b,a.exact K d j (P:=[K.flag t,K.flag v]) (by simp)
      (by split at y <;> omega),y] at g
    split <;> rename_i hn <;> simp only [hn,if_true,if_false] at g <;> omega
  intro t m v b j q r s
  exact (u _ (w _ m) _ (w _ b) _ (w _ q) (K.same_tint.mpr r) (K.same_tint.mpr s)).imp
    (K.flag_inj m b) (Or.imp (K.flag_inj m q) (K.flag_inj b q))

theorem Desk.beyond (a : Desk A R H) (K : D.Key i R.rel c) (d : D.Separated)
    (w : ∀ t ∈ D.joint i, K.flag t ∈ P)
    (f : beyondTest H P z) : D.Beyond i z := by
  obtain ⟨h,e,t⟩ := f
  refine ⟨h.trans (a.guard K d (Subset.refl _) w),?_,?_⟩
  · have s := a.guard K d (empty_subset _) (P:=[]) (by simp)
    rw [show D.reserve i ∅=D.rows i by ext;simp [World.reserve]] at s
    exact e.trans_le s
  intro u m
  exact (t _ (w _ m)).trans_le (a.guard K d (singleton_subset_iff.mpr m) (by simp))

def PeakRule (A : List Pt) (n z : ℕ) :=
  ∀ {D : World} {i : D.Area} {k : ℕ}, 3 ≤ k → Optimal D.A k → (n:ℤ) ≤ D.target i →
    Congruent A.toFinset (D.clip i) → D.Peak i z ∨ D.Beyond i z

theorem Desk.peaks (a : Desk A R H) (L : List Tag) (P : List (Fin m × Bool))
    (pos : 0 < z) (safe : ∀ v ∈ L, v.safe R) (keep : sweep R n L P)
    (f : peakTest H P z ∨ beyondTest H P z ∨ 128*z < loadAt H P) : PeakRule A n z := by
  rintro D i k hk opt y ⟨_,F,g⟩
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key (D.optimal_compact hk opt i) C F g.symm
  have sh : Sheet R n L P := ⟨a.legal,safe,keep⟩
  have w (t) (m : t ∈ D.joint i) := sh.flag K hk opt y m
  have d := D.separated (show 2 ≤ k by omega)
    (show Lower (OrderStates D.le) k from opt.2.2.1 ▸ D.firm (witness_iff D.A))
  rcases f with h|h|h
  · exact .inl (a.peak K d w pos h)
  · exact .inr (a.beyond K d w h)
  exact .inr (D.beyond_of_quiet (h.trans_le (a.guard K d (Subset.refl _) w)))

end Charge
end Hex.Honey
