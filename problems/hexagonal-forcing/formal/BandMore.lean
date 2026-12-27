import PadShift
import Coupling

/-! Adding a chain at an exposed matched side preserves the forcing
number and the number of completely surrounded cells. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

variable {j : ℕ} {A : Finset Pt}

theorem band_witness (z : Seam P (band n) 0) (a : Perfect P) (b : 0 < n)
    {M N} (l : Named P M) (r : Named (paste P (band n)) N)
    (w : Witness P.C k) : Witness (paste P (band n)).C k := by
  obtain ⟨X,S,m,t,sz,y⟩ := w
  have q := band_pm b
  have p := z.perfect a q
  have live := black (a.adjacent _ _ z.mp)
  obtain ⟨f,g,d,e⟩ := combine a q z (truth_legal a l m)
    (legal_const _ (truth X (B 0))) rfl
  refine ⟨_,S,selected_max p r g,?_,sz,?_⟩
  · intro v u
    have h := m.1.1 v (t u)
    exact (selected_iff p r g _).mpr
      ⟨live_union.mpr (.inl h),(d v h).trans ((truth_mem _).mpr (t u))⟩
  intro Y s o
  have va := truth_legal p r s
  obtain ⟨h,i⟩ := legal_paste.mp va
  have lxy := y _ (selected_max a l h) (by
    intro u j
    exact (selected_iff a l h u).mpr ⟨m.1.1 _ (t j),(truth_mem _).mpr (o j)⟩)
  have agree (u) (r : Live P.C u) : truth Y u=f u := by
    have a := selected_iff a l h u
    rw [lxy,and_iff_right r,← truth_mem] at a
    rw [d _ r]
    exact (by decide : ∀ x y t : Bool, (y=t ↔ x=t) → x=y) _ _ _ a
  rw [← truth_selected p r s]
  ext v
  rw [selected_iff p r va,selected_iff p r g]
  apply and_congr_right
  intro act
  rcases live_union.mp act with h|h
  · rw [agree _ h]
  rw [constant_band b i v h,agree _ live,d _ live,e _ h]

theorem band_clear (x : lineEnd (areaOf A) 0) (v : Pt)
    (g : FullAt (union (areaOf A) (line n)) v) : FullAt (areaOf A) v := by
  have ax (w : Pt) (m : areaOf A w) : w.1 ≤ 0 ∧ (w.1=0 → w.2 ≤ 0) := x.2 _ m
  have mono (u) (a : line n u) : 1 ≤ u.1 ∧ u.2=0 := by
    obtain ⟨i,m,_,rfl⟩ := a
    exact ⟨m,rfl⟩
  have less : v.1 < 0 ∨ v.1=0 ∧ v.2 < 0 := by
    have c := g.2 1
    have u : areaOf A v ∨ line n v := g.1
    rcases u with a|a <;> rcases c with b|b
    · have := ax _ a
      have := ax _ b
      simp [dir] at *
      omega
    · have := ax _ a
      have := mono _ b
      simp [dir] at *
      omega
    · have := mono _ a
      have := ax _ b
      simp [dir] at *
      omega
    · have := mono _ a
      have := mono _ b
      simp [dir] at *
      omega
  have keep (p : Pt) (d : p.1 ≤ 0 ∨ p.2 < 0) (m : areaOf A p ∨ line n p) : areaOf A p :=
    m.resolve_right (fun t => by have := mono _ t;omega)
  refine ⟨keep _ (Or.inl (by omega)) g.1,fun t => keep _ ?_ (g.2 t)⟩
  fin_cases t <;> simp [dir] <;> omega

end Hex.Honey
