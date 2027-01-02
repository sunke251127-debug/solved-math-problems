import SplitBridge

/-! Complete Lean proof of the weighted graph bound in the large
minimum-cover case. In equality every supported point has all of its
possible neighbours in the cover. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

theorem row_cost [Fintype α] (c : PairCover E T) (q : Minimum E T) (w : Tests E C)
    (em : {x,y} ∈ E) (xt : x ∈ T) (lim : ∀ j ∈ T, (nbr E j).card ≤ T.card+s)
    (sz : (patch C {x,y}).card = T.card+b) (sl : (T \ patch C {x,y}).card=l)
    (ht : 80 ≤ T.card) (hs : T.card ≤ 2*s) (lo : 1 ≤ b) (hi : b ≤ s+1) :
    let cost : ℚ := (s:ℚ)+2-b+1/T.card+need E T x/(2*T.card)+need E T y/(2*T.card)
    let income := scale T.card s * award T univ E C {x,y}
    cost ≤ income ∧ ((absent E T x).card + (absent E T y).card > 0 → cost < income) := by
  dsimp only
  have tp : 3 ≤ T.card := by omega
  have hz : 0 ≤ scale T.card s :=
    le_trans (by positivity) (scale_lower tp hs).le
  have a := allocation c w em xt lim sz sl hz
  dsimp only at a
  have ex : x ∈ ({x,y} : Finset α) := by simp
  have ey : y ∈ ({x,y} : Finset α) := by simp
  have lx := leaders_card c w em ex
  have ly := leaders_card c w em ey
  obtain ⟨rx,dx⟩ := cost_data c q em ex
  obtain ⟨ry,dy⟩ := cost_data c q em ey
  rw [inside_charge c xt]
  by_cases pos : (absent E T x).card+(absent E T y).card > 0
  · have t := strict_local (l:=l) ht hs lo hi (by omega) (by omega) rx ry dx dy pos
    dsimp only at t
    by_cases yt : y ∈ T
    · rw [if_pos yt] at a
      rw [inside_charge c yt]
      exact ⟨(t.1.trans_le a).le,fun _ => t.1.trans_le a⟩
    · rw [if_neg yt] at a
      rw [outside_charge c yt,mul_div_assoc]
      exact ⟨(t.2.trans_le a).le,fun _ => t.2.trans_le a⟩
  · have x0 : (absent E T x).card=0 := by omega
    have y0 : (absent E T y).card=0 := by omega
    have z : l=0 := by omega
    have h := price_clean tp (by omega : 1 ≤ s) lo hi
    dsimp only at h
    rw [x0,y0,z,Nat.cast_zero] at a
    refine ⟨?_,fun g => (pos g).elim⟩
    by_cases yt : y ∈ T
    · rw [if_pos yt] at a
      rw [inside_charge c yt,x0,y0]
      simpa using h.1.trans a
    · rw [if_neg yt] at a
      rw [outside_charge c yt,x0,y0]
      simpa using h.2.trans a

theorem edge_margin [Fintype α] (h : Covered E T m (T.card+s))
    (q : Minimum E T) (w : Tests E C)
    (bud : ∀ e ∈ E, (C e).card+m e ≤ T.card+s)
    (ht : 80 ≤ T.card) (hs : T.card ≤ 2*s) (em : e ∈ E) :
    let z := margin E T m (target T.card s) (fraction T E C) e
    0 ≤ z ∧ (z=0 → ∀ a ∈ e, (absent E T a).card=0) := by
  have lim := degree_cap (s:=s) h.shape w
    (fun a m' => (Nat.add_le_add_left (h.positive _ m') _).trans (bud a m'))
  have g := witness_floor h.shape q w em
  have c := patch_size h.shape w em
  obtain ⟨x,y,xt,rfl⟩ := oriented h.shape em
  let b := (patch C {x,y}).card-T.card
  have f := bud _ em
  have i := h.positive _ em
  have lo : 1 ≤ b := by unfold b; omega
  have hi : b ≤ s+1 := by unfold b; omega
  have p : (patch C {x,y}).card = T.card+b := by unfold b; omega
  have price := row_cost (s:=s) h.shape q w em xt (fun j _ => lim j) p rfl ht hs lo hi
  have mp : (m {x,y}:ℚ) ≤ (s:ℚ)+2-b := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (by omega : m {x,y}+b ≤ s+2)
  have tp : 0 < T.card := by omega
  have sq : (0:ℚ) < 2*T.card := by exact_mod_cast Nat.mul_pos (by decide : 0<2) tp
  dsimp only at price ⊢
  rw [margin_eq tp (distinct h.shape em)]
  constructor
  · exact mul_nonneg sq.le (by linarith only [price.1,mp])
  · intro z a am
    have e0 := (mul_eq_zero.mp z).resolve_left sq.ne'
    have x0 : (absent E T x).card+(absent E T y).card=0 := by
      by_contra bad
      have e' := price.2 (by omega)
      linarith only [e0,e',mp]
    simp only [mem_insert,mem_singleton] at am
    rcases am with rfl|rfl <;> omega

end Screening.Split.Ordering
