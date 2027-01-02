import SplitRebate

/-! Convert the rational gap to the oriented missing-pair budget. -/
namespace Screening.Split.Packet

open Wide Direct

theorem Setting.row_value (a : Setting) (x : ℕ) (u v h w : ℚ) :
    partCost a.t a.d (exactEta a.d a.m a.t) x w u v h (a.rule x) =
      a.G x/(24*a.t*w) - a.J x/(24*a.t*((a.t:ℚ)-1))*u -
      (2-a.Z x/(24*a.t*a.R x))*gain u v h := rfl

theorem Setting.bill (a : Setting) (x y : ℕ) (u v : ℚ) {h : ℚ} (hp : 0 < h) :
    budget a.rates a.t a.s (x+1) (y+1) u v h =
    -comp a.t a.d (exactEta a.d a.m a.t) x y u v h (a.rule x) (a.rule y) := by
  have tp : (0:ℚ) < a.t := by linarith [a.htq]
  have qp : (0:ℚ) < a.t-1 := by linarith [a.htq]
  have eq : (a.t:ℚ)+a.d=2*a.s+1 := by exact_mod_cast a.td
  have G (g : ℚ) :
      g/(24*a.t*((a.t:ℚ)-1)) + (a.t-1-h)*(g/(24*a.t*((a.t:ℚ)-1)))/h =
      g/(24*a.t*h) := by
    field_simp
    ring
  have E : (a.t-1-h)*((1-1/(a.t:ℚ))*v)/h = (a.t-1)*(a.t-1-h)*v/(a.t*h) := by
    field_simp
  rw [comp,a.row_value,a.row_value]
  simp only [budget,plain,slope,Setting.rates,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination eq - G (a.G x) - E

theorem Setting.price (a : Setting) {x y u v h n : ℕ}
    (hp : 1 ≤ h) (qt : h+n+1=a.t) (ux : u ≤ x+1) (vy : v ≤ y+1)
    (g : Positive a.b ⟨x,y,u,v,h,n,a.l,a.d⟩) :
    budget a.rates a.t a.s (x+1) (y+1) u v h < 0 := by
  have ht : 0 < (h:ℚ) := by exact_mod_cast (by omega : 0 < h)
  have qe : (h:ℚ)+n=a.t-1 := by
    have e : (h:ℚ)+n+1=a.t := by exact_mod_cast qt
    linarith
  have hq : (h:ℚ) ≤ a.t-1 := by linarith [Nat.cast_nonneg (α:=ℚ) n]
  obtain ⟨k,j,m,p,l,r,mp,np,pos⟩ := g
  simp only [qe] at l r
  have bz := basic_eta a.htq a.ml
  have rp := (Ranges.build a.htq (a.lay.rule_extra a.ml a.mu l) bz (a.low x)).1
  have sp := (Ranges.build a.htq (a.lay.rule_extra a.ml a.mu r) bz (a.low y)).1
  have L := a.mono l (Nat.cast_nonneg u) (by exact_mod_cast ux) (Nat.cast_nonneg v)
    ht hq ht
  have R := a.mono r (Nat.cast_nonneg v) (by exact_mod_cast vy) (Nat.cast_nonneg u)
    (ht.trans_le hq) le_rfl ht
  have z := gap_to_comp (r:=⟨x,y,u,v,h,n,a.l,a.d⟩) a.htq ht qe rp sp mp np pos
  rw [a.bill x y _ _ ht]
  exact neg_neg_of_pos (z.trans_le (add_le_add (add_le_add le_rfl L) R))

end Screening.Split.Packet
