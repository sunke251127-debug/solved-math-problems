import SpreadEnd

/-! If the two ends are unoccupied, the product terms begin one position later. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem small42 (hx : 0<x) (hy : 0<y) (hi : 0<i) (hj : 0<j)
    (ha : 0<a) (_hb : 0<b) (h : Match t x y i j) (p : Before t a b) :
    Small t 2 (extra 4 4 2 (q^x) (q^a) (q^y)-extra 4 4 2 (q^i) (q^b) (q^j)) := by
  have v := p.diff.near h.diff (base_nonneg a) (base_tail ha)
    (add_nonneg (base_nonneg i) (base_nonneg j)) (add_le_add (base_tail hi) (base_tail hj))
  have g : Box (tail 4 2) 34 := ⟨limits42.tx.left,by unfold tail;linarith [q_high,q2.2]⟩
  have z := (g.scale v).add
    ((limits42.g.mul baseQ).scale (h.prod hx hy hi hj))
  exact (z.mono (s:=2) (by linarith only [qfine])).change (by unfold extra;ring)

theorem small63 (hx : 0<x) (hy : 0<y) (hi : 0<i) (hj : 0<j)
    (ha : 0<a) (hb : 0<b) (f : Before t x i) (g : Before t y j) (p : Before t a b) :
    Small t 2 (extra 6 4 3 (q^x) (q^a) (q^y)-extra 6 4 3 (q^i) (q^b) (q^j)) := by
  have v := (limits63.tx.scale (p.prod g ha hy hb hj)).add
    (limits63.ty.scale (p.prod f ha hx hb hi))
  have z := v.add ((limits63.g.mul baseQ).scale (f.prod g hx hy hi hj))
  exact (z.mono (s:=2) (by linarith only [qfine])).change (by unfold extra;ring)

theorem inside42 (hx : 0<x) (hy : 0<y) (hi : 0<i) (hj : 0<j)
    (ha : 0<a) (hb : 0<b)
    (e : spread 4 4 2 (q^x) (q^a) (q^y) = spread 4 4 2 (q^i) (q^b) (q^j)) :
    Swap x y i j ∧ a=b := by
  rw [spread_extra,spread_extra] at e
  have state (t : ℕ) : Match t x y i j ∧ Before t a b := by
    induction t with
    | zero => exact ⟨Match.zero _ _ _ _,Before.zero _ _⟩
    | succ t ih =>
      have g := small42 hx hy hi hj ha hb ih.1 ih.2
      have z := (((ih.1.scale weight42).sub (ih.2.scale weight2)).off (m:=200) g
        (by norm_num)).at_zero (by linarith only [e])
      have := hits_bounds t x y i j
      have := mark_bounds t a b
      exact ⟨ih.1.more (by omega),ih.2.more (by omega)⟩
  have h := state (x+y+a+1)
  exact ⟨h.1.finish (by omega) (by omega),h.2.finish (by omega)⟩

theorem mark_cases (t a b : ℕ) :
    mark t a b= -1 ∨ mark t a b=0 ∨ mark t a b=1 := by
  have := mark_bounds t a b
  omega

theorem free63 (t x y i j a b : ℕ)
    (z : -359≤5564*mark t x i+3809*mark t y j-2666*mark t a b ∧
      5564*mark t x i+3809*mark t y j-2666*mark t a b≤359) :
    mark t x i=0 ∧ mark t y j=0 ∧ mark t a b=0 := by
  have := mark_cases t x i
  have := mark_cases t y j
  have := mark_cases t a b
  omega

theorem inside63 (hx : 0<x) (hy : 0<y) (hi : 0<i) (hj : 0<j)
    (ha : 0<a) (hb : 0<b)
    (e : spread 6 4 3 (q^x) (q^a) (q^y) = spread 6 4 3 (q^i) (q^b) (q^j)) :
    x=i ∧ y=j ∧ a=b := by
  rw [spread_extra,spread_extra] at e
  have state (t : ℕ) : Before t x i ∧ Before t y j ∧ Before t a b := by
    induction t with
    | zero => exact ⟨Before.zero _ _,Before.zero _ _,Before.zero _ _⟩
    | succ t ih =>
      have g := small63 hx hy hi hj ha hb ih.1 ih.2.1 ih.2.2
      have l := ((ih.1.scale weight63).add (ih.2.1.scale weight43)).sub (ih.2.2.scale weight3)
      have z := (l.off (m:=200) g (by norm_num)).at_zero (by linarith only [e])
      have f := free63 t x y i j a b (by omega)
      exact ⟨ih.1.more f.1,ih.2.1.more f.2.1,ih.2.2.more f.2.2⟩
  have h := state (x+y+a+1)
  exact ⟨h.1.finish (by omega),h.2.1.finish (by omega),h.2.2.finish (by omega)⟩

end
end Hex.Honey.Low
