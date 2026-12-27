import TightEnd

/-! For two occupied interior sites, different words cannot attain the target distance. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem finish_three (hx : 0<x) (_hy : 0<y) (ha : 0<a)
    (hi : 0< i) (hj : 0<j) (_hb : 0<b)
    (f : Before t x i) (g : Before t y j) (p : Before t a b)
    (l : x+y+a=i+j+b) (s : x+y+a≤2*t+1) : x=i ∧ y=j ∧ a=b := by
  unfold Before at *
  omega

theorem extra42 (hx : 0<x) (hy : 0<y) (hi : 0< i) (hj : 0<j)
    (ha : 0<a) (_hb : 0<b) (h : Match t x y i j) (p : Before t a b) :
    Small t (7/4) (extra 4 4 2 (q^x) (q^a) (q^y)-extra 4 4 2 (q^i) (q^b) (q^j)) := by
  have v := p.diff.near h.diff (base_nonneg a) (base_tail ha)
    (add_nonneg (base_nonneg i) (base_nonneg j)) (add_le_add (base_tail hi) (base_tail hj))
  have g : Box (tail 4 2) 34 := ⟨limits42.tx.left,by unfold tail;linarith [q_high,q2.2]⟩
  have z := (g.scale v).add ((limits42.g.mul baseQ).scale (h.prod hx hy hi hj))
  exact (z.mono (s:=7/4) (by linarith only [q_high])).change (by unfold extra;ring)

theorem tight42 (hx : 0<x) (hy : 0<y) (hi : 0< i) (hj : 0<j)
    (ha : 0<a) (hb : 0<b) (l : x+y+a=n) (k : i+j+b=n)
    (e : Tight n 147 (spread 4 4 2 (q^x) (q^a) (q^y)-spread 4 4 2 (q^i) (q^b) (q^j))) :
    spread 4 4 2 (q^x) (q^a) (q^y)=spread 4 4 2 (q^i) (q^b) (q^j) := by
  have state (t : ℕ) (u : 2*t≤n) : Match t x y i j ∧ Before t a b := by
    induction t with
    | zero => exact ⟨Match.zero _ _ _ _,Before.zero _ _⟩
    | succ t ih =>
      obtain ⟨f,p⟩ := ih (by omega)
      have g := extra42 hx hy hi hj ha hb f p
      have h := ((f.scale weight42).sub (p.scale weight2)).off (m:=175) g (by norm_num)
      have v := e.tip t (by omega)
      rw [spread_extra,spread_extra] at v
      have z := h.close (m:=1470) (v.change (by ring)) (by norm_num)
      have := hits_bounds t x y i j
      have := mark_bounds t a b
      exact ⟨f.more (by omega),p.more (by omega)⟩
  obtain ⟨f,p⟩ := state (n/2) (by omega)
  rcases f with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨rfl,rfl,rfl⟩ := finish_three hx hy ha hi hj hb u v p (by omega) (by omega)
    rfl
  obtain ⟨rfl,rfl,rfl⟩ := finish_three hx hy ha hj hi hb u v p (by omega) (by omega)
  exact spread_turn _ _ _ _ _ _

theorem strong63 (t x y i j a b : ℕ)
    (z : -859≤5564*mark t x i+3809*mark t y j-2666*mark t a b ∧
      5564*mark t x i+3809*mark t y j-2666*mark t a b≤859) :
    mark t x i=0 ∧ mark t y j=0 ∧ mark t a b=0 := by
  have := mark_cases t x i
  have := mark_cases t y j
  have := mark_cases t a b
  omega

theorem tight63 (hx : 0<x) (hy : 0<y) (hi : 0< i) (hj : 0<j)
    (ha : 0<a) (hb : 0<b) (l : x+y+a=n) (k : i+j+b=n)
    (e : Tight n 50 (spread 6 4 3 (q^x) (q^a) (q^y)-spread 6 4 3 (q^i) (q^b) (q^j))) :
    spread 6 4 3 (q^x) (q^a) (q^y)=spread 6 4 3 (q^i) (q^b) (q^j) := by
  have state (t : ℕ) (u : 2*t≤n) : Before t x i ∧ Before t y j ∧ Before t a b := by
    induction t with
    | zero => exact ⟨Before.zero _ _,Before.zero _ _,Before.zero _ _⟩
    | succ t ih =>
      obtain ⟨f,g,p⟩ := ih (by omega)
      have m := small63 hx hy hi hj ha hb f g p
      have l := ((f.scale weight63).add (g.scale weight43)).sub (p.scale weight3)
      have v := e.tip t (by omega)
      rw [spread_extra,spread_extra] at v
      have z := (l.off (m:=200) m (by norm_num)).close
        (m:=500) (v.change (by ring)) (by norm_num)
      have b := strong63 t x y i j a b (by omega)
      exact ⟨f.more b.1,g.more b.2.1,p.more b.2.2⟩
  obtain ⟨f,g,p⟩ := state (n/2) (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := finish_three hx hy ha hi hj hb f g p (by omega) (by omega)
  rfl

end
end Hex.Honey.Low
