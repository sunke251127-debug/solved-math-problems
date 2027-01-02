import SplitRates

/-! The comparison with one orientation suffices for the two missing incidences. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

variable {r : Rates} {X Y u v h : ℕ} {d D : ℚ}

theorem plain_mono (a : 0 < r.a X) {u v h q : ℚ}
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hp : 0 < h) (hq : h ≤ q) :
    plain r s X u v h ≤ plain r s X u v q := by
  have l := div_le_div_of_nonneg_left v0 hp hq
  have k := max_le_max (le_refl (0:ℚ)) (sub_le_sub_left l 1)
  unfold plain gain
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k u0) a.le]

theorem anchored (p : Prices r t s) (x : 1 ≤ X) (y : 1 ≤ Y)
    (ux : u ≤ X) (vy : v ≤ Y) (eq : u+Y=v+X) (hp : 1 ≤ h) (ht : h < t) :
    let z := plain r s X u v h + plain r s Y v u h
    z ≤ 0 ∧ (z=0 → Exceptional t s X Y u v h) := by
  dsimp only
  obtain ⟨b,e⟩ := p.bound X Y u v (t-1) x y ux vy eq (by omega) (by omega)
  have th : ((t-1:ℕ):ℚ)=(t:ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hr : 0 < (h:ℚ) := by exact_mod_cast hp
  have hq : (h:ℚ) ≤ ((t-1:ℕ):ℚ) := by exact_mod_cast (by omega : h ≤ t-1)
  have l := plain_mono (s:=s) (p.fits X x).1 (Nat.cast_nonneg u) (Nat.cast_nonneg v) hr hq
  have k := plain_mono (s:=s) (p.fits Y y).1 (Nat.cast_nonneg v) (Nat.cast_nonneg u) hr hq
  have erase : (t:ℚ)-1-((t-1:ℕ):ℚ) = 0 := by linarith
  unfold budget at b e
  rw [erase,zero_mul,add_zero] at b e
  refine ⟨(add_le_add l k).trans b,fun a => ?_⟩
  have z := e (by linarith)
  obtain ⟨t4,s2,x2,y2,u2,v2,h3⟩ := z
  refine ⟨t4,s2,x2,y2,u2,v2,?_⟩
  by_contra bad
  have hn : h ≠ 3 := by exact_mod_cast bad
  have hh : (h:ℚ) ≤ 2 := by exact_mod_cast (by omega : h ≤ 2)
  have l' : plain r s X u v h = plain r s X u v ((t-1:ℕ):ℚ) := by linarith
  have q0 : max (0:ℚ) (1-2/h) = 0 :=
    max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith)))
  rw [u2,v2,h3,plain,plain,gain,gain,q0] at l'
  norm_num at l'
  linarith only [l',(p.fits X x).1]

theorem oriented (p : Prices r t s) (x : 1 ≤ X) (y : 1 ≤ Y)
    (ux : u ≤ X) (vy : v ≤ Y) (eq : u+Y=v+X) (hp : 1 ≤ h) (ht : h < t)
    (_d0 : 0 ≤ d) (D0 : 0 ≤ D) (lim : d+D+h ≤ (t:ℚ)-1)
    (ord : slope r t Y u h ≤ slope r t X v h) :
    let z := line r t s X u v h d + line r t s Y v u h D
    z ≤ 0 ∧ (z=0 → Exceptional t s X Y u v h) := by
  dsimp only
  rcases le_total (slope r t X v h) 0 with neg|pos
  · rw [line,line,max_eq_left neg,max_eq_left (ord.trans neg),mul_zero,mul_zero,add_zero,add_zero]
    exact anchored p x y ux vy eq hp ht
  have a := mul_le_mul_of_nonneg_left (max_le pos ord) D0
  have g := mul_le_mul_of_nonneg_right (show d+D ≤ (t:ℚ)-1-h by linarith) pos
  obtain ⟨b,e⟩ := p.bound X Y u v h x y ux vy eq hp ht
  unfold line
  rw [max_eq_right pos]
  unfold budget at b e
  constructor
  · linear_combination b+a+g
  · intro z
    exact e (by linarith only [z,b,a,g])

theorem paired (p : Prices r t s) (x : 1 ≤ X) (y : 1 ≤ Y)
    (ux : u ≤ X) (vy : v ≤ Y) (eq : u+Y=v+X) (hp : 1 ≤ h) (ht : h < t)
    (d0 : 0 ≤ d) (D0 : 0 ≤ D) (lim : d+D+h ≤ (t:ℚ)-1) :
    let z := line r t s X u v h d + line r t s Y v u h D
    z ≤ 0 ∧ (z=0 → Exceptional t s X Y u v h) := by
  dsimp only
  rcases le_total (slope r t Y u h) (slope r t X v h) with a|b
  · exact oriented p x y ux vy eq hp ht d0 D0 lim a
  · rw [add_comm]
    obtain ⟨z,e⟩ := oriented p y x vy ux eq.symm hp ht D0 d0 (by linarith) b
    exact ⟨z,fun q => by unfold Exceptional at *; specialize e q; tauto⟩

end Screening.Split.Direct
