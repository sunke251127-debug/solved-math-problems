import Patterns.AxisFlowAll
import Patterns.AxisBandFirstWindow

/-! Shorter-length identities, length comparisons and the first cutoff. -/

noncomputable section
open Patterns (firstOddAtLeast)
open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.AxisFlow Finset

variable (c : Center) (i : ℕ) {z : ℝ}

example : 0 ≤ total c i 0 := total_nn c i le_rfl

example (hz : 0 < z) (hn : c.n ≤ c.p) : AxisBand.mean c (i+1) z = 0 := by
  rw [← mean_sum c _ hz,steps,Nat.div_eq_of_lt (by have := c.hn; omega),sum_range_zero]

example (hz : 0 < z) (h : steps c = 1) :
    AxisBand.mean c (i+1) z = share c 0 i z := by
  rw [← mean_sum c _ hz,h,sum_range_one]

example (hz : 0 < z) (hk : 2 ≤ c.k) (h : AxisBand.Supported c z) :
    HasDerivAt c.gap
      (-(AxisBand.multiple c z * ∑ l ∈ range (steps c), increment c l z) / z) z :=
  gap_derivative hk hz h

variable {P K : ℕ}

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z ≤ reference P K z) :
    2*c.k+c.p ≤ c.n+2 := by
  have h := (AxisFlow.length hp hk hz hc hl hg).2
  unfold Recovery.total at h
  omega

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z) (hc : c.fits P K)
    (hl : 8 ≤ c.p) (hg : c.gap z = reference P K z) :
    0 < atLength marked c c.n c.k z := by
  rw [derivative_eq c _ hz]
  exact AxisFlow.positive hp hk hz hc hl hg.le

example {Z : ℝ} (w : Family Z) (hp : w.a+w.b=2) (n : ℕ) (hn : 1 ≤ n) :
    w.words (n+1) i * w.words n (i+1) ≤ w.words n i * w.words (n+1) (i+1) :=
  word_minor w (Or.inl hp) i hn (Nat.le_succ n)

example {Z : ℝ} (m : Model Z) (b d n : ℕ) :
    (m.z^b)^2 * AxisFlow.det m 3 (d+2*b) 0 (n-b*3) ≤ AxisFlow.det m 3 d (0+2*b) n :=
  descend_many (regular_pairs (Or.inr rfl) m.hz) d b 0 n

example (hp : c.p=3) (hk : 4 ≤ c.k) (hz : 2 ≤ z) :
    reference 1 1 z < c.gap z :=
  short_large (Or.inr hp) hk (by linarith)

example (hz : 0 ≤ z) (h : z ∉ valid 1 1) :
    ∃ a : Center, 4 ≤ a.p ∧ 4 ≤ a.k ∧ a.gap z < reference 1 1 z := by
  rw [AxisBand.six_iff hz] at h
  push Not at h
  obtain ⟨a,hp,hk,_,_,hg⟩ := h
  exact ⟨a,hp,hk,hg⟩

example : (5/4:ℝ) ∈ valid 1 1 :=
  AxisBand.first_window (by constructor <;> norm_num)

example : RegularPairs 5 (5/4) ∧ RegularPairs 6 (5/4) := by
  constructor
  · apply (regular_iff (p:=5) (z:=5/4) (by decide) (by norm_num)).mpr
    norm_num
  · apply (regular_iff (p:=6) (z:=5/4) (by decide) (by norm_num)).mpr
    norm_num

example {t : ℝ} (ht : 5/4 < t) : ¬RegularPairs 5 t := by
  rw [regular_iff (p:=5) (z:=t) (by decide) (by linarith)]
  norm_num
  linarith

example {Z : ℝ} (m : Model Z) :
    0 ≤ spread (tier m 4 24 2 0) 2 ∧ spread (tier m 4 24 2 0) 2 ≤ 8 := by
  have h := variance_bound m (p:=4) (R:=2) (n:=24) (i:=2) (a:=0) (s:=2)
    le_rfl (by decide) le_rfl (by unfold Room; decide) le_rfl
  norm_num at h
  exact h

example {Z : ℝ} (m : Model Z) :
    freeMean (tier m 4 28 2 4) 2 + 11/3 ≤ freeMean (tier m 4 28 2 0) 2 := by
  have h := (offset_bounds m (p:=4) (R:=2) (n:=28) (i:=2) (a:=0) (d:=4) (s:=2)
    le_rfl (by decide) le_rfl (by unfold Room; decide) le_rfl).1
  norm_num at h
  linarith

example {Z : ℝ} (m : Model Z) :
    3*row m 4 1 28 1 0*row m 4 3 28 3 0 <
    2*(1-4/(8*28))*row m 4 2 28 1 0*row m 4 2 28 3 0 := by
  have h := diagonal m (p:=4) (R:=2) (i:=1) (s:=1) (n:=28) (a:=0)
    le_rfl (by decide) le_rfl (by unfold Room; decide) le_rfl
  norm_num at h ⊢
  exact h

example {Z : ℝ} (m : Model Z) :
    m.z^2*deltaRow m 4 32 0 4 2 ≤ deltaRow m 4 32 2 0 2 :=
  cassini_step m (p:=4) (R:=2) (i:=0) le_rfl (by decide) le_rfl
    (by unfold Room; decide) le_rfl

example {Z : ℝ} (m : Model Z) {r n p : ℕ} (hp : 55 ≤ p) (hr : 279 ≤ r+1)
    (ho : (r+1)%2=1) (hl : (3*(r+1)+4)*p ≤ n) (hx : m.z/(p:ℝ)^2 ≤ 506) :
    (1-(p:ℝ)/(8*n))*(row m p (r+2) n r 0*row m p (r+2) n (r+2) 0) ≤
    (1+Switch.loss (r+1) (m.z/(p:ℝ)^2))*row m p (r+2) n (r+1) 0 ^ 2 :=
  pay_odd m hp hr ho hl le_rfl hx

example : keep 165 1 = 163/165 := by norm_num [keep]

example (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (hz : 0 ≤ z) (hu : z/(c.p:ℝ)^2 ≤ 506) :
    reference c.p c.k z < c.gap z :=
  long_strict c.hp c.hk ⟨le_rfl,le_rfl⟩ hp hk hl hz hu

example (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z) :
    reference 1 1 z < c.gap z :=
  wider_strict le_rfl le_rfl ⟨c.hp,c.hk⟩ (by omega) hp hl hz

example {P K : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hz : 0 ≤ z)
    (hg : c.gap z = reference P K z) (hu : z/(c.p:ℝ)^2 < 506) :
    usable c < (3*slotsAt c+4)*c.p :=
  lt_of_not_ge fun hl => hg.le.not_gt (long_strict hP hK hc hp hk hl hz hu.le)

example (h : c.fits 1 2) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference 1 2 z) : c.p < 128 :=
  long_width le_rfl (by decide) h hl hz hg

example (x : ℝ) (hx : 0 ≤ x) : Low.oddGap 3 x ≤ Low.oddGap 5 (7*x/5) := by
  apply odd_index (by decide) (by decide) (by decide) hx (by linarith)
  norm_num
  linarith

example (p : ℕ) (hp : 1 ≤ p) :
    piece p 4 2 3 3*piece p 6 3 3 0 ≤
    64*(piece p 5 3 3 1*piece p 5 2 3 2) :=
  unchanged (s:=4) (q:=2) (w:=2) (i:=3) (j:=3) (t:=1) (v:=0)
    hp (by decide) (.inl (by decide))

example : boxes 5 2 2 3 = 35 := by
  rw [boxes_near (by decide : 3 < 5)]
  norm_num [Nat.choose]

example (p : ℕ) (hp : 55 ≤ p) :
    piece p 8 5 1 (2*p+p)*piece p 10 1 4 0 ≤
    25*(piece p 9 4 2 (2*p)*piece p 9 2 3 (0+p)) :=
  transfer (s:=8) (q:=4) (w:=1) (i:=1) (j:=3) (t:=2*p) (v:=0) (d:=2)
    hp (by decide) (by omega) (by decide) (by omega) (.inr (by decide))

example (p : ℕ) (hp : 32 ≤ p) :
    5*((6:ℝ)*p)^2 * (piece p 5 0 2 (0+p+2) * piece p 7 0 3 0) ≤
    9*(piece p 6 1 2 (0+p) * piece p 6 1 2 (0+p)) := by
  simpa using full_piece (s:=5) (i:=2) (k:=6) (t:=0) hp (by omega) (by decide)

example : 24*(∑ i ∈ range 52, boxes 55 0 3 i) = 52*53*54*55 := by
  apply (four_prefix (by decide : 51 < 55)).trans
  norm_num

example (p : ℕ) (hp : 55 ≤ p) :
    10*((278:ℝ)*p)^2*(piece p 277 0 139 0 * piece p 279 4 138 1) ≤
    piece p 278 3 138 (0+(p-4))*piece p 278 3 138 (1+2) := by
  exact drop_dimer (s:=277) (q:=0) (w:=3) (t:=0) (v:=1) (k:=278) (j:=138)
    hp le_rfl (by decide) (by omega) (by omega) (by decide) (by decide) 138

example :
    piece 55 277 0 139 0 * piece 55 279 10 135 (160+(55-4)) ≤
    85*(piece 55 278 3 138 (0+(55-4))*piece 55 278 7 136 160) := by
  exact return_dimer (p:=55) (s:=277) (q:=0) (w:=7) (t:=0) (v:=160) (k:=278) (j:=135) (i:=138)
    le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

example (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : 4*usable c ≤ 3*(c.k+1)*c.p) :
    dimerScale c.p c.k*(c.row 0 (c.k-1)*c.row 0 (c.k+1)) ≤
    174*dimerScale c.p c.k*c.row 0 c.k^2 := by
  simpa [pairCeiling] using short_product hp hk hn (le_rfl : (0:ℝ) ≤ 0)

example {P K : ℕ} (hP : 1 ≤ P) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : ShortWord c) (hz : 0 ≤ z)
    (hz' : 85*((c.k:ℝ)+1)*((Patterns.firstOddAtLeast K:ℝ)+2) ≤ z/(P:ℝ)^2) :
    reference P K z < c.gap z :=
  short_strict hP hc hp hk hn hz hz'

example (hc : c.fits 100 278) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference 100 278 z) : slotsAt c = 279 := by
  have hp := hc.1
  have hj : Patterns.firstOddAtLeast 278 = 279 := by decide
  rw [← hj]
  apply first_from_width (by decide) (by decide) hc (by omega) hl hz hg
  rw [hj]
  exact le_trans (by decide : 24*(279+6) ≤ 99*97)
    (Nat.mul_le_mul (by omega) (by omega))

example {P K : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z)
    (hn : 12*usable c ≤ (orderAt c-1)*(c.p-1)*(c.p-3)) :
    reference P K z < c.gap z :=
  compensated_strict hP hK hc hp hl hn hz

example {P K : ℕ} (hp : 1 ≤ P) (hb : z ∈ valid P K)
    (hz : 10^28 ≤ z/(P:ℝ)^2) : reference P K z < 1/5 :=
  large_value hp hb le_rfl (by linarith [hb.1]) hz

example (hn : ¬AtMostTwo (valid 55 278)) :
    ∃ z, ∃ c : Center, Tight 55 278 z c := by
  obtain ⟨z,_,c,h⟩ := tight_wide (by decide : 55 ≤ 55) (by decide : 278 ≤ 278) hn
  exact ⟨z,c,h⟩

example : 0 < effective 55 100000 280 (279*55) :=
  (allowance (p:=55) (n:=100000) (s:=280) (M:=279*55)
    (by decide) (by decide) (by decide) (by decide)).pos

example (hc : c.fits 55 278) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference 55 278 z) : slotsAt c = 279 := by
  have hj : Patterns.firstOddAtLeast 278 = 279 := by decide
  have hh := sharp_index (by decide) (by decide) hc hc.1 hc.2 hl hz hg
  have ho := (long_contact (by decide) (by decide) hc hc.1 hc.2 hz hg hl).2.1
  have hm := Patterns.firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho
  have he := (split_index hc.1 (Patterns.firstOddAtLeast_odd 278) ho hm hh).1
  have := hc.1
  omega

example (hz : 0 ≤ z) (he : 0 ≤ firstCoeff 55 571 z) :
    firstCoeff 55 571 z ≤ firstCoeff 55 577 z :=
  coeff_rise (by decide) hz (by decide) (by decide) he (by decide)

example {Z : ℝ} (m : Model Z) (hb : m.boundary = 0) :
    baseline m 278 - baseline m 279 = premium m 279 :=
  baseline_drop m hb (by decide : (278+1)%2=1)

example (h : Tight 55 278 z c) (ha : 0 < firstCoeff 55 279 z) (hl : LongWord c) :
    ∃ hz : 0 ≤ z,
      ¬EnoughMean (c.atWeight z hz).model c.p (usable c) (slotsAt c) (orderAt c) :=
  h.misses_mean (by decide) (by decide) ha.le hl

example (hc : c.fits 55 278) (hl : LongWord c) (hv : z ∈ valid 55 278) :
    reference 55 278 z < c.gap z :=
  long_valid (by decide) (by decide) hc hc.1 hc.2 hl hv

example : valid 1 1 = restrictedSet 1 1 := valid_restricted (by decide) (by decide)

example {Z : ℝ} (m : Model Z) {p n a : ℕ} (h : Tests m p n i a 276) :
    tier m p n i a 278*tier m p (n+2) i a 278 < tier m p (n+1) i a 278^2 :=
  h.length

example {q M v : ℝ} {F : OffsetSum} {n : ℕ} (h : Concentrated F n 276 q M v) :
    3/8 ≤ freeMean (weightedRow F (n+1)) 277-freeMean (weightedRow F n) 277 :=
  h.rise.1

example {Z : ℝ} (m : Model Z) (hb : m.boundary=0) {n : ℕ}
    (hn : 11213 ≤ n) :
    tier m 55 n 278 0 278*tier m 55 (n+2) 278 0 278 <
      tier m 55 (n+1) 278 0 278^2 :=
  middle_length m hb (by decide) (by decide) (by decide) (by omega)

example {Z : ℝ} (m : Model Z) :
    tier m 55 11509 278 0 278*tier m 55 11509 280 0 278 ≤
    (1+Switch.loss 279 (m.z/(55:ℝ)^2))*tier m 55 11509 279 0 278^2 := by
  have h : Central 55 11509 279 278 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  simpa only [Nat.cast_ofNat] using h.odd m (by decide)

example (hc : c.fits 55 278) (ho : slotsAt c%2=1) (hz : 0 ≤ z)
    (hl : 3*(slotsAt c*c.p) ≤ 4*usable c) (hu : usable c ≤ (3*slotsAt c+4)*c.p) :
    reference 55 278 z < c.gap z :=
  central_odd (by decide) (by decide) hc (central_word hc.1 hc.2 hl hu) ho hz

example {Z : ℝ} (m : Model Z) (n : ℕ) (h : Central 55 n 280 279) :
    (280:ℝ)*tier m 55 n 279 0 278*tier m 55 n 281 0 280 <
      279*tier m 55 n 279 0 279*tier m 55 n 281 0 279 := by
  have ht := h.diagonal m
  norm_num at ht
  exact ht

example (hc : c.fits 55 278) (hl : 3*(slotsAt c*c.p) ≤ 4*usable c)
    (hv : z ∈ valid 55 278) : reference 55 278 z < c.gap z :=
  above_valid (by decide) (by decide) hc hc.1 hc.2 hl hv

example : valid 1 1 = reducedSet 1 1 := valid_reduced (by decide) (by decide)

example (hc : c.fits 1 1) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hl : 3*(slotsAt c*c.p) ≤ 4*usable c) (hu : usable c ≤ (3*slotsAt c+4)*c.p)
    (hz : 0 ≤ z) : reference 1 1 z < c.gap z :=
  central_strict (by decide) (by decide) hc hp hk hl hu hz

example (hp : c.p=10) (hk : c.k=50) (hn : c.n ≤ 108) : 1 < c.gap 100 := by
  have hn' : (c.n:ℝ) ≤ 108 := by exact_mod_cast hn
  apply unit_gap (t:=2) (x:=9/10) (by decide) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · norm_num [hp]
  · rw [hk]
    norm_num
    linarith only [hn']
  norm_num [rowError,allowanceAt,discount,hp,hk]

example (hp : 3 ≤ c.p) (hk : 2 ≤ c.k) (hz : 0 ≤ z) (hg : c.gap z ≤ reference 1 1 z) :
    lengthFloor c 2 z :=
  floor_of_le (by decide) (by omega) hk hz hg

example (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : ShortWord c)
    (hz : 0 ≤ z) (hg : c.gap z ≤ reference 1 1 z) :
    (c.p:ℝ)*(2*(c.k:ℝ)-2) < 8*(c.n:ℝ)*Real.log ((c.k:ℝ)+2) :=
  above_floor (by decide) ⟨c.hp,c.hk⟩ hp hk hn hz hg

example (hz : 0 < z) (hi : 0 < c.row z i) (hn : 2 ≤ c.n) :
    balanceAt c z i * backShift c z i = spaceAt c z i-1+backTerm c z i ∧
    spaceAt c z i * aheadShift c z i = balanceAt c z i+1+aheadTerm c z i :=
  ⟨back_law hn hz hi,ahead_law hz hi⟩

example {P K : ℕ} {s : LocalAxis.Side} (h : AxisBand.Point P K s z c) (hz : 0 < z) :
    backSquare c z ≤
      backFactor c z * (backSpeed c z * AxisBand.bend c z-bendAt c.k (backTerm c z)) ∧
    aheadFactor c z * (aheadSpeed c z * AxisBand.bend c z+bendAt c.k (aheadTerm c z)) ≤
      aheadSquare c z :=
  ⟨back_bound h hz,ahead_bound h hz⟩

example (hz : 0 ≤ z) (hk : 132 ≤ c.k) (hn : 2 ≤ c.n) (h : Below c)
    (hi : 0 < c.row z c.k) :
    1/10 ≤ backSpeed c z ∧ 1/10 ≤ aheadSpeed c z :=
  ⟨back_speed h hk hn hz hi,ahead_speed h hk hz hi⟩

example {P K : ℕ} {s : LocalAxis.Side} (h : AxisBand.Point P K s z c)
    (hz : 0 < z) (hp : 2 ≤ c.p) (hk : 132 ≤ c.k) (hn : Below c) :
    lowerFall c z ≤ upperFall c z := by
  obtain ⟨hl,hu⟩ := slope_range h hz hp hk hn
  exact hl.trans hu

example {p b s n r h j : ℕ} (hp : 24 ≤ p) (hb : b ≤ 1) (hs : 2 ≤ s)
    (hn : n+1 ≤ (s-1)*p) (hh : h ≤ j) :
    Space.term p b s (n+1) r h b*Space.term p b s n r j b ≤
      Space.term p b s n r h b*Space.term p b s (n+1) r j b :=
  term_length hp hb hs hn r hh

example (h : Below c) (hp : 24 ≤ c.p) (hk : 12 ≤ c.k)
    (hn : 2 ≤ c.n) (hz : 0 < z) (hr : 0 < c.row z (c.k-1)) :
    rateChange c (c.n-1) (c.k-1) z ≤ 0 ∧ 0 ≤ rateChange c (c.n+1) (c.k-1) z :=
  h.rate_signs hp hk hn le_rfl hz hr

example (x : ℝ) (hx : 0 < x) (hu : x < 1) (hz : 0 ≤ z) :
    arcScan x c.n (arcWords c i z) = (c.row z i:ℂ)*(x:ℂ)^c.n :=
  arc_count c i hx hu hz

example {P K : ℕ} {d : LocalAxis.Side} (h : AxisBand.Point P K d z c)
    (hk : 2 ≤ c.k) (hz : 0 < z) (A B : ArcPanel)
    (ha : 0 ≤ A.adjust) (hb : B.adjust ≤ 0) (x : ℝ) (hx : 0 < x) :
    arcScore c.k x (A.basic c z x) = c.gap z ∧ A.bound c z x ≤ B.bound c z x :=
  ⟨A.gap hz.le h.rows.2.1 hx,
    (A.bound_lower h hk hz hx ha).trans (B.bound_upper h hk hz hx hb)⟩

example {x : ℝ} (h : SaddlePoint c z x) (d : ArcSide) :
    h.leadingRate d x = 0 ∧ HasDerivAt (h.leadingRate d) 0 x := h.cancel d

example {P K : ℕ} (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ a : Center, a.fits P K ∧ ∃ u y, ∃ H : SaddlePoint a u y,
      H.exception ∧ -(a.p:ℝ)*Real.log y < 10*Real.log ((a.k:ℝ)+2) := by
  obtain ⟨a,ha,u,y,H,hr,he⟩ := saddle_wide hp hk hn
  exact ⟨a,ha,u,y,H,he,H.tilt hr⟩

example {x : ℝ} (h : SaddlePoint c z x) (hb : Joint.boundary c = 0) (d : ArcSide) :
    (h.panel d).rateWave c z i x = 0 := h.no_boundary hb d i

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    10^12*waveSD c z x*‖waveOmission w m (h.panel d) c z (waveSpan x)‖ ≤
      3*waveMass c z x c.k := h.truncate hr d w m

example {P K : ℕ} (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ a : Center, a.fits P K ∧ ∃ u, CoreContact a u :=
  core_wide hp hk hn

example {x t : ℝ} (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) :
    ∃ A B : ℂ, PhasePair c.p x (Patterns.Density.share c.p x z) t A B ∧
      1/2 ≤ ‖A-B‖ ∧ ‖A^(slotsAt c-1)-Complex.exp (framePotential (slotsAt c-1) A)‖ ≤
        2/10^17 := by
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Patterns.Density.share c.p x z) t
  exact ⟨A,B,hh,(h.central_pair hk ht hh).2.2,h.leading_power hk ht hh⟩

example {x t : ℝ} {A B : ℂ} (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) (ht : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Patterns.Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖h.atAngle d w m t-frameEstimate w m d c z x t A B‖ ≤
      1/10^16+2/10^17*‖frameAmp w m d c z x t A B‖ :=
  h.frame_single hr he ht hh d w m

example {x t : ℝ} (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (hl : (c.p:ℝ)*|t| ≤ 2) (ht : 10 ≤ |waveSD c z x*t|) :
    ∃ A B : ℂ, PhasePair c.p x (Patterns.Density.share c.p x z) t A B ∧
      ‖A‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14 ∧
      ‖B‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14 := by
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Patterns.Density.share c.p x z) t
  exact ⟨A,B,hh,h.root_tail hk hl ht hh⟩

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    h.slice d m w = (∫ u in (0:ℝ)..trackEnd c z x, h.track d w m u)/Real.pi ∧
      18 ≤ trackEnd c z x := by
  have hk := hr.2.1
  exact ⟨h.slice_track (by omega) d m w,h.track_lower (h.core_scope hr)⟩

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) (hl : trackRatio c z x ≤ 10)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-(h.centralTrack d m w+h.outerTrack d m w)| ≤ 11/10^7 :=
  h.track_ten hr he hl d m w

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range) (hk : 5000000 ≤ c.k)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.prefixTrack d m w (2*waveSD c z x/c.p)| ≤ 3/10^12 :=
  h.outer_main hr hk d m w

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) (hk : 5000000 ≤ c.k)
    (hl : trackRatio c z x ≤ 10) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤ 11/10^7 :=
  h.central_large_ten hr he hk hl d m w

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    2*(h.full d .count).curv ≤ (h.full d .count).mid :=
  h.focus_flat hr d

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) (hk : 5000000 ≤ c.k) (d : ArcSide)
    (hg : h.score < 944/1000) :
    (∫ u in (0:ℝ)..10, h.focus d (948/1000) u) ≤
      69/10^12*(1+Patterns.Density.profile c.p x z)*Real.pi :=
  h.focus_signed_late hr he hk d hg

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) :
    41/100 < Patterns.Density.share c.p x z ∧
      Patterns.Density.profile c.p x z < 10073/10000 :=
  ⟨h.bell_exclude hr hk he,h.bell_flat hr hk he⟩

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k)
    (he : 1/4 ≤ Patterns.Density.share c.p x z)
    (hv : 73/10000 ≤ Patterns.Density.profile c.p x z) :
    (Patterns.Density.profile c.p x z-73/10000)*scale 1 c.k < c.gap z :=
  h.bell_gap hr hk he hv

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k)
    (he : 1/4 ≤ Patterns.Density.share c.p x z) (hg : h.score < 944/1000) :
    Patterns.Density.profile c.p x z < 9514/10000 :=
  h.bell_after hr hk he hg

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    41/100 < Patterns.Density.share c.p x z ∧
      Patterns.Density.profile c.p x z < 10073/10000 :=
  ⟨h.large_share hr hk,h.bell_flat hr hk (h.thin_exclude hr hk).le⟩

example {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧ h.exception ∧
      41/100 < Patterns.Density.share c.p x z ∧
      Patterns.Density.profile c.p x z < 10073/10000 ∧
      (h.score < 944/1000 → Patterns.Density.profile c.p x z < 9514/10000) :=
  thin_wide hp hk hn

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    AxisPressure.width c.p x < 9/100 ∧ 41/100 < radialLoss c.p x ∧
      (z/(c.p:ℝ)^2 < 506 → 11/200 < AxisPressure.width c.p x ∧
        1/2 < Patterns.Density.share c.p x z) :=
  h.radial_range hr hk

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    saddlePrediction c z x < 33/200 ∧
      (z/(c.p:ℝ)^2 < 506 → 29/10000 < saddlePrediction c z x) :=
  h.slope_prediction hr hk

example {P K : ℕ} (hp : 1 ≤ P) (hk : 90000 ≤ K) (hz : 0 < z)
    (hu : z ≤ 506*((max P 55:ℕ):ℝ)^2) :
    AxisBand.drop P (Patterns.firstOddAtLeast K) z < 1/10^12 :=
  precise_drop hp hk hz hu

example {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧ h.discrepancy :=
  precise_wide hp hk hn

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range) (o : ArcSide) :
    coreQuartic c.k (saddleScale c) (o.orient*slopeWeight c z x)
      (h.normalized o .count) (h.normalized o .move) (h.normalized o .rate) =
        coreMass c z x^4*h.signedBound o :=
  h.normal_slope hr o

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) :
    saddlePrediction c z x = 2*(focusDrift c z x*slopeGain c z x-
      focusDrift c z x^2*slopeCurve o c z x)-o.orient*slopeWeight c z x*focusDrift c z x^2 :=
  h.oriented_prediction hr hk o

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    (c.p:ℝ)/waveSD c z x ≤ 1/4000000 ∧
      (z/(c.p:ℝ)^2 < 506 → (c.p:ℝ)/waveSD c z x ≤ 1/100000000) :=
  h.frequency hr hk

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) {u E : ℝ}
    (hl : 1/10^10 ≤ E) (he : E ≤ 1/100) (hm : h.modelError o u E) :
    |h.signedBound o-saddlePrediction c z x| ≤ 7*E :=
  h.model_slope hr hk o hl he hm

example {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧
      ∃ o : ArcSide, slopeSide o c z ∧ ∀ u : ℝ, ∃ m : WaveMode, ∃ w : WavePart,
        slopeTolerance o < |u*w.read (h.normalized o m)-w.read (slopeModel o c z x m)| :=
  slope_obstruction hp hk hn

example {x : ℝ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.normalized o m)-m.normalizer c z x*h.centralTrack o m w| ≤ 1/5000000 :=
  h.central_normalized hr hk o m w

example {p : ℕ} {x : ℝ} (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, phaseLength p x j^3*x^(j+1)) = cubicTile p x*Patterns.Density.words p x :=
  cubic_sum hp hx hu

example {c : Center} {z x t : ℝ} {U V : ℂ} (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (ht : 0 ≤ t)
    (hb : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V) :
    ‖waveMain o c z x (arcPoint x t) (U-V)-↑(slopeCurve o c z x*(waveSD c z x*t)^2:ℝ)‖ ≤
      11*((c.p:ℝ)*t)*(waveSD c z x*t)^2 :=
  h.main_fit hr hk o ht hb hh

example {c : Center} {z x t : ℝ} {A B : ℂ} {h : SaddlePoint c z x}
    (b : BellWindow h t A B) (hk : 1000000000000000000 ≤ c.k) (m : WaveMode) (o : ArcSide) :
    let u := waveSD c z x*t
    ‖centralLevel m o c z x t A B-modelLevel m o c z x u‖ ≤
      levelCost u*((c.p:ℝ)*t)*bellWeight u :=
  b.level_error hk m o

example : (∫ u in (0:ℝ)..10, centralMajor u) ≤ 5805 := central_major_bound

example {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K) :=
  large_cutoff hp hk

example : AtMostTwo (valid 55 1000000000000000000) :=
  large_cutoff (by decide) le_rfl

example {p : ℕ} {x z : ℝ} (hp : 0 < p) (hu : p ≤ 54)
    (hx : 0 < x) (ht : x < 1) (hz : 0 < z) :
    2/13 ≤ Patterns.Density.profile p x z :=
  compact_density hp hu hx ht hz

example {P K : ℕ} {z : ℝ} (h : remoteRegion P K z) : (K:ℝ) < Real.exp 129 :=
  remote_cutoff h

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) (hu : P ≤ 17)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ compactEntry P K c z :=
  compact_entry_needed hp hk (.inl hu) hn

example {i : ℕ} {x : ℝ} (hi : 1000000000000000000 ≤ i)
    (hx : 0 ≤ x) (hu : x ≤ 1530650) :
    ((i:ℝ)+1)^2*Patterns.Weighted.Switch.loss i x ≤ 1/1000 :=
  compact_loss hi hx hu

example {P K : ℕ} {c : Center} {z : ℝ} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hw : 4 ≤ c.p) (hs : 1000000000000000000 ≤ c.k)
    (hl : LongWord c) (hz : 1 ≤ z) (hu : z ≤ 1530650) :
    reference P K z < c.gap z :=
  compact_long hp hk hc hw hs hl hz hu

example {P K : ℕ} (hp : 4 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hu : P ≤ 17) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ¬LongWord c ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ compactEntry P K c z :=
  short_entry_needed hp hk (.inl hu) hn

example {Z : ℝ} (m : Model Z) :
    0 ≤ spread (tier m 1 18 2 0) 2 ∧ spread (tier m 1 18 2 0) 2 ≤ 1/2 := by
  have h := deep_variance_bound m (p:=1) (R:=2) (n:=18) (i:=2) (a:=0) (s:=2)
    le_rfl (by decide) le_rfl (by unfold DeepRoom; decide) le_rfl
  norm_num at h ⊢
  exact h

example {P K : ℕ} {c : Center} {z : ℝ} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hs : 1000000000000000000 ≤ c.k) (hl : DeepWord c)
    (hz : 1 ≤ z) (hu : z ≤ 1530650) :
    reference P K z < c.gap z :=
  deep_compact_long hp hk hc hs hl hz hu

example {K : ℕ} (hk : 1000000000000000000 ≤ K) (hn : ¬AtMostTwo (valid 1 K)) :
    ∃ c : Center, c.fits 1 K ∧ c.p ≤ 54 ∧ c.n < 163*c.k ∧
      ∃ z, 1 < z ∧ 0 < firstCoeff 1 (firstOddAtLeast K) z ∧ boundedEntry 1 K c z :=
  bounded_entry_needed le_rfl hk (.inl (by decide)) hn

example {P K : ℕ} {z : ℝ} (hp : 1 ≤ P) (hu : P ≤ 55)
    (hk : 1000000000000000000 ≤ K) (hz : 1187800 ≤ z)
    (ht : z ≤ 10^32*(P:ℝ)^2) : z ∉ valid P K :=
  entry_forbidden hp hu hk hz ht

example {K : ℕ} {z : ℝ} (hk : 1000000000000000000 ≤ K)
    (hv : z ∈ valid 17 K) : z < 1187800 :=
  valid_compact (by decide) (by decide) hk (.inl le_rfl) hv

example {P K : ℕ} (hp : 1 ≤ P) (hu : P ≤ 17) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ c.n < 163*c.k ∧
      ∃ z, 1 < z ∧ z < 1187800 ∧ boundedEntry P K c z :=
  localized_entry hp hk (.inl hu) hn

example {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ u y : ℝ, 0 < u ∧ g*u = y ∧ 0 ≤ Packed.valueAt (Packed.form 2 u y) t :=
  (Packed.cover2 hg).bound ht hu

example {g : ℝ} (hg : 0 ≤ g) : Packed.Covered 54 g :=
  Packed.cover54 hg

example {p : ℕ} {g : ℝ} (hp : 2 ≤ p) (hw : p ≤ 54) (hg : 0 ≤ g) :
    Packed.Covered p g := Packed.covered hp hw hg

example {p : ℕ} {x z : ℝ} (hp : 1 ≤ p) (hw : p ≤ 54)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : z ≤ 1187800) :
    1 < Patterns.Density.profile p x z :=
  compact_profile hp hw hx hu hz ht

example {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    (1+Patterns.Density.share 54 x 1187800)*(1+Patterns.Density.geom x)/2048 ≤
      Patterns.Density.slope 54 x (Patterns.Density.share 54 x 1187800)^2 -
        Patterns.Density.spread 54 x (Patterns.Density.share 54 x 1187800) :=
  compact_margin (by decide) (by decide) hx hu (by norm_num) le_rfl

example (hz : 0 < z) (h : AxisBand.Supported c z) :
    ∃! x, SaddleAt c z x := full_radius hz h

example {x : ℝ} (h : SaddleAt c z x) (hz : 0 < z) (hw : c.p ≤ 54)
    (hn : c.n < 163*c.k) (ht : z ≤ 1187800) :
    1+3/5000000 < Patterns.Density.profile c.p x z :=
  h.profile_excess hz hw hn ht

example {K : ℕ} (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid 1 K)) :
    ∃ c : Center, c.fits 1 K ∧ ∃ z x, boundedEntry 1 K c z ∧ CompactScan c z x :=
  scan_needed le_rfl hk (.inl (by decide)) hn

example (hp : 4 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+4000) :
    1 < c.gap z := edge_four hp hk hz ht hn

example (hp : 5 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+10000000) :
    1 < c.gap z := edge_five hp hk hz ht hn

example (hp : 18 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 4*(c.k:ℝ)^2) (hn : c.n ≤ 2*c.k+10000000000000) :
    1 < c.gap z := edge_quadratic hp hk hz ht hn

example (hp : c.p = 3) (hk : 1000000000000000000 ≤ c.k) (hz : 0 ≤ z)
    (hn : c.n ≤ 2*c.k+100000) : 1 < c.gap z := edge_three hp hk hz hn

example {x : ℝ} (h : CompactScan c z x) (hp : c.p = 3) :
    49000 < waveSD c z x^2 := (h.three hp).2

example (hp : c.p = 2) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+100000) :
    1 < c.gap z := edge_two hp hk hz ht hn

example {x : ℝ} (h : CompactScan c z x) (hp : c.p = 2) :
    49000 < waveSD c z x^2 := (h.two hp).2

example (hp : c.p = 1) (hk : 1000000000000000000 ≤ c.k) (hz : 0 ≤ z)
    (ht : z ≤ 1187800) (hn : 2*c.n ≤ 3*c.k+6000) : 1 < c.gap z :=
  edge_one hp hk hz ht hn

example {x : ℝ} (h : CompactScan c z x) : 1199 < waveSD c z x^2 := h.total

example {x b : ℝ} (h : PulseData c z x b) : 100 < pulseEnd c z x := h.full

example {x : ℝ} (h : CompactScan c z x) : pulseArea c z x 1 < 0 := h.area

example {x b : ℝ} (h : SaddleAt c z x) (hz : 0 < z) :
    waveSD c z x * Real.pi * testAt c z x b = pulseMass c z x * pulseArea c z x b :=
  h.pulse_area hz b

example {x t : ℝ} {A B : ℂ} (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : |t| ≤ Real.pi) (q : PhasePair c.p x (Patterns.Density.share c.p x z) t A B) :
    ‖A^(slotsAt c-1)‖ ≤ Real.exp (-((waveSD c z x*t)^2/13)) ∧
    ‖B^(slotsAt c-1)‖ ≤ Real.exp (-(waveSD c z x^2/10)) := by
  obtain ⟨ha,hb,_⟩ := h.powers hu ht q
  exact ⟨ha,hb⟩

example {x : ℝ} (h : CompactScan c z x) (hu : x ≤ 1/1000000000) :
    (∫ u in (0:ℝ)..16, pulseRead c z x (1+1/10^12) u) < Patterns.Density.profile c.p x z/50000 :=
  h.tiny_center hu

example {x t : ℝ} (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : 0 ≤ t) (hl : t ≤ 1) :
    let e := Patterns.Density.share c.p x z
    let v := (1+waveRatio e)*(t^2*Patterns.Density.spread c.p x e)
    ‖phaseLinear c.p x e t+phaseConstant c.p x e t-1+↑(v/2:ℝ)‖ ≤ t/2*v :=
  h.tiny_average hu ht hl

example {x u : ℝ} {A B : ℂ} (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8)
    (hh : PhasePair c.p x (Patterns.Density.share c.p x z) (u/waveSD c z x) A B)
    (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) :
    ‖A^(slotsAt c-1)-(bellModel u:ℂ)‖ ≤ (u/68+1/1000)*u^2*bellWeight u :=
  (h.tiny_window hx hu hl hh ha).2

example {x u : ℝ} {A B : ℂ} (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8)
    (hh : PhasePair c.p x (Patterns.Density.share c.p x z) (u/waveSD c z x) A B)
    (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    ‖tinyAmp c z x (u/waveSD c z x) A B-1‖ ≤ 201/100*(u/waveSD c z x)+1/10000 :=
  (h.tiny_envelope hx hu hl hh ha hd).2

example {x : ℝ} (h : CompactScan c z x) : 1/1000000000 < x :=
  h.radius_floor

example : (∫ u in (0:ℝ)..8, tinyError u) ≤ 1957/2000 := tiny_error_integral

example {z' x : ℝ} (h : CompactScan c z' x) : ∃ m : ℕ, CompactBand c z' x m :=
  h.band

example {m : ℕ} {x : ℝ} (h : CompactBand c z x m) :
    pulseEnd c z x*broadWaste c ≤ 1/10^12 :=
  h.waste

example {x : ℝ} (h : CompactScan c z x) :
    (∫ u in (0:ℝ)..10, pulseRead c z x (1+1/10^12) u) < Patterns.Density.profile c.p x z/10^9 :=
  h.center_budget

example {m : ℕ} {x b u : ℝ} {A B : ℂ} (h : BroadWindow c z x b m)
    (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Patterns.Density.share c.p x z) (u/waveSD c z x) A B) :
    let d := (m:ℝ)*(u/waveSD c z x)
    let E := broadEnvelope c z x (u/waveSD c z x) A B-(bellModel u:ℂ)
    |E.re| ≤ (40+31*u^2+5*u^4)*d^2*bellWeight u :=
  (h.envelope hu (h.central_angle hu hl) hq).2

example {x : ℝ} (h : CompactScan c z x) : False := h.impossible

example (hp : 1 ≤ P) (hl : P ≤ 17) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K) :=
  compact_cutoff hp hk (.inl hl)

example (hp : 1 ≤ P) (hk : 2*10^56 ≤ K) : AtMostTwo (valid P K) :=
  global_cutoff hp hk

example : FiniteAxis.Universal ↔
    (∀ p k : ℕ, 1 ≤ p → 1 ≤ k → k < 1000000000000000000 → AtMostTwo (valid p k)) ∧
    (∀ p k : ℕ, 18 ≤ p → p ≤ 54 → 1000000000000000000 ≤ k →
      (k:ℝ) < Real.exp 129 → AtMostTwo (valid p k)) :=
  universal_cutoffs

example {x b : ℝ} (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    (slotsAt c:ℝ)*Patterns.Density.share c.p x z < 100000 ∧ 1/10 < x :=
  h.short_small_share hs

example {x b : ℝ} (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    1/10 < x ∧ Patterns.Density.share c.p x z ≤ 1/10^13 ∧ (slotsAt c:ℝ) ≤ 10^63 :=
  h.short_needed hs

example {x b : ℝ} (h : FarCandidate P K c z x b) :
    -2 ≤ farLevel P K z ∧ farLevel P K z ≤ 1 ∧ c.gap z ≤ farLevel P K z :=
  h.level

example {x b : ℝ} (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    4*(slotsAt c:ℝ)*Real.exp (-(2*((slotsAt c:ℝ)-1)*Patterns.Density.share c.p x z)) ≤
      farLoad P K z+8/25 :=
  h.prefactor hs

example {x b : ℝ} (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    143/100 ≤ Patterns.Density.profile c.p x z :=
  (show FarShort P K c z x b from ⟨h,hs⟩).profile_floor

example {x b u : ℝ} {A B : ℂ} (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Patterns.Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖pulseBranch c z x (farLevel P K z+1/10^12) (u/waveSD c z x) B A‖ ≤
      (farLoad P K z+17/50)*bellModel u :=
  h.second_center hu hl hq

example {x b : ℝ} (h : FarShort P K c z x b) : False :=
  h.impossible

example (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), FarCandidate P K c z x b ∧ LongWord c ∧
      remoteLong P K c z ∧ pulseArea c z x (farLevel P K z) < 0 :=
  far_long_only hp hk hn

example (n s : ℕ) :
    highCubic (highChoose (n+3) (s+3)) (highChoose (n+2) (s+2))
      (highChoose (n+1) (s+1)) (highChoose n s) ((n:ℝ)-i) ≤ highChoose (i+3) (s+3) :=
  high_cubic n s i

example {Z : ℝ} (m : Model Z) {p n r s : ℕ} (h : HighRange p n r s) (ho : r%2=1) :
    tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
      (1+Switch.loss r (m.z/highWidth p n s^2))*tier m p n r 0 s^2 :=
  h.common m ho

example {Z : ℝ} {m : Model Z} {p n r s : ℕ} (h : HighRow m p n r s) :
    1+Switch.loss r (m.z/highWidth p n s^2) ≤
      (1+Switch.loss r (m.z/(p:ℝ)^2))*(1+highMargin m p n r s) :=
  h.loss_paid

example (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ (Z : ℝ) (m : Model Z) (p n r s : ℕ), HighRow m p n r s ∧ ¬highMean m p n r s :=
  high_obstruction hp hk hn

example {Z : ℝ} {m : Model Z} {p n r s a h : ℕ} (H : HighRow m p n r s)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    spread (tier m p n i a) h ≤ 40000000000*(p:ℝ)^2 :=
  H.variance ha hh

example {Z : ℝ} {m : Model Z} {p n r s : ℕ} (H : HighRow m p n r s) :
    freeMean (tier m p n (r+1) 0) s ≤ (n:ℝ)-49/100*((p:ℝ)*s) :=
  H.right_mean

example {Z : ℝ} {m : Model Z} {p n r s d : ℕ} (H : HighRow m p n r s)
    (hi : i ≤ r) (hd : d ≤ p) :
    (1-loadFactor p n s/10000000)*d ≤
      freeMean (tier m p n i 0) s-freeMean (tier m p n i d) s :=
  (H.shift hi hd).1

example {Z : ℝ} {m : Model Z} {p n r s : ℕ} (H : HighRow m p n r s) (hi : i ≤ r) :
    |conditional m p n i s-lead m i| ≤ 6*loadFactor p n s*conditional m p n i s :=
  H.fraction hi

example {Z : ℝ} {m : Model Z} {p n r s : ℕ} (H : HighRow m p n r s) (hi : i ≤ r) :
    |meanError m p n i s| ≤ (6+(i:ℝ)/10000000)*p*loadFactor p n s :=
  H.accumulate hi

example {Z : ℝ} {m : Model Z} {p n r s : ℕ} (H : HighRow m p n r s) :
    highMean m p n r s :=
  H.estimate

example (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K) :=
  all_widths_cutoff hp hk

example : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 → AtMostTwo (valid P K) :=
  universal_below

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : c.p ≤ 54) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z < 1187800) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z :=
  compact_score hp hk hc hw hh hz ht hi

example {J : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hJ : 1000000000000000000 ≤ J+1) (hz : 0 ≤ z) (ht : z < 1187800) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K J ∧
      ∀ c : Center, c.fits P K → J < c.k → 55 ≤ c.p → Below c →
        0 < c.row z c.k → reference P K z ≤ c.gap z :=
  compact_window hp hk hj hJ hz ht

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hz : 0 ≤ z) (ht : z ≤ 1187190.2024) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K 999999999999999999 :=
  tail_window hp hk hu (by norm_num) hz ht

example (hp : 55 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K 999999999999999999 :=
  tail_low hp hk hu

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990) :
    ∃ N, ∀ z ∈ Set.Icc (0:ℝ) 1187190.2024,
      z ∈ valid P K ↔ LongPattern.WindowTest P K 999999999999999999 N z :=
  tail_bounded hp hk hu

example {b x : ℝ} (h : FarBand c z x b) (hs : ¬LongWord c) :
    (slotsAt c:ℝ)*Patterns.Density.share c.p x z < 100000 :=
  h.sparse hs

example (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z, z ∈ valid P K ↔ LongPattern.WindowTest P K J N z :=
  tail_global_list hp hw hk hu hj

example (hp : 1 ≤ P) (hw : P ≤ c.p) (hl : 6 ≤ c.p)
    (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 ≤
      2784+152/5*(z/(P:ℝ)^2/(c.k:ℝ)^2) :=
  loose_ratio hp hw hl hk hz

example (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123) :
    valid P K = LongPattern.window P K 999999999999999999 :=
  middle_exact hp hw hk hu (by norm_num)

example (hp : 18 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K 999999999999999999 :=
  middle_low hp hk hu

example (hp : 6 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K (10^40-1) :=
  (lowRange.low hp hu).window hk (by norm_num)

example (hp : 6 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z ∈ cap P K, LongPattern.FullList P K J N z :=
  lowRange.full_cap (.inl ⟨hp,hw,hu⟩) hk hj

example {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2*(8:ℝ)+2)*(edgeMixed x y (i+4)*edgeMixed x y i) ≤
      (2*(8:ℝ)-1)*edgeMixed x y (i+2)^2 ∨ 8 < i := by
  rcases le_or_gt i 8 with h|h
  · left
    simpa using mixed_minor hx hy (le_refl 8) h
  exact Or.inr h

example (hp : c.p=4) (hk : 10^160 ≤ c.k) (hz : 0 ≤ z)
    (hn : c.n ≤ 2*c.k+10^45) : 1 < c.gap z :=
  edge_four_all hp hk hz hn

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 123) (hc : c.fits P K)
    (hl : 4 ≤ c.p) (hw : c.p ≤ 54) (hh : 10^160 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 6000000000000*c.k) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z :=
  narrow_linear hp hk hu hc hl hw hh hz ht hi

example (hp : 1 ≤ P) (hw : P ≤ c.p)
    (hl : 4 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 ≤
      stripCost c.p*(174+19/10*(z/(P:ℝ)^2/(c.k:ℝ)^2)) :=
  strip_ratio hp hw hl hk hz

example (hk : 1 ≤ K) (hu : K ≤ 123) :
    valid 4 K = LongPattern.window 4 K (10^160-1) :=
  four_window le_rfl (by decide) hk hu (by norm_num)

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K (10^160-1) :=
  low_window hp hk hu

example (hp : 1 ≤ P) (hw : P ≤ 16) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) :
    valid P K = LongPattern.window P K 999999999999999999 :=
  sixteen_window hp hw hk hu hj (by norm_num)

example (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) :
    ∃ N, ∀ z, z ∈ valid P K ↔ LongPattern.WindowTest P K (10^160-1) N z :=
  initialRange.global_list (.inl ⟨hp,hw,hu⟩) hk hj

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z ∈ cap P K, LongPattern.FullList P K J N z :=
  (initialRange.low hp hu).full_cap hk hj

example {N r : ℕ} {f : ℕ → ℝ} (h : HitULC r f) (ht : f N=0) :
    (r:ℝ)*(hitSecond N f*hitTotal N f-hitFirst N f^2) ≤
    hitFirst N f*(r*hitTotal N f-hitFirst N f) :=
  h.variance ht

example {A B : ℝ} (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k)
    (hitCoeff c (c.k+1))) (hu : HitULC (slotsAt c) (hitCoeff c c.k))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(A*z+B/4) ≤ c.gap z :=
  hit_gap h hu ha hb hz hi

example (h : HitPairs c.k (4/5) 0 (hitCoeff c (c.k-1)) (hitCoeff c c.k)
    (hitCoeff c (c.k+1))) (hu : HitULC (slotsAt c) (hitCoeff c c.k))
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z :=
  hit_first h hu hz hi

example {f : ℕ → ℝ} (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+1)-pileRatio f (s+2) t) ≤
      (1-pileRatio f (s+2) t)^2 :=
  h.ratio_next s t

example {f : ℕ → ℝ} (h : HitBase f) (s t d : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+d)-pileRatio f (s+4) t) ≤
      2*pileRatio f (s+4) t*(1-pileRatio f (s+4) t)+
        (d:ℝ)*(1-pileRatio f (s+4) t)^2 :=
  h.peel_block s t d

example (d s : ℕ) (f : ℕ → ℝ) (h : HitBase f) :
    Patterns.Length.Precedes (Patterns.Conv.convolve (hitSquare d) (hitPile f (s+2)))
      (hitLag (d+1) (hitPile f (s+2))) := h.square_order d s

example (d n : ℕ) :
    boxes (d+2) 1 2 n =
      ((d:ℝ)+2)^2*hitLag (d+1) hitRamp n + hitWedge d n := wedge_split d n

example (f : ℕ → ℝ) (h : HitBase f) (s d t : ℕ) (hs : 3 ≤ s) :
    3*((s:ℝ)+2)*(Patterns.Conv.convolve (hitSquare d)
        (Patterns.Conv.convolve (hitSquare d) (hitPile f (s+4))) (d+(d+t)) *
      hitPile f (s+4) t - (Patterns.Conv.convolve (hitSquare d) (hitPile f (s+4)) (d+t))^2) ≤
      5*(Patterns.Conv.convolve (hitSquare d) (hitPile f (s+4)) (d+t))^2 :=
  h.two_shifts hs d t

example (d : ℕ) :
    28/75*((d:ℝ)+2)^2*(d:ℝ)^2 ≤ ∑ i ∈ range (d+1), (i:ℝ)*hitWedge d i :=
  wedge_floor d

example {p q s t n : ℕ} (hp : 1 ≤ p) (ht : t ≤ n) (hq : q ≤ s+1) (w : ℕ) :
    hitOdds p s q n ≤ 4*hitOdds p s w t :=
  odds_four hp ht hq w

example {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : A*D ≤ 4*B*C) : 3*(A*D-B*C) ≤ (A+B)*(C+D) :=
  share_third ha hb hc hd he

example {q m s : ℕ} (hq : 2 ≤ q) (hm : q+1 ≤ m) (hs : q+1 ≤ s) :
    hitCost q m ((1+markExtra q m/3)*shiftCost s) :=
  marked_cost hq hm hs

example {q m j : ℕ} {A B C x : ℝ} (hj : 1 ≤ j) (hq : 2 ≤ q) (hm : m = q+j)
    (hc : hitCost q m x) (hh : A*C ≤ x*B^2) :
    hitLocal j m (((m+1).choose (j-1):ℝ)*A) ((m.choose j:ℝ)*B)
      (((m-1).choose (j+1):ℝ)*C) :=
  hit_combine hj hq hm hc hh

example {p b s r : ℕ} (hp : 2 ≤ p) (hb : b ≤ 1) (hr : r ≤ s+1)
    (n : ℕ) : HitULC r (hitLine p b s n r) :=
  line_ulc hp hb hr n

example (hp : 2 ≤ c.p) :
    HitULC (slotsAt c) (hitCoeff c c.k) :=
  hit_ulc hp

example {A B : ℝ} (hp : 2 ≤ c.p)
    (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(A*z+B/4) ≤ c.gap z :=
  hit_pair_gap hp h ha hb hz hi

example {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    boxes p 3 4 (p-2+(p-2+t)) * boxes p 3 0 t ≤ 2*boxes p 3 2 (p-2+t)^2 :=
  three_boxes hp t

example (hp : 2 ≤ c.p) (j : ℕ) (hj : 1 ≤ j) :
    ((j:ℝ)+1)*((slotsAt c:ℝ)-j+1)*(hitCoeff c c.k (j-1)*hitCoeff c c.k (j+1)) ≤
      (j:ℝ)*((slotsAt c:ℝ)-j)*hitCoeff c c.k j^2 :=
  hit_adjacent (hit_ulc hp) hj

example (b s n r : ℕ) (hb : b ≤ 1) : HitULC r (hitLine 1 b s n r) :=
  one_line_ulc hb s n r

example (k : ℕ) : HitULC (k+Patterns.Weighted.Joint.rowShift c) (hitCoeff c k) :=
  all_hit_ulc_at c k

example : HitULC (slotsAt c) (hitCoeff c c.k) := all_hit_ulc c

example (j : ℕ) (hj : 1 ≤ j) :
    ((j:ℝ)+1)*((slotsAt c:ℝ)-j+1)*(hitCoeff c c.k (j-1)*hitCoeff c c.k (j+1)) ≤
      (j:ℝ)*((slotsAt c:ℝ)-j)*hitCoeff c c.k j^2 :=
  all_hit_adjacent c hj

example (j : ℕ) :
    hitCoeff c (c.k-1) j * hitCoeff c (c.k+1) j ≤ hitCoeff c c.k j ^ 2 :=
  hit_diagonal c j

example {A B : ℝ} (h : OffHits c A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(A*z+B/4) ≤ c.gap z :=
  h.gap ha hb hz hi

example {p k s r w u v : ℕ} (h : PairFrame p k s r w u v) (a : ℕ) :
    sliceStart p s w v a < sliceStart p s r u a ∧
      sliceStart p s r u a ≤ sliceStart p s w v a + (p-1)*(u-v) :=
  h.distance a

example {x y U V : ℝ} (hv : 0 < V) (hv' : V ≤ U) (hu : U ≤ y*V)
    (hy : (y-1)^2 ≤ x*y) : (U-V)^2 ≤ x*(U*V) :=
  ratio_majorant hv hv' hu hy

example {A B : ℝ} (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (h : ∀ r w u v, PairFrame c.p c.k (orderAt c) r w u v →
      ScoreSlice.Pays c.k u v A B (rawSlice c.p (orderAt c) c.n r u (Patterns.Weighted.Joint.offset c))
        (rawSlice c.p (orderAt c) c.n w v (Patterns.Weighted.Joint.offset c))) :
    OffHits c A B := off_of_frame hp hk h

example {d : ℕ} (hd : 5 ≤ d) :
    (d:ℝ)^2*(d-1:ℝ) ≤ ((d+5).choose 7:ℝ) ∧
    ((d:ℝ)+1)^2*(d:ℝ)^2*(d-1:ℝ) ≤ 32*((d+5).choose 7:ℝ) :=
  seventh_bound hd

example {p k s r w u v a n : ℕ} {A B : ℝ} (h : PairFrame p k s r w u v)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (he : EdgeRate p A)
    (hl : (rawSlice p s n r u a).forward (rawSlice p s n w v a))
    (hn : n < sliceStart p s r u a) :
    ScoreSlice.Pays k u v A B (rawSlice p s n r u a) (rawSlice p s n w v a) :=
  h.forward_edge hp ha he hl hn

example {p k s r w u v a n : ℕ} {A B : ℝ} (h : PairFrame p k s r w u v)
    (ha : 12 ≤ A*((p:ℝ)*(p-1:ℝ)))
    (hl : (rawSlice p s n r u a).reverse (rawSlice p s n w v a))
    (hi : 2*u=r+1) :
    ScoreSlice.Pays k u v A B (rawSlice p s n r u a) (rawSlice p s n w v a) :=
  h.reverse_edge ha hl hi

example {p s q t v : ℕ} (hp : 1 ≤ p) (ht : t ≤ v) (d : ℕ) :
    ((s:ℝ)+1)*(s+2)*scoreRate p s (q+d) v ≤
      ((s:ℝ)+d+1)*((s:ℝ)+d+2)*scoreRate p s q t :=
  score_rate_move hp ht s q d

example {p s q t v u : ℕ} {U V : ℝ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q+2*i ≤ s+1)
    (ht : t ≤ v) (hw : v ≤ t+p*i) (hu : q ≤ u)
    (hV : (0:ℝ) < V) (hU : V ≤ U)
    (h : ∀ y : ℝ, 0 ≤ y → scoreRate p s q t ≤ y*scoreRate p s u v → U ≤ y*V) :
    (U-V)^2 ≤ 16*(((v:ℝ)-t)/(t+1:ℝ))^2*(U*V) :=
  score_rate_distortion hp hs hq ht hw hu hV hU h

example {p s r t a n : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) (hr : 2*i ≤ r)
    (ht : n=sliceStart p s r i a+t) :
    (((r-2*i:ℕ):ℝ)+1)*(((r-2*i:ℕ):ℝ)+2)*(rawSlice p s n r i a).prev =
      (((r-i:ℕ):ℝ)+1)*i*prevRate p s (r-2*i) t*(rawSlice p s n r i a).mid :=
  raw_prev_rate hp hi hr ht

example {A B : ℝ} (hp : 5 ≤ c.p) (hk : 4 ≤ c.k) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : EdgeRate c.p A)
    (hf : ForwardCertificate c.p c.k (orderAt c) A B)
    (hr : ReverseCertificate c.p c.k (orderAt c) A B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(A*z+B/4) ≤ c.gap z :=
  (off_of_certificates hp hk ha hb he hf hr).gap ha hb hz hi

example {p s : ℕ} (hp : 5 ≤ p) (hs : 16 ≤ s) (q t : ℕ) :
    13/15*(p:ℝ)^2 ≤ prevRate p s q t := prev_rate_floor hp hs q t

example {p s : ℕ} (hp : 5 ≤ p) (hs : 16 ≤ s) (k : ℕ) :
    ReverseCertificate p k s 1 2000 :=
  reverse_certificate hp hs (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl⟩) k

example {A : ℝ} (hp : 5 ≤ c.p) (hk : 16 ≤ c.k) (ha : 0 ≤ A)
    (he : EdgeRate c.p A) (hu : 200 ≤ A*(c.p:ℝ)^2)
    (hf : ForwardCertificate c.p c.k (orderAt c) A 0) : OffHits c A 0 :=
  off_of_forward hp hk ha le_rfl he (Or.inl hu) hf

example {p s : ℕ} (hp : 15 ≤ p) (hs : 16 ≤ s) (q t : ℕ) :
    2/25*boxScale p s^2*((p:ℝ)-1)^2 ≤ ((t:ℝ)+1)^2*prevRate p s q t :=
  four_floor hp hs q t

example (hp : 15 ≤ c.p) (hk : 16 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(200/((c.p:ℝ)-1)^2*z) ≤ c.gap z :=
  large_pair_gap hp hk hz hi

example {p k s : ℕ} (hp : 7 ≤ p) (hs : k ≤ s) (hk : 75 ≤ k) :
    ForwardCertificate p k s 1 40000 :=
  sixth_forward hp hs hk

example (hp : 7 ≤ c.p) (hk : 75 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(z+10000) ≤ c.gap z := middle_pair_gap hp hk hz hi

example (hp : 15 ≤ c.p) (hk : 16 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z :=
  first_large_strict hp hk hz hi

example (hz : 0 ≤ z) :
    z ∈ valid 1 1 ↔ ∀ d : Center, FirstCheck d z → reference 1 1 z ≤ d.gap z :=
  first_check_iff hz

example (hz : 0 ≤ z) (h : ApartRows (c.atWeight z hz).model c.p)
    (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z :=
  first_apart_strict hz h hi

example (hz : 0 ≤ z) (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (h : ApartRows (c.atWeight z hz).model c.p)
    (hi : 0 < c.row z c.k) : -(z/8) ≤ c.gap z :=
  apart_floor hp hk hz h hi

example (f g : Patterns.Length.Coeffs) (j : ℕ) :
    Bi.entry (Bi.minor f g) i j = f i*g j-f j*g i :=
  Bi.entry_minor f g i j

example {F G : Bi.Series} (hf : Bi.Good F) (hg : Bi.Balanced G) : Bi.Good (F*G) :=
  hf.mul hg.stable

example {f g u : Patterns.Length.Coeffs} (h : Bi.Weak (Bi.minor f g))
    (hu : Smooth u) : Apart (Patterns.Conv.convolve u f) (Patterns.Conv.convolve u g) :=
  Bi.apart_after h hu

example : Bi.Weak (Bi.jump*Bi.delta 1) := Bi.weak_edge

example : Bi.Stable Bi.rest ∧ Bi.mixFactor = Bi.jump+Bi.cubic+Bi.rest :=
  ⟨Bi.stable_rest,Bi.mixFactor_split⟩

example (d m : ℕ) : Bi.Good (Bi.delta (2*d)*Bi.mixFactor^m) := Bi.strong_even d m

example (F : Bi.Series) (h : ∀ m : ℕ, Bi.Weak (F*Bi.jump^m)) :
    Bi.Run F := Bi.closed_weak.pure h

example (m : ℕ) : Bi.Weak (Bi.secondMark*Bi.mixFactor^m) := Bi.run_second m

example : Bi.Run Bi.five ∧ Bi.Run Bi.seven := ⟨Bi.run_five,Bi.run_seven⟩

example (p m : ℕ) :
    Bi.Good (Bi.difference (Patterns.Weighted.Avoid.step p)*Bi.mixFactor^m) := Bi.strong_step p m

example : Bi.StrongRun Bi.plusPair := Bi.strong_plus

example : Bi.StrongRun Bi.alpha ∧ Bi.StrongRun Bi.beta ∧
    Bi.Run Bi.firstMark ∧ Bi.Run Bi.secondMark := Bi.run_all

example : Bi.Stable Bi.markStep := Bi.stable_markStep

example : Bi.Run (Bi.alpha*Bi.markDomino+Bi.beta*Bi.markStep) := Bi.run_marked_first

example {Z : ℝ} (v : Patterns.Weighted.Model Z) : ApartRows v 4 := Bi.apart_four v

example (hp : c.p=4) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := first_four_strict hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_five_iff hz

example (hp : 24 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(512/((c.p:ℝ)-1)^2*z) ≤ c.gap z := small_wide_gap hp hk hz hi

example (hp : 24 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := first_wide_strict hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 23 → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_widths_iff hz

example {p s q t b : ℕ} (hp : 2 ≤ p) (hs : 2 ≤ s) :
    scoreRate p s (q+2*b) ((p-1)*b+t) ≤ scoreRate p s q t :=
  score_rate_delays hp hs q t b

example {p s q t : ℕ} (hp : 5 ≤ p) (hs : 4 ≤ s) :
    5/6*(p:ℝ)^2 ≤ prevRate p s q t := shift_previous hp hs q t

example (hp : 5 ≤ c.p) (hk : 4 ≤ c.k)
    (hf : ForwardCertificate c.p c.k (orderAt c) 1 0) :
    OffHits c 1 0 :=
  all_off_of_forward hp hk zero_le_one le_rfl (Or.inl le_rfl) hf

example (hp : 5 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z)
    (hf : DirectCertificate c.p c.k (orderAt c) 1 0) (hi : 0 < c.row z c.k) :
    -z ≤ c.gap z := by
  simpa only [one_mul,zero_div,add_zero] using
    direct_gap hp hk zero_le_one le_rfl (Or.inl le_rfl) hf hz hi

example (hp : 15 ≤ c.p) (hk : 16 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(200*((c.p:ℝ)-2)^2/((c.p:ℝ)-1)^4*z) ≤ c.gap z :=
  direct_wide_gap hp hk hz hi

example {p s q t : ℕ} (hp : 11 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    ((p:ℝ)-2)^2*momentPoly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*prevRate p s q t :=
  moment_floor hp hs hq hr t

example {X Y : ℝ} (hx : 5 ≤ X) (hy : 14 ≤ Y) :
    64*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 15*(Y+1)*momentPoly X Y :=
  moment_long hx hy

example {X Y : ℝ} (hx : 5 ≤ X) (hy : 0 ≤ Y) (ht : Y ≤ 13) :
    25*(X+1)*X*(X-1)*(Y+3) ≤ 3*(X+5)*momentPoly X Y :=
  moment_short hx hy ht

example (hp : 11 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(15/16*z) ≤ c.gap z := eleven_gap hp hk hz hi

example (hp : 11 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := first_eleven_strict hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 10 → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_six_widths_iff hz

example (hp : c.p=10) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(11/12*z) ≤ c.gap z := ten_gap hp hk hz hi

example (hp : c.p=10) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := first_ten_strict hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 9 → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_five_widths_iff hz

example {k s q t d : ℕ} (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hd : 1 ≤ d) (hw : 40 ≤ t ∨ 9*d+3 ≤ t) :
    DirectCost 9 s q t d (fullCost 9 k s q t (8/9)) :=
  nine_length hk hs hq hr hd hw

example {X Y : ℝ} (hx : 5 ≤ X) (hy : 0 ≤ Y) (hz : Y ≤ 39) :
    145*(X+1)*(X+3)*X*(X-1)*(Y+3) ≤
      ninePoly X Y*nineLine X Y*(nineLine X Y+1) :=
  nine_short hx hy hz

example {z : ℝ} (hp : c.p=9) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(8/9*z) ≤ c.gap z :=
  nine_gap hp hk hz hi

example {z : ℝ} (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 8 → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_four_widths_iff hz

example {p s q t b : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) (hb : p-1+b=t+1) :
    (s:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+1))*
        boxes p (s+1) (q+1) t ≤
      (p:ℝ)*(p-1:ℝ)*(1-boxRatio p s q t)*boxes p s q b :=
  window_peel_bound hp hs q hb

example {p s q t d : ℕ} (hp : 1 ≤ p) (hs : 2 ≤ s) :
    (s:ℝ)*(boxRatio p s q (t+d)-boxRatio p s q t) ≤
      (d:ℝ)*(1-boxRatio p s q t)*(1-boxRatio p s q (t+d)) :=
  box_ratio_span hp hs q t d

example {p s q u t : ℕ} (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 1 ≤ s)
    (hq : q ≤ u) :
    (s:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) u (t+(p-2))) ≤
      windowCost p*windowShare p (s+1) q t :=
  window_delay hp hu hs hq t

example {p s q t : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) :
    ((s:ℝ)+1)*(windowPrice p s q t-windowPrice p s (q+2) (t+(p-2))) ≤
      windowPrice p s q t*windowLast p s (q-1) t :=
  window_price_delay hp hs q t

example {p s q t : ℕ} (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) (hq : q+2 ≤ s) :
    ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) q t ≤
      (((t+(p-2):ℕ):ℝ)+1)*(((t+(p-2):ℕ):ℝ)+2)*scoreRate p (s-1) (q+2) (t+(p-2)) :=
  score_rate_pair_move hp hu hs hq t

example {p k s r w i j n a t : ℕ} (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hu : p ≤ 8)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*moveCost t ((p:ℝ)-2))*(S.mid*T.mid) :=
  F.move_excess hp hu hl ht

example {z : ℝ} (hp : 6 ≤ c.p) (hu : c.p ≤ 8) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(4/5*z) ≤ c.gap z :=
  six_gap hp hu hk hz hi

example {z : ℝ} (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, c.p=5 → FirstCheck c z → reference 1 1 z ≤ c.gap z :=
  first_width_five_iff hz

example {s q t : ℕ} (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    fivePoly ((s:ℝ)+q) t ≤ ((s:ℝ)+q)*(t+1)*(t+2)*(t+3)*prevRate 5 s q t :=
  five_floor hs hq hr t

example (hp : c.p=5) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(4/5*z) ≤ c.gap z := five_gap hp hk hz hi

example (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := first_strict hz hi

example (hz : 0 ≤ z) :
    IsGLB (values 1 1 z) (reference 1 1 z) ∧ reference 1 1 z ∉ values 1 1 z :=
  ⟨first_glb hz,first_unattained hz⟩

example : valid 1 1 = Set.Ici 0 := first_ray

example : AtMostTwo (valid 1 1) := first_shape

example : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      3 ≤ P+K → AtMostTwo (valid P K) := universal_remainder

example {p s q w t v : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s)
    (hw : q ≤ w) (ht : v ≤ t) :
    ((s:ℝ)+1)*scoreRate p (s-1) q t ≤ s*scoreRate p s w v :=
  score_rate_gain hp hs hq hw ht

example (i : ℕ) :
    ((orderAt c:ℝ)+1)*(hitCoeff c (c.k-1) i * hitCoeff c (c.k+1) i) ≤
      orderAt c * hitCoeff c c.k i ^ 2 := hit_diagonal_gain c i

example {A B : ℝ} (h : LiftPairs c A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-(A*z+B/4) ≤ c.gap z :=
  h.gap ha hb hz hi

example (h : LiftPairs c (1/3) 0) (hk : 2 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 2 1 z < c.gap z :=
  h.second hk hz hi

example (hp : 5 ≤ c.p) (hk : 4 ≤ c.k) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : EdgeRate c.p A) (hf : ForwardCertificate c.p c.k (orderAt c) A B)
    (hr : ReverseCertificate c.p c.k (orderAt c) A B) : LiftPairs c A B :=
  lift_of_certificates hp hk ha hb he hf hr

example (hp : 1 ≤ P) (hc : c.fits P 1) (hw : 24 ≤ c.p)
    (he : 384*P^2 ≤ (c.p-1)^2) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P 1 z < c.gap z :=
  wide_one hp hc hw he hz hi

example (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 2 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z :=
  second_widths_iff hz

example {Z : ℝ} (m : Model Z) {p s r : ℕ} (hp : p=2 ∨ p=3) (hr : r ≤ s+1) :
    Patterns.Length.Precedes (Avoid.track m p r s) (Avoid.track m p (r+1) s) :=
  Fibre.track_order (Fibre.short_path hp m.hz) hr

example {Z : ℝ} (m : Model Z) {e : Bool} {n r s t : ℕ}
    (he : m.boundary=(e.toNat:ℝ)) (hr : 1 ≤ r) (hr' : r ≤ s+1) (hn : 2*r ≤ n)
    (hcap : n-2*r+3*(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hu : 0 < Fibre.fixed m n r s) :
    ((s:ℝ)+1)*((t:ℝ)+1)*(Fibre.fixed m n (r-1) (s-1)*Fibre.fixed m n (r+1) (s+1)) ≤
      (s:ℝ)*t*(Fibre.fixed m n (r-1) s*Fibre.fixed m n (r+1) s) :=
  Fibre.rectangle he hr' hr hn hcap hs ht hu

example {Z : ℝ} (m : Model Z) (n s : ℕ) (he : m.boundary=1) :
    m.z*(2*shifted n s 3+(5+m.z)*shifted n s 4)+shifted n s 3 ≤ Fibre.fixed m n 4 s :=
  Fibre.marked_fourth m he s n

example {Z : ℝ} (m : Model Z) {e : Bool} {k r s n : ℕ}
    (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k) (hr : k ≤ r)
    (hl : r ≤ s+1) (hs : s ≤ r+1) (hn : r+s+1 ≤ n) :
    -m.z*Fibre.fixed m n r s^2 ≤ 3*((k:ℝ)+1)*
      (Fibre.fixed m n r s^2-Fibre.fixed m n (r-1) s*Fibre.fixed m n (r+1) s) :=
  Fibre.fixed_error hz he hk hr hl hs hn

example (hp : c.p=2) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z :=
  Fibre.literal_gain hp hk hz hi

example (hp : c.p=2) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z :=
  second_two hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 3 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z :=
  second_three_up_iff hz

example {F G : Patterns.Length.Coeffs} {s t : ℕ} (hf : Patterns.Length.Kernel F)
    (hg : Patterns.Length.Kernel G) (ht : RowNewton.Condition s F) (hu : RowNewton.Condition t G) :
    RowNewton.Condition (s+t) (Patterns.Conv.convolve F G) :=
  ht.product hf hg hu

example {F : Patterns.Length.Coeffs} {s : ℕ} (hf : Patterns.Length.Kernel F)
    (ht : RowNewton.Condition s F) (n : ℕ) :
    ((s:ℝ)+1)*F n*(Patterns.Conv.convolve Patterns.Length.unitPart
      (Patterns.Conv.convolve Patterns.Length.unitPart F)) n ≤
    (s:ℝ)*(Patterns.Conv.convolve Patterns.Length.unitPart F) n^2 :=
  RowNewton.factorial_bound hf ht n

example (hz : 0 ≤ z) : RowNewton.Condition 2 (Dimer.pair 3 z) :=
  RowNewton.pair_condition hz

example {Z : ℝ} (m : Model Z) {r s n : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < RowNewton.value m n r s) :
    ((s:ℝ)+1)*(RowNewton.value m n (r-1) (s-1)*RowNewton.value m n (r+1) (s+1)) ≤
      (s:ℝ)*(RowNewton.value m n (r-1) s*RowNewton.value m n (r+1) s) :=
  RowNewton.diagonal hs hr hl hn hb

example (hp : c.p=3) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z :=
  RowNewton.literal_gain hp hk hz hi

example (hp : c.p=3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z :=
  second_three hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 4 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z :=
  second_four_up_iff hz

example {Z : ℝ} (m : Model Z) {p k s r n : ℕ}
    (h : RowNewton.Certified p m.z) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < RowNewton.entryAt m p n r s) :
    (2*(k:ℝ)+1)*(RowNewton.entryAt m p n (r-1) (s-1)*RowNewton.entryAt m p n (r+1) (s+1)) ≤
      2*(k:ℝ)*(RowNewton.entryAt m p n (r-1) s*RowNewton.entryAt m p n (r+1) s) :=
  h.diagonal hp hk hsk hrk hs hr hl hn hb

example : RowGrid.Valid 4 2 3 RowGrid.short := RowGrid.short_valid

example : RowGrid.Valid 4 3 5 RowGrid.triple := RowGrid.triple_valid

example : RowGrid.Valid 4 4 7 RowGrid.square := RowGrid.square_valid

example {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4) :
    RowNewton.Block 3 (Dimer.pair 4 x) :=
  RowNewton.short_block hx hu

example {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 13) (hy : 0 ≤ y) (hv : y ≤ 13) :
    RowNewton.Block 7 (Patterns.Conv.convolve (Dimer.pair 4 x) (Dimer.pair 4 y)) :=
  RowNewton.square_block hx hu hy hv

example {n : ℕ} (hn : 0 < n) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 1 ∧ PathSpectrum.InRange w ∧
      w.length+1=n ∧ PathSpectrum.path (2*n)=PathSpectrum.series (a::w) :=
  RowNewton.even_split hn

example (hz : 0 ≤ z) (hu : z ≤ 16/5) : RowNewton.Certified 4 z :=
  RowNewton.four_certified hz hu

example {Z : ℝ} {m : Model Z} {e : Bool} {p n r s k : ℕ}
    (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*RowNewton.entryAt m p n r s^2 ≤
      6*((k:ℝ)+1)*(RowNewton.entryAt m p n r s^2-
        RowNewton.entryAt m p n (r-1) s*RowNewton.entryAt m p n (r+1) s) :=
  WideRow.fixed_error hh hp hz he hk hr hl

example (hp : c.p=4) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := second_four hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z :=
  second_five_up_iff hz

example : LagGrid.Valid 2 4 (Patterns.Grid.two 0 2) := LagGrid.low_pair_valid

example : LagGrid.Valid 3 6 (Patterns.Grid.two 0 4) := LagGrid.low_triple_valid

example : LagGrid.Valid 4 8 LagGrid.low_square := LagGrid.low_square_valid

example : LagGrid.Valid 4 16 LagGrid.high_square := LagGrid.high_square_valid

example {p : ℕ} : RowNewton.Condition 2 (Avoid.step p) :=
  RowNewton.single_condition p

example {n : ℕ} (hn : 0 < n) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 2 ∧ PathSpectrum.InRange w ∧
      w.length+1=n ∧ PathSpectrum.path (2*n+1)=PathSpectrum.series (a::w) :=
  RowNewton.odd_split hn

example {p : ℕ} (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ 2) :
    RowNewton.AtRate 2 p z := RowNewton.rate_two hp hz hu

example {p : ℕ} (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ 4) :
    RowNewton.AtRate 4 p z := RowNewton.rate_four hp hz hu

example {Z : ℝ} (m : Model Z) (p k s b : ℕ)
    (h : RowNewton.AtRate b p m.z) (hb : 1 ≤ b) :
    RowNewton.TrackBudget m p k s (b*k+1) :=
  h.budget hb

example (k : ℕ) {u A B M : ℝ} (hz : 2 ≤ z) (hb : 0 < B)
    (hu : 0 ≤ u) (ht : u ≤ 4*(k:ℝ)+1) (hc : (u+1)*A ≤ u*M)
    (hf : -z*B^2 ≤ 8*((k:ℝ)+1)*(B^2-M)) :
    (2-z)/3 < ((k:ℝ)+1)*(1-A/B^2) :=
  WideRow.high_gain hz hb hu ht hc hf

example : Set.Icc 0 4 ⊆ valid 2 1 := second_initial

example (hz : z ∈ Set.Icc (0:ℝ) 4) : reference 2 1 z ∉ values 2 1 z :=
  second_initial_unattained hz

example (hz : z ∈ Set.Icc (0:ℝ) 4) : IsGLB (values 2 1 z) (reference 2 1 z) :=
  second_initial_glb hz

example (hz : z ∈ Set.Icc (0:ℝ) 4) :
    IsGLB (values 2 1 z) ((2-z)/3) ∧ (2-z)/3 ∉ values 2 1 z :=
  second_initial_formula hz

example (p s q t : ℕ) (hp : 18 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    48*((p:ℝ)-2)^2*s*(q+1) ≤ ((t:ℝ)+1)^2*prevRate p s q t :=
  WideMoment.rate_lower hp hs hq hr t

example (p k s q t i : ℕ) (hp : 18 ≤ p) (hs : 4 ≤ s) (hk : k ≤ s)
    (hi : 1 ≤ i) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    ScoreBudget p k s q (q+i) t (scoreLift s*(1/3)) 0 (16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) :=
  WideMoment.forward hp hs hk hi hq hr t

example (hp : 18 ≤ c.p) (hk : 4 ≤ c.k) : LiftPairs c (1/3) 0 :=
  lift_eighteen hp hk

example (hp : 18 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z :=
  second_eighteen hp hz hi

example (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 17 → 4 ≤ c.k → 0 < c.row z c.k →
      (2-z)/3 ≤ c.gap z :=
  second_thirteen_iff hz

example : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, 5 ≤ c.p → c.p ≤ 17 → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z :=
  second_ray_iff

example (p k s r w i j n a : ℕ) (F : PairFrame p k s r w i j)
    (hp : 6 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) :=
  F.six_reverse hp hr hl

example (p k s r w i j n a : ℕ) (F : PairFrame p k s r w i j)
    (hp : 6 ≤ p) (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) :=
  F.six_reverse_all hp hl

example (p k s r w i j n a : ℕ) (F : PairFrame p k s r w i j)
    (hp : 6 ≤ p) (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : n < sliceStart p s r i a) :
    ScoreSlice.Pays k i j (1/3) 0 (rawSlice p s n r i a) (rawSlice p s n w j a) :=
  F.pivot_edge hp hl hn

example (p : ℕ) (x : ℝ) (hp : 7 ≤ p) (hx : 0 ≤ x) :
    (p:ℝ)*(p-1:ℝ)*(p-2:ℝ)*(1-x)*x^(p-2) ≤
      (2-4/(p:ℝ))*windowGeometric (p-1) x :=
  WindowSlope.geometric hp hx

example (p s q d t : ℕ) (hp : 5 ≤ p) (hs : 4 ≤ s) (hq : q+2*d ≤ s) :
    ((t:ℝ)+1)*(t+2)*scoreRate p s q t ≤
      (((t+(p-2)*d:ℕ):ℝ)+1)*(((t+(p-2)*d:ℕ):ℝ)+2)*
        scoreRate p s (q+2*d) (t+(p-2)*d) :=
  WindowSlope.iterate hp hs hq t

example (p s q t : ℕ) (hp : 7 ≤ p) :
    8*(s:ℝ)*(p*hitLag (p-1) (boxes p s q) t) ≤ (t:ℝ)*boxes p s (q+1) t :=
  SevenMoment.endpoint hp s q t

example (p s q t : ℕ) (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    (s:ℝ)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+p+1)^2 ≤
      1/3*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+p-1)*(t+p) :=
  SevenMoment.rate hp hs hq hr t

example (hp : 7 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z := by
  rw [← second_reference hz]
  exact second_seven hp hz hi

example : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, (c.p=5 ∨ c.p=6) → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z :=
  second_pair_ray_iff

example (s q t : ℕ) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    SixMoment.poly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*(t+4)*prevRate 6 s q t :=
  SixMoment.floor_bound hs hq hr t

example (s q t : ℕ) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) :
    scaledMove 6 s q t (1/3*SixMoment.multiplier q t) :=
  SixMoment.rate hs hq hr t

example (hp : 6 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z :=
  second_six hp hz hi

example : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, c.p=5 → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z :=
  second_five_ray_iff

example {s : ℕ} (hs : 2 ≤ s) (q t b : ℕ) :
    scoreRate 5 s (q+b) (2*b+t) ≤ scoreRate 5 s q t :=
  five_delays hs q t b

example {k s r w i j n a : ℕ} (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r)
    (hl : (raisedRaw 5 s n r i a).reverse (raisedRaw 5 s n w j a)) :
    ScoreSlice.Pays k i j (slotSlope k j) 0 (raisedRaw 5 s n r i a) (raisedRaw 5 s n w j a) :=
  F.five_reverse hr hl

example {r k i j : ℕ} {f : ℕ → ℝ} (hf : HitULC r f) (hr : r ≤ k+1)
    (hn : ∀ i, 0 ≤ f i) (ht : ∀ i, r < i → f i=0) (hi : j < i) :
    slotSlope k j*(((i:ℝ)-j)^2/i*(prior f i*f j)) ≤
      (1/3)*hitCross (prior f) f i j :=
  hf.slot_price hr hn ht hi

example {k s r w i j n a : ℕ} (F : PairFrame 5 k s r w i j)
    (hl : (rawSlice 5 s n r i a).forward (rawSlice 5 s n w j a))
    (hn : n < sliceStart 5 s r i a) :
    ScoreSlice.Pays k i j (1/3) 0 (rawSlice 5 s n r i a) (rawSlice 5 s n w j a) :=
  F.short_five_edge hl hn

example {N r : ℕ} {f b : ℕ → ℝ} (hc : HitULC r f) (ht : f N=0)
    (hb : ∀ i, 0 ≤ b i) :
    hitGrid N (fun i j => b (i+j)*slotSpread r i j*(f i*f j)) ≤ 0 :=
  hc.spread ht hb

example {b : ℕ → ℝ} (h : SpreadTest c b) (hb : ∀ i, 0 ≤ b i)
    (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    (2-z)/3 < c.gap z :=
  h.second hb hk hz hi

example {s r n i a t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : r ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) :
    let S := raisedRaw 5 s n r i a
    S.lo*S.hi ≤ fiveDrop s t*S.mid^2 :=
  five_diagonal hs hr hw ht

example {k s : ℕ} {L : ℝ} (hk : k ≤ s) (hl : 0 ≤ L) (hc : 0 < fiveCredit k L) (Y : ℝ) :
    (Y-1)^2-(8/(L+8)-3/(2*((s:ℝ)+1))) ≤
      (1+fiveFee L)*(Y-1)^2-fiveCredit k L*Y :=
  five_credit_pay hk hl hc Y

example {k s r w i j n a t v : ℕ} {L : ℝ} (F : PairFrame 5 k s r w i j)
    (hr : 2*i ≤ r) (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    (S.lo*T.hi ≤ S.mid*T.mid ∨ S.lo*T.hi ≤ S.hi*T.lo) →
    S.Balanced k i j L T :=
  F.five_pay_turn hr ht hv hm

example {k s r w i n a : ℕ} {L : ℝ}
    (hk : k ≤ s) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw₀ : 1 ≤ w)
    (hw : r ≤ w+1) (hw' : w ≤ r+1) (hb : r ≤ s+1) (he : w ≤ s+1)
    (hm : ∀ t v, n=sliceStart 5 s r i a+t → n=sliceStart 5 s w i a+v →
      (t:ℝ)+v ≤ 2*L) :
    (raisedRaw 5 s n r i a).Balanced k i i L (raisedRaw 5 s n w i a) :=
  five_same_pay hk hs hr hw₀ hw hw' hb he hm

example (H : FiveForward) (hp : c.p=5) (hk : 4 ≤ c.k) (hz : 0 ≤ z)
    (hi : 0 < c.row z c.k) : (2-z)/3 < c.gap z :=
  H.gap hp hk hz hi

example (H : FiveForward) : valid 2 1 = Set.Ici 0 := H.ray

example {s q : ℕ} (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    FiveMoment.poly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*prevRate 5 s q t :=
  FiveMoment.floor_bound hs hq hr t

example {q d t s : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hs : q+2*d ≤ s+1) (ht : 5*q ≤ 2*t+1) :
    fiveAhead s q t d ≤ fiveRatio q d := FiveMoment.long_ratio hq hd hs ht

example {s q t : ℕ} (hs : 4 ≤ s) (hq : q+2 ≤ s) (ht : 2*(t+3) ≤ s) :
    (5*(s:ℝ)+7)*(((t:ℝ)+1)*(t+2)*scoreRate 5 s q t) ≤
      5*(s:ℝ)*((((t+3:ℕ):ℝ)+1)*(((t+3:ℕ):ℝ)+2)*scoreRate 5 s (q+2) (t+3)) :=
  FiveMoment.early_step hs hq ht

example (H : FiveShort) : valid 2 1 = Set.Ici 0 := H.ray

open Packed in
example (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ (a+2*b)*(a+b)-a*b+c*d+1 := by
  exact Term.nonneg ((varA+2*varB)*(varA+varB)-varA*varB+varC*varD+1)
    (k:=10) (by decide +kernel) (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩

example {x t e : ℕ} {y d : ℝ} (he : e ≤ 3) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (ht : 2*t ≤ 5*x+3) : FiveCheck.covers e x y d t :=
  FiveCheck.covered he hy hd ht

example : FiveShort := FiveCheck.short_test

example (hz : 0 ≤ z) (hc : c.fits 2 1) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := second_strict hz hc hi

example (hz : 0 ≤ z) :
    IsGLB (values 2 1 z) ((2-z)/3) ∧ (2-z)/3 ∉ values 2 1 z := second_formula hz

example : valid 2 1 = Set.Ici 0 := second_ray

example : AtMostTwo (valid 2 1) := second_shape

example : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      (3 ≤ P ∨ 2 ≤ K) → AtMostTwo (valid P K) := universal_after_second

example (hl : 2 ≤ K) (hu : K ≤ 3) (hp : 2 ≤ c.p) (hz : 3/2 ≤ z)
    (hi : 0 < c.row z c.k) : reference 1 K z < c.gap z :=
  (Third.below hl hu (by linarith : 1 ≤ z)).trans_lt (Third.far hp hz hi)

example (hp : c.p=3) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hi : 0 < c.row z c.k) :
    Third.target z < c.gap z := Third.three hp hk hz hi

example (hp : 2 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 < z) (hi : 0 < c.row z c.k) :
    Third.target z < c.gap z := Third.outer hp hk hz hi

example (hl : 2 ≤ K) (hu : K ≤ 3) (hz : z ∈ cap 1 K)
    (hc : c.fits 1 K) (hi : 0 < c.row z c.k) (hs : c.gap z ≤ reference 1 K z) :
    c.p=1 ∧ 4 ≤ c.k ∧ 1 < z := Third.only_one hl hu hz hc hi hs

example (hz : 0 ≤ z) (e : Bool) (r : ℕ) :
    Patterns.Four.Good ((r+e.toNat)/2) (Stem.factor z e r) :=
  Stem.factor_good hz e r

example {Z : ℝ} {m : Model Z} {e : Bool} {r s n t : ℕ}
    (he : m.boundary=(e.toNat:ℝ)) (hr : r ≤ s+1) (hr' : 1 ≤ r) (hn : r ≤ n)
    (hu : n-r+(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hi : 0 < Stem.fixed m n r s) :
    ((s:ℝ)+1)*((t:ℝ)+1)*(Stem.fixed m n (r-1) (s-1)*Stem.fixed m n (r+1) (s+1)) ≤
      (s:ℝ)*t*(Stem.fixed m n (r-1) s*Stem.fixed m n (r+1) s) :=
  Stem.rectangle he hr hr' hn hu hs ht hi

example (hz : 1 ≤ z) : Third.target z < 1-(z-1)/2 := Stem.line_half hz

example {Z : ℝ} {m : Model Z} {n k : ℕ} (he : m.boundary=1) (hz : 1 ≤ m.z)
    (hk : k ≤ 2*i+1) (hi : 2*i ≤ k+1) :
    -(m.z-1)*Stem.fixed m n (2*i+1) k^2 ≤
      2*(k:ℝ)*(Stem.fixed m n (2*i+1) k^2-
        Stem.fixed m n (2*i) k*Stem.fixed m n (2*i+2) k) :=
  Stem.marked_error he hz hk hi n

example {s t : ℕ} (hi : 2 ≤ i) (hs : s=2*i+1 ∨ s=2*i+2) (ht : 1 ≤ t)
    (hz : 1 ≤ z) (hw : z ≤ 9/2) :
    0 ≤ Stem.oddTest (i:ℝ) s t z 1 :=
  Stem.odd_valid hi hs ht hz hw

example {t k : ℕ} (hi : 1 ≤ i) (hk : k=2*i+1 ∨ k=2*i+2)
    (ht : 1 ≤ t) (hz : 1 ≤ z) : 0 ≤ Stem.evenTest (i:ℝ) k t z :=
  Stem.even_valid hi hk ht hz

example (hl : 2 ≤ K) (hu : K ≤ 3) (hz : z ∈ cap 1 K) :
    IsGLB (values 1 K z) (reference 1 K z) ∧ reference 1 K z ∉ values 1 K z :=
  Third.formula hl hu hz

example : ∃! w : ℝ, 0 < w ∧ ScoreThree.small w=0 ∧
    valid 1 2=Set.Icc 0 w ∧ valid 1 3=Set.Icc 0 w := Third.common

example (hz : 0 < z) (he : ScoreThree.small z=0) :
    4413436023/1000000000 < z ∧ z < 4413436024/1000000000 := Third.locate hz he

example : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 →
      (3 ≤ P ∨ (P=2 ∧ 2 ≤ K) ∨ 4 ≤ K) → AtMostTwo (valid P K) :=
  universal_after_third

example (hp : c.p = 3) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
    (hi : 0 < c.row z c.k) : Trio.bound c.k z ≤ c.gap z :=
  Trio.words hp hk hz hi

example (hp : c.p = 3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 3 1 z < c.gap z :=
  Trio.strict hp hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ w : ℝ, 1 < w → ∀ d : Center, 4 ≤ d.p → d.p ≤ 59 → 4 ≤ d.k →
      0 < d.row w d.k → 2/3-4*w/27 ≤ d.gap w :=
  Trio.third_ray_iff

example (hp : 10 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z :=
  Trio.ten_strict hp hk hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ w : ℝ, 1 < w → ∀ d : Center, 4 ≤ d.p → d.p ≤ 9 → 4 ≤ d.k →
      0 < d.row w d.k → 2/3-4*w/27 ≤ d.gap w :=
  Trio.six_widths_iff

example {p k s r w a b n t j : ℕ} (F : PairFrame p k s r w a j)
    (hp : 8 ≤ p) (hu : p ≤ 9)
    (hl : (raisedRaw p s n r a b).forward (raisedRaw p s n w j b))
    (ht : n=sliceStart p s r a b+t) :
    ScoreSlice.Pays k a j (4/27) 0 (raisedRaw p s n r a b) (raisedRaw p s n w j b) :=
  EightNine.forward F hp hu hl ht

example {p s q t d : ℕ} (hp : 5 ≤ p) (hs : 2 ≤ s) :
    scoreRate p s (q+SlotDelay.gates d) ((p-2)*d+1+t) ≤ scoreRate p s q t :=
  SlotDelay.triple hp hs q t d

example (hp : 8 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z :=
  SlotDelay.eight_strict hp hk hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ w : ℝ, 1 < w → ∀ d : Center, 4 ≤ d.p → d.p ≤ 7 → 4 ≤ d.k →
      0 < d.row w d.k → 2/3-4*w/27 ≤ d.gap w :=
  SlotDelay.four_widths_iff

example {s q t : ℕ} (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) :
    93/100 ≤ windowShare 7 s q t :=
  Seven.short_share hs hq ht

example : SlotDelay.Ahead 7 := Seven.ahead

example (hp : 7 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z :=
  Seven.seven_strict hp hk hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ w : ℝ, 1 < w → ∀ d : Center, 4 ≤ d.p → d.p ≤ 6 → 4 ≤ d.k →
      0 < d.row w d.k → 2/3-4*w/27 ≤ d.gap w :=
  Seven.three_widths_iff

example {p k s r w a b n j : ℕ} (F : PairFrame p k s r w a j)
    (hp : 6 ≤ p) (hr : 2*a ≤ r)
    (hl : (raisedRaw p s n r a b).reverse (raisedRaw p s n w j b)) :
    ScoreSlice.Pays k a j (SlotDelay.charge k j) 0
      (raisedRaw p s n r a b) (raisedRaw p s n w j b) :=
  ReverseBound.reverse F hp hr hl

example {k s r w a b n j : ℕ} (F : PairFrame 6 k s r w a j)
    (hl : (rawSlice 6 s n r a b).reverse (rawSlice 6 s n w j b)) (he : 2*a=r+1) :
    ScoreSlice.Pays k a j (SlotDelay.charge k j) 0
      (rawSlice 6 s n r a b) (rawSlice 6 s n w j b) :=
  (SixEdge.ends F n b).2 hl he

example (hp : c.p = 6) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-4*z/27 ≤ c.gap z :=
  SixSpread.gap hp hk hz hi

example (hp : 6 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z :=
  SixSpread.six_strict hp hk hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 5 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z :=
  SixSpread.two_widths_iff

example (m : ℕ) : PathPairs.Grouped 1 m (PathSpectrum.path (2*m)) :=
  PathPairs.even m

example (m : ℕ) : PathPairs.Grouped 2 m (PathSpectrum.path (2*m+1)) :=
  PathPairs.odd m

example (hp : c.p=4) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hu : z ≤ 28/5)
    (hi : 0 < c.row z c.k) : 2/3-4*z/27 < c.gap z :=
  PathLine.four hp hk hz hu hi

example (hp : c.p=5) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hu : z ≤ 5)
    (hi : 0 < c.row z c.k) : 2/3-4*z/27 < c.gap z :=
  PathLine.five hp hk hz hu hi

example : Set.Icc (0:ℝ) 5 ⊆ valid 3 1 := PathLine.initial

example (hz : z ∈ Set.Icc (0:ℝ) 5) :
    IsGLB (values 3 1 z) (2/3-4*z/27) ∧ 2/3-4*z/27 ∉ values 3 1 z :=
  PathLine.formula hz

example : valid 3 1 = Set.Ici 0 ↔ PathLine.Four ∧ PathLine.Five :=
  PathLine.remaining

example {Z : ℝ} {p c j b n : ℕ} (m : Model Z) (hp : 4 ≤ p) :
    m.z^b*(m.z+b*(m.z+10))*ordinary m p (c+2*b) j (n-b*p) ≤
      m.z*Dimer.tiles m p c (j+1+2*b) n :=
  Spare.retain m hp c b j n

example (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z)
    (ha : ApartRows (c.atWeight z hz).model c.p) (hi : 0 < c.row z c.k) :
    -(5*z^3) ≤ 56*(z+5)^2*c.gap z :=
  Spare.gap hp hk hz ha hi

example (hp : c.p=4) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z :=
  Spare.four hp hk hz hi

example : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 5 < z → ∀ c : Center, c.p=5 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z :=
  Spare.just_five
