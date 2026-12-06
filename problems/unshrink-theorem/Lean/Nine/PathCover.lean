import Nine.PathModel
import Mathlib.Data.Nat.Sqrt

namespace Nine

private theorem every_odd (m : Nat) (w : Nat) (hw : w ∈ odds m) : w % 2 = 1 := by
  induction m with
  | zero => simp [odds] at hw
  | succ m ih =>
    rcases List.mem_cons.mp hw with h | h
    · omega
    · exact ih h

/-- Tile the interval [base, base + g.sum) with balls of the prescribed odd widths. -/
private theorem tile (g : List Nat) (base : Nat) (ho : ∀ w ∈ g, w % 2 = 1) :
    ∃ bs : List Ball, bs.map Ball.width = g ∧
      (∀ b ∈ bs, b.path=0 ∧ base ≤ b.pos ∧ b.pos < base+g.sum) ∧
      ∀ x, base ≤ x → x < base+g.sum → ∃ b ∈ bs, b.Covers 0 x := by
  induction g generalizing base with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons w ws ih =>
    obtain ⟨rest, widths, centers, cover⟩ :=
      ih (base+w) (fun v hv => ho v (List.mem_cons_of_mem _ hv))
    have hw := ho w (by simp)
    have hwidth : 2*(w/2)+1 = w := by omega
    let center : Ball := ⟨0, base+w/2, w/2⟩
    refine ⟨center :: rest, ?_, ?_, ?_⟩
    · simp [center, Ball.width, hwidth, widths]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · simp [center]; omega
      · obtain ⟨hp,hl,hu⟩ := centers b h
        simp only [List.sum_cons]
        exact ⟨hp, by omega, by omega⟩
    · intro x hx hu
      simp only [List.sum_cons] at hu
      by_cases before : x < base+w
      · exact ⟨center, by simp, rfl, by dsimp [center]; omega, by dsimp [center]; omega⟩
      · obtain ⟨b,hb,hcov⟩ := cover x (by omega) (by omega)
        exact ⟨b, List.mem_cons_of_mem _ hb, hcov⟩

private def bump (b : Ball) : Ball := {b with path := b.path+1}

private theorem forest_tiles (gs : List (List Nat)) (ho : ∀ w ∈ gs.flatten, w % 2 = 1) :
    ∃ balls : List Ball, balls.map Ball.width = gs.flatten ∧
      (∀ b ∈ balls, IsVertex (gs.map List.sum) b.path b.pos) ∧
      ∀ i x, IsVertex (gs.map List.sum) i x → ∃ b ∈ balls, b.Covers i x := by
  induction gs with
  | nil => exact ⟨[], rfl, by simp, by simp [IsVertex]⟩
  | cons g gs ih =>
    obtain ⟨first, hwf, hcf, hbf⟩ := tile g 0 (fun w h => ho w (by simp [h]))
    obtain ⟨rest, hwr, hcr, hbr⟩ := ih (fun w h => ho w (by simp [h]))
    refine ⟨first ++ rest.map bump, ?_, ?_, ?_⟩
    · rw [List.map_append, hwf, List.map_map]
      change g ++ rest.map Ball.width = _
      rw [hwr, List.flatten_cons]
    · intro b hb
      rcases List.mem_append.mp hb with hf | hr
      · obtain ⟨hp,_,hu⟩ := hcf b hf
        exact ⟨g.sum, by simp [hp], by simpa using hu⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
        simpa [bump,IsVertex] using hcr c hc
    · intro i x hv
      cases i with
      | zero =>
        have hx : x < g.sum := by simpa [IsVertex] using hv
        obtain ⟨b,hb,hc⟩ := hbf x (by omega) (by simpa using hx)
        exact ⟨b, List.mem_append_left _ hb, hc⟩
      | succ i =>
        obtain ⟨b,hb,hc⟩ := hbr i x (by simpa [IsVertex] using hv)
        exact ⟨bump b, List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),
          by simpa [bump, Ball.Covers] using hc⟩

theorem burnsIn_of_partition {m : Nat} {ts : List Nat} (h : Partition (odds m) ts) :
    BurnsIn m ts := by
  obtain ⟨gs,hp,rfl⟩ := h
  obtain ⟨bs,hw,hv,hc⟩ := forest_tiles gs (fun w h => every_odd m w (hp.mem_iff.mp h))
  exact ⟨bs, hw ▸ hp, hv, hc⟩

/-- Project centers on the extended first path to its closest surviving vertex. -/
private def project (a : Nat) (b : Ball) : Ball :=
  {b with pos := if b.path=0 then min b.pos (a-1) else b.pos}

theorem burnsIn_shorten {m a extra : Nat} {ts : List Nat} (ha : 0 < a)
    (h : BurnsIn m ((a+extra)::ts)) : BurnsIn m (a::ts) := by
  obtain ⟨balls, hw, hv, hc⟩ := h
  refine ⟨balls.map (project a), ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact hw
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    have old := hv u hu
    cases hp : u.path with
    | zero =>
      refine ⟨a, by simp [project,hp], ?_⟩
      simp [project,hp]
      omega
    | succ i => simpa [IsVertex,project,hp] using old
  · intro i x hx
    have old : IsVertex ((a+extra)::ts) i x := by
      cases i with
      | zero => simp [IsVertex] at hx ⊢; omega
      | succ i => simpa [IsVertex] using hx
    obtain ⟨b,hb,hp,hu,hl⟩ := hc i x old
    refine ⟨project a b, List.mem_map.mpr ⟨b,hb,rfl⟩, hp, ?_, ?_⟩
    · cases i with
      | zero =>
        simp [IsVertex] at hx
        simp [project,hp]
        omega
      | succ i => simpa [project,hp] using hu
    · simp only [project]
      split <;> omega

/-- A square-order partition result also covers every forest on at most m²
vertices: add the difference to the first path, then project its centers. -/
theorem burnsIn_of_square_extension
    (univ : ∀ (m : Nat) (ts : List Nat), ts.length=9 → (∀ a ∈ ts, 78 ≤ a) →
      ts.sum=m*m → Partition (odds m) ts)
    (m : Nat) (ts : List Nat) (hlen : ts.length=9) (hmin : ∀ a ∈ ts, 78 ≤ a)
    (hsize : ts.sum ≤ m*m) : BurnsIn m ts := by
  cases ts with
  | nil => simp at hlen
  | cons a ts =>
    let extra := m*m-(a::ts).sum
    have ha := hmin a (by simp)
    apply burnsIn_shorten (extra := extra) (by omega)
    apply burnsIn_of_partition
    apply univ
    · exact hlen
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact hmin w (List.mem_cons_of_mem _ hw)
    · simp only [extra,List.sum_cons] at *
      omega

/-- The least number of rounds whose total width is at least the given order. -/
def ceilSqrt : Nat → Nat
  | 0 => 0
  | n+1 => n.sqrt+1

theorem ceilSqrt_le_iff (n m : Nat) : ceilSqrt n ≤ m ↔ n ≤ m*m := by
  cases n with
  | zero => simp [ceilSqrt]
  | succ n => exact Nat.sqrt_lt

theorem burnsIn_ceilSqrt_of_square
    (univ : ∀ (m : Nat) (ts : List Nat), ts.length=9 → (∀ a ∈ ts, 78 ≤ a) →
      ts.sum=m*m → Partition (odds m) ts)
    (ts : List Nat) (hlen : ts.length=9) (hmin : ∀ a ∈ ts, 78 ≤ a) :
    BurnsIn (ceilSqrt ts.sum) ts :=
  burnsIn_of_square_extension univ _ ts hlen hmin ((ceilSqrt_le_iff _ _).mp (le_refl _))

end Nine
