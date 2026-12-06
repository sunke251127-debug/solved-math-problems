import Nine.PathModel
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace Nine

private def span (b : Ball) : Finset Nat := Finset.Icc (b.pos-b.radius) (b.pos+b.radius)

private def footprint : List Ball → Finset Nat
  | [] => ∅
  | b :: bs => span b ∪ footprint bs

private theorem covered_mem {b : Ball} {bs : List Ball} {i x : Nat}
    (hb : b ∈ bs) (hc : b.Covers i x) : x ∈ footprint bs := by
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    rcases List.mem_cons.mp hb with rfl | ht
    · apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      obtain ⟨_,hu,hl⟩ := hc
      exact ⟨by omega,hu⟩
    · exact Finset.mem_union_right _ (ih ht)

private theorem footprint_bound (bs : List Ball) :
    (footprint bs).card ≤ (bs.map Ball.width).sum := by
  induction bs with
  | nil => simp [footprint]
  | cons b bs ih =>
    have hone : (span b).card ≤ b.width := by
      simp only [span, Nat.card_Icc, Ball.width]
      omega
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hone ih)

private theorem path_bound (bs : List Ball) (i n : Nat)
    (h : ∀ x < n, ∃ b ∈ bs, b.Covers i x) : n ≤ (bs.map Ball.width).sum := by
  have hs : Finset.range n ⊆ footprint bs := by
    intro x hx
    obtain ⟨b,hb,hc⟩ := h x (Finset.mem_range.mp hx)
    exact covered_mem hb hc
  simpa using (Finset.card_le_card hs).trans (footprint_bound bs)

/-- Group all balls with a common path index; every group's total capacity is
at least the number of vertices on the corresponding path. -/
private theorem allocate (ts : List Nat) (start : Nat) (bs : List Ball)
    (hrange : ∀ b ∈ bs, start ≤ b.path ∧ b.path < start + ts.length)
    (hcover : ∀ j x, IsVertex ts j x → ∃ b ∈ bs, b.Covers (start+j) x) :
    ∃ gs : List (List Nat), gs.flatten.Perm (bs.map Ball.width) ∧
      List.Forall₂ (· ≤ ·) ts (gs.map List.sum) := by
  induction ts generalizing start bs with
  | nil =>
    have hnil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons b bs =>
        have := hrange b (by simp)
        simp at this
        omega
    exact ⟨[], by simp [hnil], .nil⟩
  | cons n ns ih =>
    let onPath := fun b : Ball => b.path == start
    let here := bs.filter onPath
    let rest := bs.filter (fun b => !onPath b)
    have localCap : n ≤ (here.map Ball.width).sum := by
      apply path_bound here start n
      intro x hx
      obtain ⟨b,hb,hc⟩ := hcover 0 x ⟨n, rfl, hx⟩
      have hpath : b.path = start := by simpa using hc.1
      exact ⟨b,List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr hpath⟩,by simpa using hc⟩
    have hr : ∀ b ∈ rest, start+1 ≤ b.path ∧ b.path < start+1+ns.length := by
      intro b hb
      obtain ⟨hs, hother⟩ := List.mem_filter.mp hb
      have hne : b.path ≠ start := by simpa [onPath] using hother
      have hh := hrange b hs
      simp only [List.length_cons] at hh
      omega
    have hc : ∀ j x, IsVertex ns j x → ∃ b ∈ rest, b.Covers (start+1+j) x := by
      intro j x hv
      obtain ⟨len, he, hx⟩ := hv
      obtain ⟨b,hb,hc⟩ := hcover (j+1) x ⟨len, by simpa using he, hx⟩
      have hne : b.path ≠ start := by have := hc.1; omega
      exact ⟨b, List.mem_filter.mpr ⟨hb, by simpa [onPath] using hne⟩,
        (show start+(j+1) = start+1+j by omega) ▸ hc⟩
    obtain ⟨gs,hp,hcap⟩ := ih (start+1) rest hr hc
    refine ⟨here.map Ball.width :: gs, ?_, .cons localCap hcap⟩
    have perm := (List.filter_append_perm onPath bs).map Ball.width
    rw [List.map_append] at perm
    exact (hp.append_left _).trans perm

private theorem sum_le {xs ys : List Nat} (hle : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction hle with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add h ih

private theorem tight {xs ys : List Nat} (hle : List.Forall₂ (· ≤ ·) xs ys)
    (hs : xs.sum = ys.sum) : xs = ys := by
  induction hle with
  | nil => rfl
  | @cons x y xs ys hxy ht ih =>
    have tail := sum_le ht
    simp only [List.sum_cons] at hs
    have a : x = y := by omega
    exact congrArg₂ List.cons a (ih (by omega))

theorem sum_odds (m : Nat) : (odds m).sum = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [odds, List.sum_cons, ih, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem capacities_of_burnsIn {m : Nat} {ts : List Nat} (h : BurnsIn m ts) :
    ∃ gs : List (List Nat), gs.flatten.Perm (odds m) ∧
      List.Forall₂ (· ≤ ·) ts (gs.map List.sum) := by
  obtain ⟨bs,hp,hvalid,hcover⟩ := h
  have hr : ∀ b ∈ bs, 0 ≤ b.path ∧ b.path < 0+ts.length := by
    intro b hb
    obtain ⟨_,he,_⟩ := hvalid b hb
    exact ⟨Nat.zero_le _,by simpa using (List.getElem?_eq_some_iff.mp he).choose⟩
  obtain ⟨gs,hg,hcap⟩ := allocate ts 0 bs hr (by simpa using hcover)
  exact ⟨gs,hg.trans hp,hcap⟩

private theorem flatten_sum (gs : List (List Nat)) : gs.flatten.sum = (gs.map List.sum).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih]

/-- The total order of an m-round ball cover is at most m squared. -/
theorem size_le_of_burnsIn {m : Nat} {ts : List Nat} (h : BurnsIn m ts) : ts.sum ≤ m*m := by
  obtain ⟨gs,hflat,hcap⟩ := capacities_of_burnsIn h
  calc ts.sum ≤ (gs.map List.sum).sum := sum_le hcap
       _ = (odds m).sum := (flatten_sum gs).symm.trans hflat.sum_eq
       _ = m*m := sum_odds m

/-- On square total order all covered path lengths attain their ball capacities. -/
theorem partition_of_burnsIn {m : Nat} {ts : List Nat}
    (sq : ts.sum = m*m) (h : BurnsIn m ts) : Partition (odds m) ts := by
  obtain ⟨gs,hflat,hcap⟩ := capacities_of_burnsIn h
  refine ⟨gs,hflat,(tight hcap ?_).symm⟩
  rw [← flatten_sum,hflat.sum_eq,sum_odds,sq]

end Nine
