import EditCode.FiveKernelSeven
import EditCode.CatalogueSearch
import EditCode.Double13Envelope

namespace EditCode.Double13
abbrev V := Five.Vertex
abbrev R (x y : V) := 3 ≤ editDistance (Five.digits x) (Five.digits y)
abbrev Fits (m : Nat) (xs : List V) := ∀ x ∈ xs, m.testBit x.val = true

def bits : List V → Nat
  | [] => 0
  | x::xs => 2^x.val ||| bits xs

@[simp] theorem bits_at (xs : List V) (v : V) : (bits xs).testBit v.val = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; exact or_congr (Fin.ext_iff.symm.trans eq_comm) Iff.rfl

private theorem bits_perm {a b : List V} (h : a.Perm b) : bits a = bits b := by
  induction h with
  | nil => rfl
  | cons v _ ih => simp [bits,ih]
  | swap x y xs => simp only [bits]; ac_rfl
  | trans _ _ a b => exact a.trans b

def full := 2^243-1
private theorem full_at (x : V) : full.testBit x.val = true := by simp only [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact x.isLt
private def neigh := Vector.ofFn fun x : V => bits ((List.finRange 243).filter (Five.Packed.edge x))
private theorem adj {x y : V} (h : R x y) : (neigh[x.val]).testBit y.val = true := by
  simp [neigh,Five.Packed.edge_of_compatible h]

private def bucket := Vector.ofFn fun s : Digit => bits (Five.anchors s)
private theorem bucket_at {x : V} {s : Digit} (h : Five.first x = s) :
    bucket[s.val].testBit x.val = true := by simp [bucket,Five.anchors,h]

private def low (m : Nat) : V := Fin.ofNat 243 (CatalogueSearch.lowest m)
private theorem drop_lt (m : Nat) (h : m ≠ 0) : BitCapacity.dropLow m < m := by
  have : m &&& (m-1) ≤ m-1 := Nat.and_le_right
  unfold BitCapacity.dropLow
  omega
private theorem retain {n : Nat} {w : V} (hit : n.testBit w.val = true) (ne : low n ≠ w) :
    (BitCapacity.dropLow n).testBit w.val = true := by
  cases eq : (BitCapacity.dropLow n).testBit w.val with
  | true => rfl
  | false =>
    have diff : (n ^^^ BitCapacity.dropLow n).testBit w.val = true := by simp [Nat.testBit_xor,hit,eq]
    have nz : n ^^^ BitCapacity.dropLow n ≠ 0 := fun z => by simp [z] at diff
    let j := CatalogueSearch.lowest n
    have other : (n ^^^ BitCapacity.dropLow n).testBit j = true := Nat.testBit_log2 nz
    have changed : n.testBit j = true ∧ (BitCapacity.dropLow n).testBit j = false := by
      have eqv : (n ^^^ BitCapacity.dropLow n).testBit j = true ↔
          n.testBit j = true ∧ (BitCapacity.dropLow n).testBit j = false := by
        simp only [BitCapacity.dropLow,Nat.testBit_xor,Nat.testBit_and]
        cases n.testBit j <;> cases (n-1).testBit j <;> decide
      exact eqv.mp other
    have same : j = w.val := BitCapacity.only_one changed.1 hit changed.2 eq
    exact False.elim (ne (Fin.ext (by simp [low,← show j = CatalogueSearch.lowest n from rfl,same])))

abbrev Finish := Nat → Nat → List Nat → List Nat

/-- Search an exact-size clique, updating the common neighborhood across groups.
The output tail keeps enumeration linear in the number of emitted entries. -/
def choose (finish : Finish) (k pool common selected : Nat) (out : List Nat) : List Nat :=
  if k = 0 then finish common selected out else
  if h : pool = 0 then out else
  if !BitCapacity.enough k pool then out else
    let v := low pool
    let rest := BitCapacity.dropLow pool
    let a := neigh[v.val]
    let skip := choose finish k rest common selected out
    choose finish (k-1) (rest &&& a) (common &&& a) (2^v.val ||| selected) skip
termination_by pool
decreasing_by
  · exact drop_lt _ h
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (drop_lt _ h)

private theorem keep (finish : Finish) (hf : ∀ u s t, ∀ x ∈ t, x ∈ finish u s t)
    (k pool common selected : Nat) (out : List Nat) {x : Nat} (hx : x ∈ out) :
    x ∈ choose finish k pool common selected out := by
  induction pool using Nat.strongRecOn generalizing k common selected out with
  | ind p ih =>
    rw [choose]
    split
    · exact hf _ _ _ _ hx
    split
    · exact hx
    next hp =>
      split
      · exact hx
      · exact ih _ (Nat.lt_of_le_of_lt Nat.and_le_left (drop_lt _ hp)) _ _ _ _
          (ih _ (drop_lt _ hp) _ _ _ _ hx)

private theorem symm {x y : V} (h : R x y) : R y x := by
  change 3 ≤ editDistance (Five.digits y) (Five.digits x)
  rw [editDistance_comm]
  exact h

private theorem diff {xs : List V} (hx : xs.Pairwise R) {x y : V} (ax : x ∈ xs) (ay : y ∈ xs)
    (ne : x ≠ y) : R x y := by
  induction xs with
  | nil => simp at ax
  | cons a tl ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp hx
    rcases List.mem_cons.mp ax with rfl|ax
    · exact front _ ((List.mem_cons.mp ay).resolve_left (Ne.symm ne))
    · rcases List.mem_cons.mp ay with rfl|ay
      · exact symm (front x ((List.mem_cons.mp ax).resolve_left ne))
      · exact ih tail ax ay

private theorem choose_hit (finish : Finish) (hf : ∀ u s t, ∀ x ∈ t, x ∈ finish u s t)
    {pool common selected : Nat} {A B : List V} {target : Nat}
    (ha : A.Pairwise R) (pa : Fits pool A) (pb : Fits common B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, R x y)
    (done : ∀ u, Fits u B → ∀ out, target ∈ finish u (bits A ||| selected) out)
    (out : List Nat) : target ∈ choose finish A.length pool common selected out := by
  induction pool using Nat.strongRecOn generalizing A common selected out with
  | ind p ih =>
    by_cases empty : A = []
    · subst A
      simpa [choose,bits] using done _ pb out
    have pos : A.length ≠ 0 := (fun e => empty (List.length_eq_zero_iff.mp e))
    have live : p ≠ 0 := by
      rintro rfl
      obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ empty
      have := pa x h
      simp at this
    have nodup : A.Nodup := ha.imp (fun {a b} h e => by subst b; simp [R] at h)
    have enough := BitCapacity.complete nodup pa (Nat.le_refl _)
    rw [choose,if_neg pos,dif_neg live]
    simp only [enough,Bool.not_true,Bool.false_eq_true,if_false]
    by_cases hv : low p ∈ A
    · have per := List.perm_cons_erase hv
      have hvalid := List.pairwise_cons.mp (ha.perm per symm)
      have hlen : A.length-1 = (A.erase (low p)).length := (List.length_erase_of_mem hv).symm
      rw [hlen]
      apply ih _ (Nat.lt_of_le_of_lt Nat.and_le_left (drop_lt _ live)) hvalid.2
      · intro y hy
        have good := hvalid.1 y hy
        have ne : low p ≠ y := fun e => by rw [← e] at good; simp [R] at good
        simp [retain (pa y (List.erase_subset hy)) ne,adj good]
      · intro y hy
        simp [pb y hy,adj (cross _ hv y hy)]
      · exact fun x hx => cross x (List.erase_subset hx)
      · intro u hu acc
        have same : bits (A.erase (low p)) ||| (2^(low p).val ||| selected) = bits A ||| selected := by
          have mask : bits A = 2^(low p).val ||| bits (A.erase (low p)) := by
            exact bits_perm per
          rw [mask]
          ac_rfl
        rw [same]
        exact done u hu acc
    · apply keep finish hf
      apply ih _ (drop_lt _ live) ha _ pb cross done
      exact fun y hy => retain (pa y hy) (fun e => hv (e ▸ hy))

def groups : List (Digit × Nat) → Nat → Nat → List Nat → List Nat
  | [], _, s, out => s::out
  | (v,k)::ts, common, s, out =>
    choose (groups ts) k (common &&& bucket[v.val]) common s out

private theorem groups_keep (ts : List (Digit × Nat)) (u s : Nat) (out : List Nat) {x : Nat} (hx : x ∈ out) :
    x ∈ groups ts u s out := by
  induction ts generalizing u s out x with
  | nil => exact List.mem_cons_of_mem _ hx
  | cons p ps ih => exact keep _ (fun _ _ _ _ h => ih _ _ _ h) _ _ _ _ _ hx

private def part (c : List V) (t : Digit) := c.filter (fun w => Five.first w == t)
private def allBits (c : List V) (ts : List (Digit × Nat)) (s : Nat) : Nat :=
  ts.foldl (fun mask e => bits (part c e.1) ||| mask) s

private theorem groups_hit (ts : List (Digit × Nat)) (c : List V) (hv : c.Pairwise R)
    (nodup : (ts.map Prod.fst).Nodup)
    (sizes : ∀ e ∈ ts, e.2 = (part c e.1).length)
    {u : Nat} (inside : ∀ e ∈ ts, Fits u (part c e.1)) (s : Nat) (out : List Nat) :
    allBits c ts s ∈ groups ts u s out := by
  induction ts generalizing u s out with
  | nil => exact List.mem_cons_self
  | cons e ts ih =>
    have da := List.nodup_cons.mp nodup
    rw [groups,sizes e List.mem_cons_self]
    let A := part c e.1
    let B := ts.flatMap fun z => part c z.1
    apply choose_hit (B := B) _ (fun _ _ _ _ h => groups_keep _ _ _ _ h)
      (hv.sublist (List.filter_sublist ..))
    · intro w hw
      have q := List.mem_filter.mp hw
      simp [inside e List.mem_cons_self w hw,bucket_at (beq_iff_eq.mp q.2)]
    · intro w hw
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hw
      exact inside z (List.mem_cons_of_mem _ hz) w h
    · intro a ha b hb
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hb
      have aa := List.mem_filter.mp ha
      have bb := List.mem_filter.mp h
      apply diff hv aa.1 bb.1
      rintro rfl
      exact da.1 ((beq_iff_eq.mp aa.2) ▸ (beq_iff_eq.mp bb.2) ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)
    · intro common h acc
      apply ih da.2 (fun z hz => sizes z (List.mem_cons_of_mem _ hz)) _ _ acc
      intro z hz w hw
      exact h w (List.mem_flatMap.mpr ⟨z,hz,hw⟩)

def plan (a b d : Nat) : List (Digit × Nat) :=
  ([(0,a),(1,b),(2,d)] : List (Digit × Nat)).mergeSort (fun x y => decide (y.2 ≤ x.2))
def plans : List (List (Digit × Nat)) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a+b ≤ 13 && 13-(a+b) ≤ 6 then some (plan a b (13-(a+b))) else none

@[noinline] def generate (ps : List (List (Digit × Nat))) : Array Nat :=
  (ps.foldr (fun p out => groups p full 0 out) []).toArray


private theorem allBits_at (c : List V) (ts : List (Digit × Nat)) (s : Nat) (w : V) :
    (allBits c ts s).testBit w.val = true ↔
      s.testBit w.val = true ∨ (w ∈ c ∧ Five.first w ∈ ts.map Prod.fst) := by
  induction ts generalizing s with
  | nil => simp [allBits]
  | cons e es ih =>
    change (allBits c es (bits (part c e.1) ||| s)).testBit w.val = true ↔ _
    rw [ih]
    simp [part,or_comm,or_assoc,and_or_left]

private theorem occurs {ts : List (List (Digit × Nat))} {p : List (Digit × Nat)} (h : p ∈ ts)
    {x : Nat} (has : ∀ out, x ∈ groups p full 0 out) (out : List Nat) :
    x ∈ ts.foldr (fun q rest => groups q full 0 rest) out := by
  induction ts with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl|inRest
    · exact has _
    · exact groups_keep _ _ _ _ (ih inRest)

theorem cover_plans : Envelope (generate plans) := by
  intro c hc hl
  let n := fun i => (part c i).length
  have cap (i : Digit) : n i < 7 := by
    apply Nat.lt_of_not_ge
    intro g
    have bound := Five.Kernel.length_le_eleven_of_seven hc (s := i) g
    omega
  have total : n 0 + n 1 + n 2 = 13 := (symbolCount_sum c Five.first).trans hl
  let p := plan (n 0) (n 1) (n 2)
  have mem : p ∈ plans := by
    apply List.mem_flatMap.mpr
    refine ⟨_,List.mem_range.mpr (cap 0),List.mem_filterMap.mpr ⟨_,List.mem_range.mpr (cap 1),?_⟩⟩
    have bound := cap 2
    have eq : 13-(n 0+n 1)=n 2 := by omega
    simp [show n 0+n 1 ≤ 13 by omega,eq,show n 2 ≤ 6 by omega,p]
  have perm : p.Perm [(0,n 0),(1,n 1),(2,n 2)] := List.mergeSort_perm _ _
  have pick : allBits c p 0 ∈ generate plans := by
    simp only [generate,List.mem_toArray]
    apply occurs mem
    intro out
    apply groups_hit _ _ hc ((perm.map _).nodup_iff.mpr (show ([0,1,2] : List Digit).Nodup by decide))
    · intro e he
      have h := perm.mem_iff.mp he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> rfl
    · exact fun _ _ v _ => full_at v
  obtain ⟨j,hj,eq⟩ := Array.getElem_of_mem pick
  refine ⟨⟨j,hj⟩,?_⟩
  intro w
  rw [eq,allBits_at]
  have yes : Five.first w ∈ p.map Prod.fst := (perm.map _).mem_iff.mpr
    ((by decide : ∀ v : Digit, v ∈ [0,1,2]) _)
  simp [yes]


/-- A single labelled profile suffices for codes with those exact three counts.
The statement also applies to sizes other than thirteen. -/
theorem cover_one_plan (c : List V) (hc : c.Pairwise R) {a b d : Nat}
    (ha : symbolCount c Five.first 0 = a) (hb : symbolCount c Five.first 1 = b)
    (hd : symbolCount c Five.first 2 = d) :
    ∃ i : Fin (generate [plan a b d]).size,
      ∀ w : V, (generate [plan a b d])[i.val].testBit w.val = true ↔ w ∈ c := by
  let p := plan a b d
  have perm : p.Perm [(0,a),(1,b),(2,d)] := List.mergeSort_perm _ _
  have pick : allBits c p 0 ∈ generate [p] := by
    simp only [generate,List.mem_toArray,List.foldr_cons,List.foldr_nil]
    apply groups_hit _ _ hc ((perm.map _).nodup_iff.mpr (show ([0,1,2] : List Digit).Nodup by decide))
    · intro e he
      have h := perm.mem_iff.mp he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact ha.symm
      · exact hb.symm
      · exact hd.symm
    · exact fun _ _ v _ => full_at v
  obtain ⟨j,hj,eq⟩ := Array.getElem_of_mem pick
  refine ⟨⟨j,hj⟩,?_⟩
  intro w
  rw [eq,allBits_at]
  have yes : Five.first w ∈ p.map Prod.fst := (perm.map _).mem_iff.mpr
    ((by decide : ∀ v : Digit, v ∈ [0,1,2]) _)
  simp [yes]

end EditCode.Double13
