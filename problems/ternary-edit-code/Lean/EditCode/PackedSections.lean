import EditCode.BitColor
import EditCode.SixSections

namespace EditCode.PackedSections

/-- The three second symbols inside the zero row, and all words outside it. -/
abbrev Label := Option Digit

def label (w : Word) : Label :=
  if firstSymbol w = 0 then some (SixSections.second w) else none

def slice (xs : List Word) (t : Label) := xs.filter (fun w => label w == t)
def subMasks : Vector Nat 3 := Vector.ofFn fun i => BitSearch.mask (fun w => label w == some i)
def outsideMask := BitSearch.mask (fun w => label w == none)
def bucket : Label → Nat
  | none => outsideMask
  | some i => subMasks[i.val]

theorem in_bucket (t : Label) {w : Word} (h : (label w == t) = true) :
    BitSearch.Has (bucket t) w := by
  cases t with
  | none => exact BitSearch.in_mask (fun v => label v == none) h
  | some i => simpa only [bucket,subMasks,Vector.getElem_ofFn] using
      BitSearch.in_mask (fun v => label v == some i) h

def test (neighbors : Word → Nat) : List (Label × Nat) → Nat → Bool
  | [], _ => true
  | (t,n) :: ts, common =>
    let pool := common &&& bucket t
    if t.isNone then BitColor.choose neighbors (test neighbors ts) 730 n pool common
    else BitSearch.choose neighbors (test neighbors ts) 730 n pool common

private theorem different {c : List Word} (hc : ValidCode c)
    {x y : Word} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) : Compatible x y := by
  induction c with
  | nil => simp at hx
  | cons a as ih =>
    have ⟨ha,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact (ha x hx).symm
      · exact ih ht hx hy

theorem test_complete (neighbors : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (neighbors x) y)
    (todo : List (Label × Nat)) {c : List Word} {common : Nat}
    (hd : (todo.map Prod.fst).Nodup) (hc : ValidCode c) (hin : BitSearch.Contains common c)
    (hq : ∀ e ∈ todo, e.2 ≤ (slice c e.1).length) : test neighbors todo common = true := by
  induction todo generalizing c common with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨t,n⟩
    let A := slice c t
    let B := c.filter (fun w => label w != t)
    have ha : ValidCode A := hc.sublist (List.filter_sublist ..)
    have hb : ValidCode B := hc.sublist (List.filter_sublist ..)
    have pool : BitSearch.Contains (common &&& bucket t) A := by
      intro w hw
      have h := List.mem_filter.mp hw
      exact BitSearch.in_inter (hin _ h.1) (in_bucket _ h.2)
    have size : n ≤ A.length := hq (t,n) List.mem_cons_self
    have cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y := by
      intro x hx y hy
      obtain ⟨hx1,hx2⟩ := List.mem_filter.mp hx
      obtain ⟨hy1,hy2⟩ := List.mem_filter.mp hy
      apply different hc hx1 hy1
      intro eq
      subst y
      exact (bne_iff_ne.mp hy2) (beq_iff_eq.mp hx2)
    have hcommon : BitSearch.Contains common B := fun w hw => hin w (List.mem_filter.mp hw).1
    have done (us) (hu : BitSearch.Contains us B) : test neighbors es us = true := by
      have hdd := List.nodup_cons.mp hd
      apply ih hdd.2 hb hu
      intro e he
      have hne : e.1 ≠ t := by
        intro eq
        exact hdd.1 (eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
      have same : slice B e.1 = slice c e.1 := by
        simp only [B,slice,List.filter_filter]
        apply List.filter_congr
        intro w _
        by_cases hy : label w = e.1
        · simp [hy,hne]
        · simp [hy]
      rw [same]
      exact hq e (List.mem_cons_of_mem _ he)
    simp only [test]
    cases th : t.isNone with
    | false => exact BitSearch.choose_complete neighbors _ sound ha pool size cross hcommon done
    | true => exact BitColor.choose_complete neighbors _ sound ha pool size cross hcommon done

/-- Quotas are listed in the order in which the three subcodes will be visited. -/
def profile (a b c : Digit) (i j k r : Nat) : Bool :=
  test BitSearch.adj [(some a,i),(some b,j),(some c,k),(none,r)] BitSearch.whole

theorem profile_complete {xs : List Word} (hx : ValidCode xs)
    (a b c : Digit) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {i j k r : Nat} (ha : i ≤ (slice xs (some a)).length)
    (hb : j ≤ (slice xs (some b)).length) (hc : k ≤ (slice xs (some c)).length)
    (hr : r ≤ (slice xs none).length) : profile a b c i j k r = true := by
  apply test_complete _ BitSearch.in_adj _ (by simp [ab,ac,bc]) hx (fun w _ => BitSearch.in_whole w)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;> assumption

end EditCode.PackedSections
