import EditCode.ResidualRows
import EditCode.PrefixProfiles
import EditCode.PackedAdjNative

namespace EditCode.FastPrefix

open PackedSections (Label label slice bucket in_bucket sortedPlan)

/-- Choose each specified secondary section with color pivots. The final label
    splits the residual code between the two remaining leading digits. -/
def test (adj : Word → Nat) : List (Label × Nat) → Nat → Bool
  | [], _ => true
  | (none,n) :: _, common => ResidualRows.test adj n (common &&& bucket none)
  | (some t,n) :: rest, common =>
    ColorPivots.choose adj (test adj rest) n (common &&& bucket (some t)) common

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

theorem complete (adj : Word → Nat)
    (sound : ∀ {x y}, Compatible x y → BitSearch.Has (adj x) y)
    (todo : List (Label × Nat)) {c : List Word} {common : Nat}
    (hd : (todo.map Prod.fst).Nodup) (hc : ValidCode c) (hin : BitSearch.Contains common c)
    (hq : ∀ e ∈ todo, e.2 ≤ (slice c e.1).length) : test adj todo common = true := by
  induction todo generalizing c common with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨t,n⟩
    let A := slice c t
    have va : ValidCode A := hc.sublist (List.filter_sublist ..)
    have pool : BitSearch.Contains (common &&& bucket t) A := by
      intro w hw
      have h := List.mem_filter.mp hw
      exact BitSearch.in_inter (hin _ h.1) (in_bucket _ h.2)
    have size : n ≤ A.length := hq (t,n) List.mem_cons_self
    cases t with
    | none =>
      refine ResidualRows.complete adj sound va pool ?_ size
      intro w hw eq
      have no := (List.mem_filter.mp hw).2
      simp [label,eq] at no
    | some i =>
      let B := c.filter (fun w => label w != some i)
      have vb : ValidCode B := hc.sublist (List.filter_sublist ..)
      refine ColorPivots.choose_complete adj _ sound va pool size (B := B) ?_ ?_ ?_
      · intro x hx y hy
        obtain ⟨h,e⟩ := List.mem_filter.mp hx
        obtain ⟨g,f⟩ := List.mem_filter.mp hy
        apply different hc h g
        intro eq
        subst y
        exact (bne_iff_ne.mp f) (beq_iff_eq.mp e)
      · exact fun w h => hin w (List.mem_filter.mp h).1
      · intro us hu
        have hdd := List.nodup_cons.mp hd
        apply ih hdd.2 vb hu
        intro e he
        have ne : e.1 ≠ some i := by
          intro eq
          exact hdd.1 (eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
        have same : slice B e.1 = slice c e.1 := by
          simp only [B,slice,List.filter_filter]
          apply List.filter_congr
          intro w _
          by_cases hy : label w = e.1
          · simp [hy,ne]
          · simp [hy]
        rw [same]
        exact hq e (List.mem_cons_of_mem _ he)

def check (a b d r : Nat) : Bool :=
  !test PackedAdj.adj (sortedPlan a b d r) BitSearch.whole

theorem excludes {a b d r : Nat} (ok : check a b d r = true)
    {xs : List Word} (hx : ValidCode xs)
    (ha : a ≤ (slice xs (some 0)).length) (hb : b ≤ (slice xs (some 1)).length)
    (hd : d ≤ (slice xs (some 2)).length) (hr : r ≤ (slice xs none).length) : False := by
  have hp : (sortedPlan a b d r).Perm [(some 0,a),(some 1,b),(some 2,d),(none,r)] :=
    (List.mergeSort_perm _ _).append_right _
  have yes : test PackedAdj.adj (sortedPlan a b d r) BitSearch.whole = true := by
    apply complete _ PackedAdj.Native.sound _ ((hp.map _).nodup_iff.mpr (by simp)) hx
      (fun w _ => BitSearch.in_whole w)
    intro e he
    have hs := hp.mem_iff.mp he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> assumption
  simp [check,yes] at ok

end EditCode.FastPrefix
