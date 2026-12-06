import Nine.Reduction
import Nine.PathModel

namespace Nine

/-- The source assigned to the zero-based round `t` has `m-1-t` steps left
in which to spread along its path. -/
def RoundSchedule (m : Nat) (ts : List Nat) : Prop :=
  ∃ f : Fin m → Ball, (∀ t, (f t).radius=m-1-t.val) ∧
    (∀ t, IsVertex ts (f t).path (f t).pos) ∧
    ∀ i x, IsVertex ts i x → ∃ t, (f t).Covers i x

private theorem odds_len (m : Nat) : (odds m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [odds,ih]

private theorem odds_index (m i : Nat) (hi : i<m) :
    (odds m)[i]?=some (2*(m-1-i)+1) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [odds]
    | succ i =>
      rw [odds,List.getElem?_cons_succ,ih i (by omega)]
      congr 2
      omega

theorem burnsIn_iff_roundSchedule (m : Nat) (ts : List Nat) :
    BurnsIn m ts ↔ RoundSchedule m ts := by
  constructor
  · rintro ⟨bs, hw, hv, hc⟩
    obtain ⟨ordered, perm, widths⟩ := lift_map_perm hw bs rfl
    have hl : ordered.length=m := by
      simpa [odds_len] using congrArg List.length widths
    let f (t : Fin m) := ordered[t.val]'(by omega)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro t
      have eq := congrArg (fun l : List Nat => l[t.val]?) widths
      simp only [List.getElem?_map,odds_index _ _ t.isLt,
        List.getElem?_eq_getElem (show t.val<ordered.length by omega), Option.map_some,
        Option.some.injEq] at eq
      change 2*(f t).radius+1=2*(m-1-t.val)+1 at eq
      omega
    · intro t
      exact hv _ (perm.mem_iff.mpr (List.getElem_mem _))
    · intro i x hx
      obtain ⟨b,hb,cov⟩ := hc i x hx
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (perm.mem_iff.mp hb)
      exact ⟨⟨j,by omega⟩, by dsimp [f]; simpa [eq] using cov⟩
  · rintro ⟨f, hrs, hv, hc⟩
    refine ⟨List.ofFn f, ?_, ?_, ?_⟩
    · apply List.Perm.of_eq
      apply List.ext_getElem (by simp [odds_len])
      intro i h1 h2
      have hi : i<m := by simpa [odds_len] using h2
      have eq := odds_index m i hi
      rw [List.getElem?_eq_getElem h2] at eq
      rw [List.getElem_map,List.getElem_ofFn]
      exact (by simpa [Ball.width, hrs] using (Option.some.inj eq).symm)
    · intro b hb
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hb
      exact hv t
    · intro i x hx
      obtain ⟨t,ht⟩ := hc i x hx
      exact ⟨f t,List.mem_ofFn.mpr ⟨t,rfl⟩,ht⟩

end Nine
