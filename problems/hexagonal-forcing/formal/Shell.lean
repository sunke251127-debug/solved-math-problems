import Honey

namespace Hex.Honey

structure Layout (h : ℕ) where
  cell : Fin h → Pt
  tag : Pt → ℕ
  atTag : Pt → Fin h
  first : Fin h → Fin 6
  width : Fin h → Fin 6

namespace Layout
variable {h : ℕ} (T : Layout h)

def inside : Cells := fun p => ∃ i, T.cell i=p
def segment (n : ℕ) : Cells := fun p => ∃ i, i.val<n ∧ T.cell i=p

def Correct : Prop :=
  (∀ i, T.tag (T.cell i) = i.val+1 ∧ (0<i.val → 0<(T.width i).val)) ∧
  ∀ i, ∀ d : Fin 6,
    let p := T.cell i + dir d
    let a := T.tag p
    (0<a ∧ a ≤ i.val → T.cell (T.atTag p) = p) ∧
    ((0<a ∧ a ≤ i.val) ↔ (d.val+6-(T.first i).val)%6 < (T.width i).val)

theorem shell (pos : 0<h) (check : T.Correct) : Disk T.inside h := by
  have all (n : ℕ) (hn : n < h) : Disk (T.segment (n+1)) (n+1) := by
    induction n with
    | zero =>
      let z : Fin h := ⟨0,hn⟩
      have eq : T.segment 1 = (fun p => p=T.cell z) := by
        funext p
        apply propext
        constructor
        · rintro ⟨i,h,rfl⟩
          rw [show i=z by exact Fin.ext (show i.val = 0 by omega)]
        · intro a
          exact ⟨z,show 0<1 by decide,a.symm⟩
      rw [eq]
      exact Disk.one _
    | succ n ih =>
      let i : Fin h := ⟨n+1,hn⟩
      have eq : T.segment (n+1+1) = (fun p => T.segment (n+1) p ∨ p=T.cell i) := by
        funext p
        apply propext
        constructor
        · rintro ⟨j,g,rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with u|u
          · exact Or.inl ⟨j,u,rfl⟩
          · exact Or.inr (congrArg _ (show j=i from Fin.ext u))
        · rintro (⟨j,v,rfl⟩|rfl)
          · exact ⟨j,by omega,rfl⟩
          · exact ⟨i,Nat.lt_succ_self _,rfl⟩
      rw [eq]
      apply Disk.grow (ih (by omega))
      · rintro ⟨j,v,e⟩
        have a := congrArg T.tag e
        rw [(check.1 j).1,(check.1 i).1] at a
        change j.val + 1 = n+1+1 at a
        omega
      · refine ⟨T.first i,T.width i,(check.1 i).2 (Nat.succ_pos _),?_⟩
        intro d
        obtain ⟨ok,e⟩ := check.2 i d
        rw [← e]
        constructor
        · rintro ⟨j,u,v⟩
          rw [← v,(check.1 j).1]
          change 0<j.val+1 ∧ j.val+1 ≤ n+1
          omega
        · intro u
          have hit := ok u
          let j := T.atTag (T.cell i+dir d)
          refine ⟨j,?_,hit⟩
          have a := (check.1 j).1
          change T.cell j = _ at hit
          rw [hit] at a
          have b := u.2
          rw [a] at b
          change j.val+1 ≤ n+1 at b
          omega
  have e : T.inside = T.segment h := by
    funext p
    apply propext
    exact ⟨by rintro ⟨i,r⟩;exact ⟨i,i.isLt,r⟩,by rintro ⟨i,_,r⟩;exact ⟨i,r⟩⟩
  rw [e]
  have a := all (h-1) (by omega)
  rwa [show h-1+1=h by omega] at a
end Layout
end Hex.Honey
