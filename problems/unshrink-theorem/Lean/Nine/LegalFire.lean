import Nine.Rounds
import Nine.PathCapacity

namespace Nine

abbrev FireState := Nat → Nat → Prop

/-- In one round the new source burns, and every previously burning vertex
spreads by at most one edge on its own path. -/
def afterIgnition (ts : List Nat) (s : FireState) (p q : Nat) : FireState :=
  fun i x => IsVertex ts i x ∧
    ((i = p ∧ x = q) ∨ (∃ y, s i y ∧ x ≤ y+1 ∧ y ≤ x+1))

inductive LegalTrace (ts : List Nat) : Nat → FireState → Prop
  | start : LegalTrace ts 0 (fun _ _ => False)
  | ignite {k s p q} (prev : LegalTrace ts k s) (vertex : IsVertex ts p q)
      (fresh : ¬s p q) : LegalTrace ts (k+1) (afterIgnition ts s p q)

/-- All vertices are burning after a sequence of at most m legal ignitions. -/
def LegallyBurnableBy (m : Nat) (ts : List Nat) : Prop :=
  ∃ k ≤ m, ∃ s : FireState, LegalTrace ts k s ∧ ∀ i x, IsVertex ts i x → s i x

private theorem previous_vertex {ts : List Nat} {i p x r : Nat}
    (hp : IsVertex ts i p) (hx : IsVertex ts i x)
    (hxp : x ≤ p+r+1) (hpx : p ≤ x+r+1) :
    ∃ y, IsVertex ts i y ∧ y ≤ p+r ∧ p ≤ y+r ∧ x ≤ y+1 ∧ y ≤ x+1 := by
  obtain ⟨n,he,hp⟩ := hp
  obtain ⟨n',he',hx⟩ := hx
  have eqn : n' = n := Option.some.inj (he'.symm.trans he)
  subst n'
  rcases lt_trichotomy x p with hl | heq | hg
  · exact ⟨x+1,⟨n,he,by omega⟩,by omega,by omega,by omega,by omega⟩
  · exact ⟨x,⟨n,he,hx⟩,by omega,by omega,by omega,by omega⟩
  · exact ⟨x-1,⟨n,he,by omega⟩,by omega,by omega,by omega,by omega⟩

private def Dominates {m : Nat} (ts : List Nat) (f : Fin m → Ball) (k : Nat) (s : FireState) :=
  ∀ t : Fin m, t.val < k → ∀ x, IsVertex ts (f t).path x →
    x ≤ (f t).pos+(k-1-t.val) → (f t).pos ≤ x+(k-1-t.val) → s (f t).path x

private theorem simulate {m : Nat} {ts : List Nat} (f : Fin m → Ball)
    (hv : ∀ t, IsVertex ts (f t).path (f t).pos) (k : Nat) (hk : k ≤ m) :
    LegallyBurnableBy k ts ∨ ∃ s, LegalTrace ts k s ∧ Dominates ts f k s := by
  classical
  induction k with
  | zero =>
    right
    exact ⟨_,.start,fun t ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨j,hj,s,tr,done'⟩ | ⟨s,tr,dom⟩
    · exact Or.inl ⟨j,by omega,s,tr,done'⟩
    by_cases done' : ∀ i x, IsVertex ts i x → s i x
    · exact Or.inl ⟨k,by omega,s,tr,done'⟩
    push_neg at done'
    obtain ⟨i,x,hx,fresh⟩ := done'
    let cur : Fin m := ⟨k,by omega⟩
    -- Keep the planned center when possible. If it is already burning, any
    -- fresh vertex supplies a legal ignition without losing its influence.
    have choose : ∃ p q, IsVertex ts p q ∧ ¬s p q ∧
        (s (f cur).path (f cur).pos ∨ ((f cur).path=p ∧ (f cur).pos=q)) := by
      by_cases used : s (f cur).path (f cur).pos
      · exact ⟨i,x,hx,fresh,Or.inl used⟩
      · exact ⟨_,_,hv cur,used,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨p,q,hpq,new',hcenter⟩ := choose
    right
    refine ⟨_,.ignite tr hpq new',?_⟩
    intro t ht x hx1 hu hl
    by_cases eq : t.val=k
    · have tc : t=cur := Fin.ext eq
      subst t
      have xx : x=(f cur).pos := by
        have e : k+1-1-cur.val = 0 := by simp [cur]
        rw [e, Nat.add_zero] at hu hl
        omega
      subst x
      refine ⟨hv cur,?_⟩
      rcases hcenter with old | hit
      · exact Or.inr ⟨_,old,by omega,by omega⟩
      · exact Or.inl hit
    · have before : t.val < k := by omega
      obtain ⟨y,hy,yhi,ylo,xhi,xlo⟩ := previous_vertex (r:=k-1-t.val) (hv t) hx1
        (by omega) (by omega)
      exact ⟨hx1,Or.inr ⟨y,dom t before y hy yhi ylo,xhi,xlo⟩⟩

theorem legallyBurnableBy_of_burnsIn {m : Nat} {ts : List Nat} (h : BurnsIn m ts) :
    LegallyBurnableBy m ts := by
  obtain ⟨f,hr,hv,hcover⟩ := (burnsIn_iff_roundSchedule m ts).mp h
  rcases simulate f hv m (Nat.le_refl _) with done' | ⟨s,tr,dom⟩
  · exact done'
  refine ⟨m,Nat.le_refl _,s,tr,?_⟩
  intro i x hx
  obtain ⟨t,ht⟩ := hcover i x hx
  obtain ⟨eq,hu,hl⟩ := ht
  subst i
  rw [hr t] at hu hl
  exact dom t t.isLt x hx hu hl

private def grow (b : Ball) : Ball := { b with radius := b.radius+1 }

private theorem odds_grow (k : Nat) : (odds k).map (·+2) ++ [1] = odds (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [odds,List.map_cons,List.cons_append] at ih ⊢
    exact congrArg₂ List.cons (by omega) ih

private theorem balls_of_trace {ts : List Nat} {k : Nat} {s : FireState} (tr : LegalTrace ts k s) :
    ∃ bs : List Ball, (bs.map Ball.width).Perm (odds k) ∧
      (∀ b ∈ bs, IsVertex ts b.path b.pos) ∧
      ∀ i x, s i x → ∃ b ∈ bs, b.Covers i x := by
  induction tr with
  | start => exact ⟨[],.nil,by simp,fun _ _ h => h.elim⟩
  | @ignite k s p q _ vertex _ ih =>
    obtain ⟨bs,hp,hv,hc⟩ := ih
    let source : Ball := ⟨p,q,0⟩
    refine ⟨bs.map grow ++ [source],?_,?_,?_⟩
    · have e : Ball.width ∘ grow = fun b => b.width+2 := by
        funext b
        simp [Ball.width,grow]
        omega
      have hh := (hp.map (·+2)).append_right [1]
      simpa [List.map_map, e, source, Ball.width, odds_grow, Function.comp_def] using hh
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
        exact hv a ha
      · have hb' : b=source := by simpa using hb
        exact hb' ▸ vertex
    · intro i x hx
      rcases hx.2 with ⟨rfl,rfl⟩ | ⟨y,hy,xhi,xlo⟩
      · exact ⟨source,by simp,⟨rfl,by simp [source],by simp [source]⟩⟩
      · obtain ⟨b,hb,eq,hi,lo⟩ := hc i y hy
        refine ⟨grow b,List.mem_append_left _ (List.mem_map_of_mem hb),eq,?_,?_⟩ <;>
          dsimp [grow] <;> omega

theorem legallyBurnableBy_iff (m : Nat) (ts : List Nat) :
    LegallyBurnableBy m ts ↔ ∃ k ≤ m, BurnsIn k ts := by
  constructor
  · rintro ⟨k,hk,s,tr,done'⟩
    obtain ⟨bs,hp,hv,hc⟩ := balls_of_trace tr
    exact ⟨k,hk,bs,hp,hv,fun i x hi => hc i x (done' i x hi)⟩
  · rintro ⟨k,hk,h⟩
    obtain ⟨j,hj,s,tr,done'⟩ := legallyBurnableBy_of_burnsIn h
    exact ⟨j,hj.trans hk,s,tr,done'⟩

theorem legallyBurnableBy_iff_burnsIn_of_square {m : Nat} {ts : List Nat}
    (sq : ts.sum = m*m) : LegallyBurnableBy m ts ↔ BurnsIn m ts := by
  refine ⟨?_, legallyBurnableBy_of_burnsIn⟩
  intro h
  obtain ⟨k,hk,hb⟩ := (legallyBurnableBy_iff m ts).mp h
  have hl := size_le_of_burnsIn hb
  rw [sq,Nat.mul_self_le_mul_self_iff] at hl
  exact Nat.le_antisymm hk hl ▸ hb

end Nine
