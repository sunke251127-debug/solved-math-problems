import Sheet
/-!
The two-refusal price of a single batch. Width means that every accepted word
has an accepted prefix requiring at most t additional letters. This covers
paths reaching an integer target t with each accepted vertex worth at least 1.
-/
namespace Screening
namespace Ratio
variable {V : Type} [DecidableEq V] {P : List V → Prop} {S A : World V}
  {p q : List V} {i j : V} {b t : ℕ} {Y : Finset V}

def goal (P : List V → Prop) : Goal V := fun F p => P p ∧ Clear F p
def Width (P : List V → Prop) (p : List V) (t : ℕ) :=
  ∀ z, P (p++z) → ∃ u v, z = u++v ∧ u.length ≤ t ∧ P (p++u)

def OpenSet (Y : Finset V) : World V :=
  fun F => F.card ≤ 2 ∧ ∀ x ∈ Y, x ∉ F

omit [DecidableEq V] in
theorem Width.after (h : Width P p t) (ng : ¬ P p) (x : V) :
    Width P (p++[x]) (t-1) := by
  intro z good
  obtain ⟨u,v,e,w,hu⟩ := h (x::z) (by simpa using good)
  cases u with
  | nil => exact (ng (by simpa using hu)).elim
  | cons a u =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨u,v,rfl,by simp at w; omega,by simpa using hu⟩

theorem pairFixed {F H : Finset V} (fi : i ∈ F) (fj : j ∈ F) (hi : i ∈ H) (hj : j ∈ H)
    (ne : i ≠ j) (f : F.card ≤ 2) (h : H.card ≤ 2) : F=H := by
  have card : ({i,j} : Finset V).card=2 := by simp [ne]
  have incl : ∀ K : Finset V, i ∈ K → j ∈ K → ({i,j} : Finset V) ⊆ K :=
    fun _ a d => Finset.insert_subset a (Finset.singleton_subset_iff.mpr d)
  exact (Finset.eq_of_subset_of_card_le (incl _ fi fj) (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le (incl _ hi hj) (by omega))

theorem afterNo (Y : Finset V) (i : V) : Few (No (OpenSet Y) i) := by
  intro x
  by_cases e : i=x
  · exact Or.inl (fun _ hf => e ▸ hf.2)
  exact Or.inr (fun _ _ f h => pairFixed f.1.2 f.2 h.1.2 h.2 e f.1.1.1 h.1.1.1)

theorem afterYes (Y : Finset V) (i : V) : Yes (OpenSet Y) i = OpenSet (insert i Y) := by
  funext F
  apply propext
  constructor
  · rintro ⟨⟨f,h⟩,a⟩
    refine ⟨f,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x; exact a
    · exact h x mem
  · rintro ⟨f,h⟩
    exact ⟨⟨f,fun x hx => h x (Finset.mem_insert_of_mem hx)⟩,h i (by simp)⟩

theorem clean (w : Win (goal P) S p b) (F : Finset V) (hf : S F) : Clear F p := by
  obtain ⟨u,_,h⟩ := w.continuation F hf
  exact fun x hx => h x (by simp [hx])

theorem route (w : Win (goal P) S p b) (h : Width P p t) (ng : ¬ P p)
    (F : Finset V) (hf : S F) :
    ∃ a l, l.length+1 ≤ t ∧ P (p++a::l) ∧ Clear F (a::l) := by
  obtain ⟨z,g,hz⟩ := w.continuation F hf
  obtain ⟨u,v,rfl,len,ok⟩ := h z g
  cases u with
  | nil => exact (ng (by simpa using ok)).elim
  | cons i u =>
    refine ⟨i,u,len,ok,?_⟩
    intro x hx
    exact hz x (List.mem_append_right _ (List.mem_append_left _ hx))

theorem play (w : Win (goal P) S p b) (ok : P (p++i::q)) (sub : Sub A S)
    (ag : Agrees A q) (rest : ∀ x ∈ i::q, ∀ B, Sub B A → (∀ F, B F → x ∈ F) →
      Win (goal P) B p 0) : Win (goal P) A p 0 := by
  by_cases bad : ∃ x ∈ q, ∀ F, A F → x ∈ F
  · obtain ⟨x,hx,h⟩ := bad
    exact rest x (by simp [hx]) A (fun _ f => f) h
  have clear : ∀ F, A F → Clear F q := by
    intro F hf x hx
    exact ((ag x hx).resolve_right (fun ne => bad ⟨x,hx,ne⟩)) F hf
  apply Win.offer i
  · apply known q (fun F hf => clear F hf.1)
    intro B sb
    apply Win.finish
    intro F hf
    obtain ⟨f,g⟩ := sb F hf
    rw [List.append_assoc,List.singleton_append]
    refine ⟨ok,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with mem|mem
    · exact clean w F (sub F f) x mem
    rcases List.mem_cons.mp mem with e|m
    · subst x; exact g
    exact clear F f x m
  · exact rest i (by simp) _ (fun _ hf => hf.1) (fun _ hf => hf.2)

def Repairs (P : List V → Prop) (Y : Finset V) (p l : List V) (x : V) :=
  ∀ A, Sub A (OpenSet Y) → Agrees A l → (∀ F, A F → x ∈ F) → Win (goal P) A p 0

theorem pairRepair (w : Win (goal P) (OpenSet Y) p b) (h : Width P p t)
    (ng : ¬ P p) (i j : V) :
    ∃ l, l.length ≤ t-1 ∧ ∀ x, (x=i ∨ x=j) → Repairs P Y p l x := by
  let R : Finset V := {i,j} \ Y
  have hr : OpenSet Y R := by
    refine ⟨?_,fun x hx hr => (Finset.mem_sdiff.mp hr).2 hx⟩
    exact (Finset.card_le_card (Finset.sdiff_subset (s:=({i,j} : Finset V)) (t:=Y))).trans
      (by by_cases e : i=j <;> simp [e])
  obtain ⟨a,l,len,ok,hc⟩ := route w h ng R hr
  refine ⟨l,by omega,?_⟩
  intro x xij A sub ag no
  apply play w ok sub ag
  intro y hy B sb ny
  apply (w.restrict (A:=B) (fun F hf => sub F (sb F hf))).unique
  intro F H f e
  have hf := sub F (sb F f)
  have hh := sub H (sb H e)
  have nx := no F (sb F f)
  have ne : x ≠ y := by
    rintro rfl
    apply hc x hy
    exact Finset.mem_sdiff.mpr ⟨by simp [xij],fun hx => hf.2 x hx nx⟩
  exact pairFixed nx (ny F f) (no H (sb H e)) (ny H e) ne hf.1 hh.1


theorem manyRepair (w : Win (goal P) (OpenSet Y) p b) (h : Width P p t)
    (ng : ¬ P p) (i : V) (q : List V) :
    ∃ l, l.length ≤ (max q.length 1)*(t-1) ∧ ∀ x ∈ i::q, Repairs P Y p l x := by
  induction q with
  | nil =>
    obtain ⟨l,len,c⟩ := pairRepair w h ng i i
    refine ⟨l,by simpa using len, fun x hx => c x (Or.inl (by simpa using hx))⟩
  | cons a q ih =>
    obtain ⟨l,len,c⟩ := pairRepair w h ng i a
    by_cases e : q=[]
    · subst q
      exact ⟨l,by simpa using len,fun x hx => c x (by simpa using hx)⟩
    obtain ⟨m,lenm,d⟩ := ih
    have pos : 0 < q.length := List.length_pos_iff.mpr e
    rw [max_eq_left pos] at lenm
    refine ⟨l++m,?_,?_⟩
    · rw [List.length_append,List.length_cons,max_eq_left (by omega),Nat.succ_mul]
      omega
    intro x hx A sub ag no
    by_cases hxa : x=a
    · exact c x (Or.inr hxa) A sub
        (agreesFor ag (fun _ hf => hf) (by intro y hy; simp [hy])) no
    · have hx' : x ∈ i::q := by simpa [hxa] using hx
      exact d x hx' A sub (agreesFor ag (fun _ hf => hf) (by intro y hy; simp [hy])) no

theorem square (w : Win (goal P) (OpenSet Y) p b) (h : Width P p t) :
    Sheet (goal P) (OpenSet Y) p (t*(t-1)) := by
  by_cases good : P p
  · exact emptySheet (.finish (fun F hf => ⟨good, clean w F hf⟩))
  obtain ⟨i,q,len,ok,_⟩ := route w h good ∅ ⟨by simp,by simp⟩
  obtain ⟨m,lenm,d⟩ := manyRepair w h good i q
  refine ⟨q++m,?_,?_⟩
  · rw [List.length_append]
    by_cases z : t=1
    · subst t
      simp at lenm
      subst m
      have qz : q.length = 0 := by omega
      simp [qz]
    have le := Nat.mul_le_mul_right (t-1) (show max q.length 1 ≤ t-1 by omega)
    have e : (t-1)*(t-1)+(t-1)=t*(t-1) := by
      rw [← Nat.succ_mul, show (t-1).succ=t by omega]
    omega
  intro A sub ag
  apply play w ok sub (agreesFor ag (fun _ hf => hf) (by intro y hy; simp [hy]))
  intro x hx B sb no
  exact d x hx B (fun F hf => sub F (sb F hf))
    (agreesFor ag sb (by intro y hy; simp [hy])) no

theorem priceStep (w : Win (goal P) S p b) (h : Width P p t)
    (eq : S = OpenSet Y) : Sheet (goal P) S p (b*(t-1)) := by
  induction w generalizing Y t with
  | finish f => exact emptySheet (.finish f)
  | @pay S p b i yp np ih _ =>
    subst S
    by_cases le : t ≤ b+1
    · exact (square (.pay i yp np) h).grow (Nat.mul_le_mul_right _ le)
    have a := ih h (afterYes Y i)
    have d := oneStatic np (afterNo Y i)
    apply (a.combinePay d).grow
    rw [Nat.succ_mul]
    omega
  | @offer S p b i yp np ih _ =>
    subst S
    have root := Win.offer i yp np
    by_cases le : t ≤ b
    · exact (square root h).grow (Nat.mul_le_mul_right _ le)
    by_cases ok : P p
    · exact emptySheet (.finish (fun F hf => ⟨ok,clean root F hf⟩))
    by_cases zero : b=0
    · subst b; exact emptySheet root
    have a := ih (h.after ok i) (afterYes Y i)
    have d := oneStatic np (afterNo Y i)
    apply (a.combineOffer d).grow
    rw [← Nat.mul_succ, show (t-1-1).succ=t-1 by omega]

theorem price (w : Win (goal P) (Budget V 2) [] b) (h : Width P [] t) :
    Sheet (goal P) (Budget V 2) [] (b*(t-1)) :=
  priceStep w h (Y:=∅) (by funext F; simp [Budget,OpenSet])

end Ratio
end Screening
