import Ascent.Width
import Ascent.PartitionData
import Mathlib.Data.List.Chain

namespace Ascent

private theorem ascent_prefix (p s : List Nat) (h : AscentWord (p++s)) : AscentWord p := by
  induction s using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton s x ih =>
    rw [← List.append_assoc] at h
    exact ih ((ascentWord_snoc_iff _ _).mp h).1

private theorem cap_le_length (p : List Nat) : cap p ≤ p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [cap]
  | append_singleton p x ih =>
    have h := cap_snoc_le p x
    simp only [List.length_append,List.length_singleton]
    omega

private theorem choices_le_length (p : List Nat) : (choices p).card ≤ p.length + 1 := by
  have hs : choices p ⊆ Finset.range (cap p + 1) := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  have := cap_le_length p
  omega

private theorem binary_cut {w : List Nat} (h : ∃ x ∈ w, 1 < x) :
    ∃ p M s, w = p ++ M::s ∧ (∀ x ∈ p, x ≤ 1) ∧ 1 < M := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : 1 < a
    · exact ⟨[],a,w,rfl,by simp,ha⟩
    · obtain ⟨x,hx,hx'⟩ := h
      have hxw : x ∈ w := (List.mem_cons.mp hx).resolve_left (by omega)
      obtain ⟨p,M,s,he,hb,hM⟩ := ih ⟨x,hxw,hx'⟩
      exact ⟨a::p,M,s,by simp [he], fun y hy => by
        rcases List.mem_cons.mp hy with h | h
        · omega
        · exact hb y h, hM⟩

private theorem zero_rises {w : List Nat} (hw : ∀ x ∈ w, x = 0) : risesFrom 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a s ih =>
    have ha := hw a (by simp)
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp [risesFrom, ha, ht]

/-- Each internal link of a maximal increasing run accounts for one ascent. -/
private theorem increasing_runs (a : Nat) (w : List Nat) :
    ∃ (t : List Nat) (qs : List (List Nat)), w = t ++ qs.flatten ∧ (a::t).Pairwise (· < ·) ∧
      (∀ q ∈ qs, q ≠ [] ∧ q.Pairwise (· < ·)) ∧
      (1+qs.length) + risesFrom a w = (a::w).length := by
  induction w generalizing a with
  | nil => exact ⟨[],[],rfl,by simp,by simp,by simp [risesFrom]⟩
  | cons c w ih =>
    obtain ⟨t,qs,he,hs,hqs,hlen⟩ := ih c
    by_cases h : a < c
    · refine ⟨c::t,qs,by simp [he],?_,hqs,?_⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,hs⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact Nat.lt_trans h ((List.pairwise_cons.mp hs).1 x hx)
      · simp only [risesFrom, if_pos h, List.length_cons] at *
        omega
    · refine ⟨[],(c::t)::qs,by simp [he],by simp,?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨by simp,hs⟩
        · exact hqs q hq
      · simp only [risesFrom, if_neg h, Nat.zero_add, List.length_cons] at *
        omega

private theorem ascents_append_head_le (p : List Nat) (a : Nat) (s : List Nat) :
    ascents (p ++ a::s) ≤ p.length + ascents (a::s) := by
  have help (u : List Nat) (c : Nat) :
      risesFrom c (u ++ a::s) ≤ u.length + 1 + risesFrom a s := by
    induction u generalizing c with
    | nil =>
      simp only [List.nil_append,risesFrom,List.length_nil]
      split <;> omega
    | cons d u ih =>
      have h := ih d
      simp only [List.cons_append,risesFrom,List.length_cons]
      split <;> omega
  cases p with
  | nil => simp
  | cons c u => simpa [ascents,Nat.add_assoc] using help u c

private theorem widths_after_binary {p s : List Nat} {M : Nat}
    (ha : AscentWord ((0::p) ++ M::s)) (hv : Avoids ((0::p) ++ M::s))
    (hpos : ∀ x ∈ M::s, 0 < x) (u v : List Nat) (he : M::s = u++v) :
    (choices ((0::p) ++ u)).card ≤ (0::p).length + 2 := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    simp only [List.append_nil]
    exact (choices_le_length _).trans (by omega)
  | append_singleton u y ih =>
    by_cases hu : u = []
    · subst u
      simpa using choices_le_length ((0::p)++[y])
    · obtain ⟨u',x,hu'⟩ := (List.eq_nil_or_concat' u).resolve_left hu
      subst u
      have he' : M::s = (u'++[x]) ++ y::v := by simpa using he
      have hi := ih (y::v) he'
      have hw' : ((0::p) ++ M::s) = (((0::p)++u')++[x]) ++ y::v := by simp [he']
      have ha' := ascent_prefix _ _ (hw' ▸ ha)
      have hv' : Avoids (((0::p)++u')++[x]) := hv.sublist (by
        rw [hw']
        exact List.sublist_append_left _ _)
      have hx := hpos x (by rw [he']; simp)
      have hp : [0,x].Sublist (((0::p)++u')++[x]) := by
        apply List.Sublist.append (l₁ := [0]) (r₁ := [x])
        · exact List.singleton_sublist.mpr (by simp)
        · exact List.Sublist.refl _
      have hwid := width_snoc hx hp ha' hv' (y := y)
      simpa [List.append_assoc] using hwid.trans (by simpa [List.append_assoc] using hi)

/-- Witnesses used by the run encoding of any nonbinary avoider.
    The width bound holds at every prefix of the positive tail. -/
structure MaximalRunPartition (w : List Nat) where
  pre : List Nat
  runs : List (List Nat)
  word_eq : w = pre ++ runs.flatten
  pre_support : pre.toFinset = {0,1}
  tail_large : ∀ x ∈ runs.flatten, 2 ≤ x
  tail_avoids : AvoidsABA runs.flatten
  increasing : ∀ q ∈ runs, q ≠ [] ∧ q.Pairwise (· < ·)
  pre_length : pre.length ≤ w.length - w.toFinset.card + 2
  run_count : runs.length ≤ w.length - w.toFinset.card + 2
  total_length : (runs.map List.length).sum ≤ w.length
  max_runs : runs.length + ascents runs.flatten = runs.flatten.length
  width : ∀ u v : List Nat, runs.flatten = u++v →
    (choices (pre++u)).card ≤ w.length - w.toFinset.card + 4

theorem nonbinary_run_partition {w : List Nat} (ha : AscentWord w) (hv : Avoids w)
    (hn : ∃ x ∈ w, 1 < x) : Nonempty (MaximalRunPartition w) := by
  obtain ⟨p,M,s,rfl,hbinary,hM⟩ := binary_cut hn
  have hpre : AscentWord (p++[M]) := ascent_prefix (p++[M]) s (by simpa using ha)
  obtain ⟨hp,hcap⟩ := (ascentWord_snoc_iff p M).mp hpre
  cases p with
  | nil => simp [cap] at hcap; omega
  | cons a p =>
    have ha0 : AscentWord ([a]++p) := hp
    have hasing := ascent_prefix [a] p ha0
    have ha' := ((ascentWord_snoc_iff [] a).mp hasing).2
    simp [cap] at ha'
    subst a
    have h1 : 1 ∈ p := by
      by_contra hnot
      have hz := zero_rises (w := p) (fun x hx => by
        have hl := hbinary x (List.mem_cons_of_mem _ hx)
        have hne : x ≠ 1 := fun he => hnot (he ▸ hx)
        omega)
      simp [cap,ascents,hz] at hcap
      omega
    have hsupp : (0::p).toFinset = {0,1} := by
      ext x
      simp only [List.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hx
        have := hbinary x hx
        omega
      · rintro (rfl|rfl) <;> simp [h1]
    obtain ⟨hz,havoid⟩ := (avoids_first_record_iff
      (fun x hx => hbinary x (List.mem_cons_of_mem _ hx)) h1 hM).mp hv
    have hlarge : ∀ x ∈ M::s, 2 ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with he | he
      · omega
      · exact hz x he
    obtain ⟨t,qs,ht,hincr,hqr,hrlen⟩ := increasing_runs M s
    let runs := (M::t)::qs
    have hflat : runs.flatten = M::s := by simp [runs,ht]
    have hl : ((0::p) ++ M::s).length = (0::p).length + (M::s).length := List.length_append
    have hcard : ((0::p) ++ M::s).toFinset.card ≤ 2 + (M::s).length := by
      rw [List.toFinset_append, hsupp]
      calc
        _ ≤ ({0,1} : Finset Nat).card + (M::s).toFinset.card := Finset.card_union_le _ _
        _ ≤ 2 + (M::s).length := by simpa using List.toFinset_card_le (l := M::s)
    have hprelen : (0::p).length ≤ ((0::p) ++ M::s).length - ((0::p) ++ M::s).toFinset.card + 2 := by omega
    have hmax : runs.length + ascents (M::s) = (M::s).length := by
      simpa [runs,ascents,Nat.add_comm] using hrlen
    refine ⟨⟨0::p,runs,by rw [hflat],hsupp,by rwa [hflat],by rwa [hflat],?_,
      hprelen,?_,?_,by rwa [hflat],?_⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · exact ⟨by simp,hincr⟩
      · exact hqr q hm
    · have hd := distinct_le_ascents _ ha
      have hr := ascents_append_head_le (0::p) M s
      omega
    · rw [← List.length_flatten, hflat]
      omega
    · intro u v he
      rw [hflat] at he
      have := widths_after_binary ha hv (fun x hx => by have := hlarge x hx; omega) u v he
      omega

theorem nonbinary_partition {w : List Nat} (ha : AscentWord w) (hv : Avoids w)
    (hn : ∃ x ∈ w, 1 < x) : Nonempty (RunPartition w) := by
  obtain ⟨z⟩ := nonbinary_run_partition ha hv hn
  refine ⟨⟨z.pre,z.runs,z.word_eq,?_,z.pre_support,z.tail_large,z.tail_avoids,
    fun q hq => (z.increasing q hq).2,fun q hq => (z.increasing q hq).1,z.run_count,?_⟩⟩
  · intro x hx
    have hz := List.mem_toFinset.mpr hx
    rw [z.pre_support] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    omega
  · rintro u ⟨v,hv⟩
    exact z.width u v hv.symm

end Ascent
