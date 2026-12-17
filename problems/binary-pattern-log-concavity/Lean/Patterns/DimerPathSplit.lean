import Patterns.DimerPathRoots

/-! Normalised linear factors. Zero weights may pad a factor
list up to any valid degree bound. -/

noncomputable section
namespace Patterns.Weighted.PathSpectrum
open Polynomial
open scoped ComplexConjugate

def factor (a : ℝ) : ℝ[X] := C a*X+1

def series : List ℝ → ℝ[X]
  | [] => 1
  | a::as => factor a*series as

def InRange (s : List ℝ) := ∀ a ∈ s, 0 ≤ a ∧ a ≤ 4

theorem take_factor {P : ℝ[X]} (hp : Confined P) (hd : 0 < P.natDegree) :
    ∃ a : ℝ, 0 < a ∧ a < 4 ∧ ∃ Q, P=factor a*Q := by
  have hx : 0 < (P.map Complex.ofRealHom).natDegree := by rwa [natDegree_map]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hx).ne'
  obtain ⟨t,ht,rfl⟩ := hp x hx
  have he : eval t P=0 := by
    change eval (Complex.ofRealHom t) (P.map Complex.ofRealHom)=0 at hx
    rw [eval_map_apply] at hx
    simpa using hx
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot t from he)
  have hg : 0 < -t := by linarith
  refine ⟨1/(-t),by positivity,(div_lt_iff₀ hg).mpr (by linarith),C (-t)*Q,?_⟩
  have ha : C (1/(-t))*C (-t)=(1:ℝ[X]) := by rw [← map_mul,div_mul_cancel₀ _ hg.ne',map_one]
  rw [hQ,factor,← mul_assoc,add_mul,mul_right_comm (C _) X,ha,one_mul,one_mul,map_neg,sub_eq_add_neg]

theorem factor_list {m : ℕ} {P : ℝ[X]} (hp : Confined P) (hd : P.natDegree ≤ m)
    (hc : eval 0 P=1) : ∃ s, InRange s ∧ s.length=m ∧ P=series s := by
  induction m generalizing P with
  | zero =>
    refine ⟨[],by simp [InRange],rfl,?_⟩
    rw [eq_C_of_natDegree_le_zero hd,coeff_zero_eq_eval_zero,hc,map_one,series]
  | succ m ih =>
    rcases eq_zero_or_pos P.natDegree with h|h
    · obtain ⟨s,hs,hl,he⟩ := ih hp (by omega) hc
      refine ⟨0::s,?_,by simp [hl],?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|hi
        · norm_num
        exact hs _ hi
      · simp [series,factor,he]
    obtain ⟨a,ha,ha',Q,hq⟩ := take_factor hp h
    have ht : eval 0 Q=1 := by simpa [hq,factor] using hc
    have hu : Q ≠ 0 := by intro he; simp [he] at ht
    have hk : (factor a).natDegree=1 := by
      simpa [factor] using natDegree_linear (b:=1) ha.ne'
    have hv : factor a ≠ 0 := by intro he; simp [he] at hk
    rw [hq,natDegree_mul hv hu,hk] at hd
    have hr : Confined Q := by
      intro x hx
      apply hp
      rw [hq,Polynomial.map_mul,IsRoot.def,eval_mul,hx,mul_zero]
    obtain ⟨s,hs,hl,he⟩ := ih hr (by omega) ht
    refine ⟨a::s,?_,by simp [hl],by rw [hq,series,he]⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hi
    · exact ⟨ha.le,ha'.le⟩
    exact hs _ hi

theorem path_split (n : ℕ) :
    ∃ s, InRange s ∧ s.length=n/2 ∧ path n=series s :=
  factor_list (path_confined n) (path_degree n) (path_at_zero n)

end Patterns.Weighted.PathSpectrum
