import Mathlib.Tactic.IntervalCases
import Patterns.PeakOuter
import Patterns.PeakSecond
import Patterns.PeakRows37
import Patterns.PeakRows47
import Patterns.PeakRows56
import Patterns.PeakRows65

/-!
# Strict ranking of the first two critical weights

Use the infinite-range estimate outside the table. Inside it we
match each positive integer to an independently checked trial point.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

variable {p P : ℕ}

theorem others (hp : 14 ≤ p) (h₁ : p ≠ 55) (h₂ : p ≠ 56) :
    DepthBound p 1187300 := by
  by_cases ho : p ≤ 36 ∨ 75 ≤ p
  · exact outside hp ho
  rcases lt_or_ge p 55 with hi|hi
  · have hl : 37 ≤ p := by omega
    have hh : p ≤ 54 := by omega
    clear hp h₁ h₂ ho hi
    interval_cases p
    · exact lower37
    · exact lower38
    · exact lower39
    · exact lower40
    · exact lower41
    · exact lower42
    · exact lower43
    · exact lower44
    · exact lower45
    · exact lower46
    · exact lower47
    · exact lower48
    · exact lower49
    · exact lower50
    · exact lower51
    · exact lower52
    · exact lower53
    · exact lower54
  · have hl : 57 ≤ p := by omega
    have hh : p ≤ 74 := by omega
    clear hp h₁ h₂ ho hi
    interval_cases p
    · exact lower57
    · exact lower58
    · exact lower59
    · exact lower60
    · exact lower61
    · exact lower62
    · exact lower63
    · exact lower64
    · exact lower65
    · exact lower66
    · exact lower67
    · exact lower68
    · exact lower69
    · exact lower70
    · exact lower71
    · exact lower72
    · exact lower73
    · exact lower74

theorem bounds :
    1187190.2024 < critical 55 ∧ critical 55 < 1187190.20276 ∧
    1187224.0945 < critical 56 ∧ critical 56 < 1187224.09485 :=
  ⟨lower55.lt (by decide),fifty_five,lower56.lt (by decide),fifty_six⟩

theorem runner_up (hp : 14 ≤ p) (h₁ : p ≠ 55) (h₂ : p ≠ 56) :
    critical 56 < critical p :=
  fifty_six.trans ((by norm_num : (1187224.09485:ℝ) < 1187300).trans
    (DepthBound.lt (others hp h₁ h₂) hp))

theorem earliest (hp : 14 ≤ p) (h₁ : p ≠ 55) : critical 55 < critical p := by
  have ht := fifty_five.trans
    ((by norm_num : (1187190.20276:ℝ) < 1187224.0945).trans bounds.2.2.1)
  rcases eq_or_ne p 56 with rfl|h₂
  · exact ht
  exact ht.trans (runner_up hp h₁ h₂)

theorem first_iff (P : ℕ) : firstWeight P = critical 55 ↔ P ≤ 55 := by
  obtain ⟨p,hp,hp',he⟩ := (firstWeight_min P).1
  constructor
  · intro h
    by_contra! hn
    exact (earliest hp' (by omega)).ne (he.trans h).symm
  intro h
  have hi := (firstWeight_min P).2 ⟨55,h,by decide,rfl⟩
  apply hi.antisymm
  rw [← he]
  rcases eq_or_ne p 55 with rfl|hn
  · exact le_rfl
  exact (earliest hp' hn).le

theorem second_iff (P : ℕ) : firstWeight P = critical 56 ↔ P = 56 := by
  obtain ⟨p,hp,hp',he⟩ := (firstWeight_min P).1
  constructor
  · intro h
    rcases lt_trichotomy P 56 with ht|ht|ht
    · exact ((earliest (by decide : 14 ≤ 56) (by decide)).ne
        (((first_iff P).mpr (by omega)).symm.trans h)).elim
    · exact ht
    exact ((runner_up hp' (by omega) (by omega)).ne (he.trans h).symm).elim
  rintro rfl
  have hi := (firstWeight_min 56).2 ⟨56,le_rfl,by decide,rfl⟩
  apply hi.antisymm
  rw [← he]
  rcases eq_or_ne p 56 with rfl|hn
  · exact le_rfl
  exact (runner_up hp' (by omega) hn).le

end Patterns.Density.Peak
