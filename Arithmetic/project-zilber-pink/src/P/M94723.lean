module
public import P.M19496
public import P.M24021
public import P.M52681
public import P.M48255
public import P.M62568
public import P.M00341
public import P.M72526
public import P.M08187
public import P.M92904

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w736494 (c₀ : ℝ) : ∃ (w809109 : ℝ) (m0 : ℕ), c₀ ≤ w809109 ∧ v602443 h w809109 m0 := by
  obtain ⟨c1, h1⟩ := h.w185357
  obtain ⟨c2, h2⟩ := h.w631431
  obtain ⟨w915672, h3⟩ := h.w629089
  obtain ⟨w905775, h4⟩ := h.w172953
  obtain ⟨w383179, h5⟩ := h.w611632
  obtain ⟨w550517, w911673⟩ := h.w284775
  obtain ⟨w548892, h7⟩ := h.w694772
  obtain ⟨w421463, w376869⟩ := h.w629586
  obtain ⟨w858088, w004267⟩ := h.w341980
  obtain ⟨w564439, w754179⟩ := h.w213710
  obtain ⟨w670335, w206190⟩ := h.w701325
  obtain ⟨m0, w903376, hm0, h12⟩ := h.w504981
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg w915672) (abs_nonneg w905775))
  have hb := And.intro (And.intro (abs_nonneg w383179) (abs_nonneg w550517)) (And.intro (abs_nonneg w548892) (abs_nonneg w421463))
  have hc := And.intro (And.intro (abs_nonneg w858088) (abs_nonneg w564439)) (And.intro (abs_nonneg w670335) (abs_nonneg w903376))
  obtain ⟨⟨a1, a2⟩, a3, w560602⟩ := ha
  obtain ⟨⟨w531508, w142267⟩, a7, w955566⟩ := hb
  obtain ⟨⟨w595379, w506672⟩, w970436, w023742⟩ := hc
  set w809109 : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |w915672| + |w905775| + |w383179| + |w550517| + |w548892| + |w421463| + |w858088| +
    |w564439| + |w670335| + |w903376|) with w916902
  refine ⟨w809109, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      w242273 := by linarith
      w768198 := hm0
      w243462 := by linarith
      w780036 := h1 w809109 (by linarith [le_abs_self c1])
      box := h2 w809109 (by linarith [le_abs_self c2])
      w598983 := h3 w809109 (by linarith [le_abs_self w915672])
      w752587 := h4 w809109 (by linarith [le_abs_self w905775])
      w254038 := h5  w809109 (by linarith [le_abs_self w383179])
      node := w911673 w809109 (by linarith [le_abs_self w550517])
      w265918 := h7 w809109 (by linarith [le_abs_self w548892])
      w321302 := w376869 w809109 (by linarith [le_abs_self w421463])
      goodReduction := w004267 w809109 (by linarith [le_abs_self w858088])
      cover := w754179 w809109 (by linarith [le_abs_self w564439])
      house := w206190 w809109 (by linarith [le_abs_self w670335])
      short := h12 w809109 (by linarith [le_abs_self w903376]) }

end v166225

end w883580.Field
