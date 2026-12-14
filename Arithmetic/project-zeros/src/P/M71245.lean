module

public import P.M57269
public import P.M60941
public import P.M06340
public import P.M31909

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

theorem w905766 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
    ∃ y : w231743.w.W.M.F, w231743.w.IsRat y R.Z w231743.D ∧
      dist y (w538969 R X) ≤ 2 * w231743.x ^ (-12 : ℝ) * Real.sqrt (w231743.x * w231743.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w745168.w718383 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w745168.w369040 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ w402844 (le_trans (le_max_left _ _) hc) w908345 w066321 c B
  obtain ⟨x₂, k₂⟩ := h₂ w402844 (le_trans (le_max_right _ _) hc) w908345 w066321 c B
  refine ⟨max x₁ x₂, fun w231743 R hx X w698149 w073787 => ?_⟩
  haveI := w231743.w107780
  have hU : w369767 fun o (ν : Fin w231743.N) => X (.inl ν) o :=
    w745168.w687093 (fun o => ((fun k => X k o), fun b => w698149 b o)) w073787
  obtain ⟨y, hy, hdy⟩ := w231743.w978209 (fun ν => X (.inl ν)) hU
  obtain ⟨w512847, hnum⟩ := k₂ w231743 R (le_trans (le_max_right _ _) hx)
  have w752278 := k₁ w231743 R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono w512847, hy.ht⟩, ?_⟩
  have w046396 : dist (w231743.w.w551967 w231743.J fun ν => X (.inl ν)) (w538969 R X) ≤
      w231743.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (w231743.w.w551967 w231743.J fun ν => X (.inl ν)) (w538969 R X)
        ≤ ∑ ν : Fin w231743.N, dist (w231743.w.w713064 (w231743.J ν) (X (.inl ν)))
            (R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inl ν))) w231743.q (X (.inl ν))) :=
          w745168.w377017 _ _ _
      _ ≤ ∑ w275265 : Fin w231743.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => w752278 ν
      _ = w231743.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin w231743.N)) = Real.sqrt w231743.N := by simp
  calc dist y (w538969 R X)
      ≤ dist y (w231743.w.w551967 w231743.J fun ν => X (.inl ν)) + dist (w231743.w.w551967 w231743.J fun ν => X (.inl ν)) (w538969 R X) :=
        dist_triangle _ _ _
    _ ≤ w231743.x ^ (-A) * Real.sqrt w231743.N + w231743.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) w046396
    _ ≤ 2 * w231743.x ^ (-12 : ℝ) * Real.sqrt (w231743.x * w231743.I) := hnum

end w535383

end w920300
