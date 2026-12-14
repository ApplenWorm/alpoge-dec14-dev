import P.M96061

noncomputable section

open MvPolynomial w439130.V.w052580 NumberField

namespace w439130.w733592.w726078

variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] [NumberField F] [Algebra k F] {Y : v827334 k K}
  (Δ : w546665 Y)

theorem w427319 (y : Fin (Y.M + 1) → F) (w : FinitePlace F) (j : Fin Δ.count) (b : Fin (Y.M + 1))
    (l : Fin Δ.size) (hb : ∀ i, w (y i) ≤ w (y b))
    (hl : ∀ l', w (aeval y (Δ.eqn j l')) ≤ w (aeval y (Δ.eqn j l))) :
    (⨆ l', w (aeval y (Δ.eqn j l'))) / (⨆ i, w (y i)) ^ Δ.deg j = w (aeval y (Δ.eqn j l)) / w (y b) ^ Δ.deg j := by
  have : Nonempty (Fin Δ.size) := ⟨l⟩
  have h1 : (⨆ l', w (aeval y (Δ.eqn j l'))) = w (aeval y (Δ.eqn j l)) :=
    le_antisymm (ciSup_le hl)
      (le_ciSup (f := fun l' => w (aeval y (Δ.eqn j l'))) (Set.finite_range _).bddAbove l)
  have h2 : (⨆ i, w (y i)) = w (y b) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun i => w (y i)) (Set.finite_range _).bddAbove b)
  rw [h1, h2]

theorem w343457 (y : Fin (Y.M + 1) → F) (w : FinitePlace F) (j : Fin Δ.count)
    (hnb : ¬ Δ.w388305 y w) (ht : (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1) :
    ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j ≤
      ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
  have hN : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have h : ¬ 1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level := fun h => hnb ⟨j, ht, h⟩
  rw [not_lt, ← le_div_iff₀ (pow_pos hN _), one_div, ← inv_pow] at h
  exact h

theorem w463147 (y : Fin (Y.M + 1) → F) (hy : ∀ i, y i ≠ 0) (hE : ∀ j, ∃ l, aeval y (Δ.eqn j l) ≠ 0) :
    {w : FinitePlace F | Δ.w388305 y w}.Finite := by
  choose e he using hE
  have hS : ((⋃ i, Function.mulSupport fun v : FinitePlace F => v (y i)) ∪
      ⋃ j, Function.mulSupport fun v : FinitePlace F => v (aeval y (Δ.eqn j (e j)))).Finite :=
    (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hy i)).union
      (Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport (he j))
  refine hS.subset fun w hw => ?_
  by_contra w945463
  simp only [Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or, not_exists, not_not] at w945463
  obtain ⟨hyw, w865760⟩ := w945463
  obtain ⟨j, hlt, -⟩ := hw
  have h1 : (⨆ b, w (y b)) = 1 := by simp [hyw]
  rw [h1, one_pow, div_one] at hlt
  have h2 : 1 ≤ ⨆ l, w (aeval y (Δ.eqn j l)) :=
    (w865760 j).symm.le.trans (le_ciSup (f := fun l => w (aeval y (Δ.eqn j l))) (Set.finite_range _).bddAbove (e j))
  exact absurd hlt (not_lt.mpr h2)

end w439130.w733592.w726078
