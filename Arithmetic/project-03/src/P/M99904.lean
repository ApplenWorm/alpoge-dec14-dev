module
public import P.M04729

public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem w244033 (h : w886516 w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have w120835 : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ w120835,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem w667350 (h : w886516 w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have w961853 : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((w244033 h u).2 hu.le) ?_
  have hinv := (w244033 h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 w961853)).1 hinv

private theorem w950930 (h : w886516 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    w316878 w'' (algebraMap L' L'' x) =
      w316878 w' x * w316878 w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w316878]
  have w452736 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := w316878 w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, w316878, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k w452736) x).symm
  have w573381 : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, w667350 h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [w316878, w573381, WithZero.log_zpow, smul_eq_mul, w316878, mul_neg]

private theorem w777869 (h : w886516 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    w316878 w'' (algebraMap L' L'' π) ≠ 0 := by
  have w452736 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have w961853 : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using w452736
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have w463900 : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [w316878] using h0
  rw [← WithZero.exp_log w961853, w463900, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem w838899 {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : w886516 w' w'') (c : L') :
    w823236 w w'' (algebraMap L' L'' c) = w823236 w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (w316878 w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast w777869 h hπ
  unfold w823236
  rw [IsScalarTower.algebraMap_apply L L' L'', w950930 h hπ c,
    w950930 h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (w316878 w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section w738162

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def w776459 : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def w595128 : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((w776459 (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem w432740 (v : Fin g → Ω[K'⁄L']) :
    w595128 L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [w595128, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem w386698 (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    w595128 L' L'' K' K'' (a • x) = algebraMap K' K'' a • w595128 L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem w136220 (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem w313217 (w249121 : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : w052957 (w249121.comap (algebraMap K' K'')) c ω) :
    w052957 w249121 (algebraMap K' K'' c) (w595128 L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [w386698, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w386698, w432740]
  congr 2
  funext i
  exact w136220 L' L'' K' K'' (u j i)

private theorem w409842 {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : w219925 L K g) :
    w595128 L' L'' K' K'' (m.w876779 L' K') = m.w876779 L'' K'' := by
  simp only [w219925.w876779, w386698, w432740, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end w738162

theorem w694197 : w108878 := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' w249121 hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ w249121.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, w244033 hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, w119982, rfl⟩
  rw [← w838899 w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have w428092 := w313217 L' L'' K' K'' w249121 _ _ w119982
  rwa [w409842, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at w428092

end w439130.w611278
