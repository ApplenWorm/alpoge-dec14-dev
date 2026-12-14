module
public import P.M45443
public import P.M33533

@[expose] public section

noncomputable section

namespace w439130.w611278

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential w150362

private theorem w404373 (w214339 : w158056) (w719167 : w299788)
    (hLog : w155043) (w163603 : w108878) (w860386 : w265787)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : w935068 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m m₀ : w219925 L (w508860 hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (w401770 : ρ (X (w450659 hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : w929921 hM ρ y m₀ N₁) (w498103 : w035057 hM ρ δ)
    (w365541 : w219925.v489398 m = algebraMap L (w508860 hM ρ) a • w219925.v489398 m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (w508860 hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (w508860 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (w508860 hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (w508860 hM ρ) K')) = ⊤)
    (hw' : w886516 w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.w588572 w w' O).Nonempty ∧ ∀ t ∈ m.w588572 w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : w935068 g M → K' := fun c =>
    algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) with w125413
  have w862720 : IntermediateField.adjoin L' (Set.range r) = ⊤ := w961407 hM ρ htop
  have hr0 : r (w450659 hM) = 1 := by
    simp only [w125413, w027409 hM ρ w401770, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (w508860 hM ρ) K' (m.coord j : w508860 hM ρ) :=
    w158905 (fun j => (m.coord j : w508860 hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', w141433, w302294, w093140, w824370, hx0, hu, w032328⟩ :=
    w719167 L' K' g (w935068 g M) r (w450659 hM) _ w' w862720 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (w508860 hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (w508860 hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (w508860 hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (w508860 hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (w508860 hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (w508860 hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : w886516 w w'' := w387818 hw' w302294
  set u : Fin g → K'' := fun j => w587932 hM ρ (w141433 j.succ) / w587932 hM ρ (w141433 0)
    with w428303
  have hu' : AlgebraicIndependent L'' u := hu
  have w961844 : w587932 hM ρ (w141433 0) ≠ (0 : K'') := hx0
  have w319672 : IntermediateField.adjoin L''
      (Set.range (algebraMap (w508860 hM ρ) K'')) = ⊤ :=
    w974984 (L' := L') (K := w508860 hM ρ) (K' := K') htop w093140
  obtain ⟨hfd, hrank⟩ := w498103 L'' K'' w141433 w319672 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨w249121, w741284, w816780, w715319⟩ := w214339 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, w815067⟩ := w989013 w
  have w033420 : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 w815067
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨w515917, w593048⟩ := w715319 (l : L'') hlq w033420
  have w463900 := hLog L'' K'' g δ l u w'' (l : L'') w249121 hl w033420 hu' hfd hrank w741284 w816780 hlq w033420
    w515917 w593048
  obtain ⟨w128421, hyb, hsup, w593853⟩ := w187880 w y hy
  obtain ⟨B, hB⟩ := w687197 (k := L'') u hu' halg
  have w662278 : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, w173731⟩ : ∃ γ : K'', γ =
      algebraMap (w508860 hM ρ) K'' (m₀.coeff : w508860 hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (w508860 hM ρ) K''
          (m₀.coord j : w508860 hM ρ))) := ⟨_, rfl⟩
  have w685449 : m₀.w876779 L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [w219925.w876779, w837884 B, smul_smul, w173731]
  have hγ : γ ≠ 0 := by
    rw [w173731]
    refine mul_ne_zero ?_ (w818008 B _ (w097525 _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (w508860 hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact w831356 (fun j => (m₀.coord j : w508860 hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field w319672
  have w328282 : m₀.w876779 L'' K'' ≠ 0 := by
    rw [w685449]
    exact smul_ne_zero hγ (w552800 B)
  obtain ⟨Y, w474468⟩ : ∃ Y : K'', Y = algebraMap L K'' (y w128421 ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [w474468]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, w181592⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y w128421 ^ 2) • m₀.w876779 L'' K'') := by
    rw [w662278, w685449, ← w474468, smul_smul, smul_smul, w181592, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' w128421 w141433 β hyb w961844 w328282 hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ w249121 :=
    fun e he => (w816780 e).2 he
  have w204069 : ∀ j, u j ∈ w249121 := by
    intro j
    have h := (w741284 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have w205049 : (N₁ : K'') * β ∈ w249121 := by
    refine w920724 w249121 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨w707046, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (w824370 _ _)
    · show algebraMap L K'' (y c / y w128421) ∈ w249121
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((w244033 hw'' _).2 (w593853 c))
    · refine w920724 w249121 _ ?_ _ (w032328 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact w204069 j
  have w976298 := w860386 g L (w508860 hM ρ) m m₀ a L'' K'' w365541
  have w411879 : ∀ t ∈ m.w588572 w w'' w249121,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, w660186, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := w693630 w249121 u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      w976298 (w474468 ▸ hβ) w205049 w463900 hC hY w660186
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y w128421 ^ 2))) ≤ 1 := by
      refine (w816780 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, w474468,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (w114798 g δ l hl)
    exact w709906 hw'' a (y w128421) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨w108796, w091389⟩ := w163603 g L (w508860 hM ρ) m w _ L' L'' K' K'' w' w'' w249121
    w302294 w816780 w411879
  have w226332 := w635927 w
  have w854262 : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact w226332.1
  have w137789 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 w226332.2
  obtain ⟨w627057, -⟩ := w715319 _ w854262 w137789
  have w473490 : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ w249121.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := w627057 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ w249121
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨w249121.comap (algebraMap K' K''), w108796, w473490, ?_, w091389⟩
  have w288221 : ∀ j, algebraMap (w508860 hM ρ) K' (m.coord j : w508860 hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set w766109 : Fin g → K'ˣ := fun j => Units.mk0 _ (w288221 j)
  obtain ⟨k, hk⟩ := w473490 (algebraMap (w508860 hM ρ) K' (m.coeff : w508860 hM ρ) *
    ∏ j, (w766109 j : K'))
  have w396659 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact w226332.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero w396659),
    ⟨1, fun _ => _, fun _ => w766109, fun _ => hk, ?_⟩, rfl⟩
  rw [w219925.w876779, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (w508860 hM ρ) K'
      (m.coord j : w508860 hM ρ))) = fun j => D L' K' ((w766109 j : K'ˣ) : K') from rfl,
    w335650]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ w396659, one_pow, map_one, one_mul]

theorem w920307 : w928159 := by
  intro w214339 w719167 hLog w163603 w860386 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ w401770 hy ha hN₁ hInt
    w498103 w365541 w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact w404373 w214339 w719167 hLog w163603 w860386 g M hM L y F ρ m m₀ a N₁ δ hN₁ w401770
    hy ha hInt w498103 w365541 w L' K' w' hinj htop hw'

end w439130.w611278
