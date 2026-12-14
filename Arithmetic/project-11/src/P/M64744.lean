import P.M02311
import P.M21133
import P.M42711
import P.M89522
import P.M99614
import P.M02640
import P.M79189
import P.M99487
import P.M00168
import P.M73084

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D

private theorem w587752 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : v686540 P n Λ) (hΛ : Λ ≤ Λ') : v686540 P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem w169921 (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have w773225 : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) w773225 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have w143865 : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have w502370 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have w823810 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have w089285 : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [w089285]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have w099661 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem w859292 (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have w681963 : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) w681963
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem w356672 (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w158926 {K : Type} [Field K] [NumberField K] : w351061.ht (0 : K) = 0 := by
  simp [w351061.ht, Height.logHeight₁_zero]

theorem w761325 (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : w650212 (MvPolynomial.map i G))
    (hH : ∀ m, w351061.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (w115161 : ∀ w097175, Real.log (max 1 (house ((G₀.coeff w097175 : 𝓞 K) : K))) ≤ L) :
    ∃ (M : v827334 K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra w340002 Ω)
        (C : w569116 Ω)
      (y : Ω) (g : ℕ), M.w597018 i C y ∧ C.w166974 ∧ 2 ≤ g ∧ w541206 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, v080867 (RingHom.id K) t₀ y₀ M.g = 0 ∧ w351061.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + w351061.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, w675291⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with w388461
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with w517647
  have w839783 : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [w517647, w388461, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have w857105 : Irreducible F := by
    rw [w839783]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have w993891 : MvPolynomial.aeval ![x, y] F = 0 := by rw [w839783, map_mul, hxy, mul_zero]
  have w534596 : w650212 (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨w857105, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, w993891, hg2, w675291⟩
  have w128625 : 0 < (w691968 G₀).natDegree := by
    have h := w207169 w534596
    rwa [w397228, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have w726112 : (w691968 F).natDegree = (w691968 G₀).natDegree := by
    rw [w517647, w397228, natDegree_map_eq_of_injective hfK]
  have w522544 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have w168020 : (w691968 G₀).natDegree ≤ δ := (w593219 G₀).trans w522544
  have hδ1 : 1 ≤ δ := w128625.trans_le w168020
  have w152520 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, w158926] at h
  obtain ⟨e, he, hlead, hsep⟩ := w100985 G₀ i δ w522544 w857105 w128625
  obtain ⟨C, w039145, w713593⟩ := w973904 F x y (e : w340002) hx hgen w993891 w857105
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap w340002 Ω) e]
    exact isAlgebraic_algebraMap _
  have w306590 : C.t = (x - (e : Ω))⁻¹ := by rw [w039145, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [w306590]; exact mul_inv_cancel₀ hxe
  set g := w080843 δ (e : 𝓞 K) G₀ with w799495
  have w295639 : g.Monic := w694953 δ _ G₀
  have w469849 : g.natDegree = (w691968 G₀).natDegree := w963946 δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := w240395 _ w522544
  have hsize := w903850 G₀ w522544 hL w115161 he
  set w226986 : K →+* Ω := (algebraMap w340002 Ω).comp i with hφ
  have w262404 : (w691968 G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt w128625)
  have w269405 : (w691968 G₀).leadingCoeff.eval₂ (w226986.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((w691968 G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have w489580 : (w691968 G₀).leadingCoeff.eval₂ (w226986.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [w269405]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr w262404, h⟩
  set a : Ω := (w691968 G₀).leadingCoeff.eval₂ (w226986.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with w692773
  have ha0 : a ≠ 0 := mul_ne_zero w489580 (pow_ne_zero _ (by rw [w306590]; exact inv_ne_zero hxe))
  have hax : a ∈ w340002⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [w269405]; exact algebra_adjoin_le_adjoin w340002 {x} (aeval_mem_adjoin_singleton w340002 x)
    · rw [w306590]; exact inv_mem (sub_mem (mem_adjoin_simple_self w340002 x)
          (IntermediateField.natCast_mem _ e))
  have w000881 : MvPolynomial.eval₂ (w226986.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (w226986.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, w517647, MvPolynomial.eval₂_map]; rfl
    rw [← h, w993891]
  have w107972 : v080867 w226986 C.t (a * y) g = 0 := by
    rw [w385213 w226986 G₀ w522544 w128625 e x y C.t htx, w000881, mul_zero]
  have hadj : w340002⟮C.t, a * y⟯ = ⊤ := by
    have h := w055421 x y a (e : w340002) hgen ha0 hax
    rwa [← w039145] at h
  have w592256 : Function.Injective (aeval C.t : w340002[X] →ₐ[w340002] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (w226986.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [w388461, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact w107972
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.v838020 := by
    rw [natDegree_map_eq_of_injective hfK, w469849, w713593, w726112]
  have w406520 := w672083 C (g.map (mapRingHom f)) (w295639.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at w406520
  obtain ⟨w453616, w099661, h1, h2, h3⟩ := w169921 δ hδ1 L hL
  obtain ⟨B, Δ, w358853, hΔ, w229532, w100447⟩ := w648147 g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) w453616 w295639
    (by rw [w469849]; exact w128625) (by rw [w469849]; exact w168020) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), w592256.comp hfK, w406520⟩
  obtain ⟨R, w314536, w184270, w168236⟩ := w228153 Δ (2 * δ ^ 3) _ w099661 hΔ w100447
  have w168781 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have w945891 : v686540 g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [w469849]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [w469849]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, w295639, by rw [w469849]; exact w168020, hw, w358853, hΔ, w314536, w184270,
    ⟨w945891, w587752 w229532 h2, w587752 w100447 h2, w587752 w168236 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨w107972, hadj, w713593.trans (w726112.trans w469849.symm)⟩,
        ?_, hg2, w675291, ?_⟩
  ·
    intro v w573381
    have hv' : v.1 (x - algebraMap w340002 Ω e) < 1 := by
      rw [w039145, map_inv₀] at w573381; exact (one_lt_inv_iff₀.mp w573381).2
    have w478675 : (w691968 F).leadingCoeff.eval (e : w340002) ≠ 0 := by
      rw [w517647, w397228, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have w839285 : ((w691968 F).map (evalRingHom (e : w340002))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [w517647, w397228, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [w388461]
    have h := w889310 F x y (e : w340002) hgen w993891 w478675 w839285 v hv'
    rw [w039145, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have w167635 := w261920 G δ H hδ hH P hP (w992033 hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : w351061.ht (P 0) ≤ 2 * δ + 2 := by
        have h := w702197 e (0 : K)
        rw [inv_zero, add_zero, w158926, zero_add] at h
        rw [hPe]; linarith [w859292 e δ he]
      exact w167635.trans (w356672 δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (w691968 G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have w215382 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show v080867 (RingHom.id K) _ _ g = 0
        rw [w385213 (RingHom.id K)        G₀ w522544 w128625 e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            w215382, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : w351061.ht (P 0) ≤ w351061.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := w702197 e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [w859292 e δ he]
        have hA : 1 ≤ H + 1 + w351061.ht (P 0 - e)⁻¹ := by linarith [w552000 (P 0 - e)⁻¹]
        calc w351061.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + w351061.ht (P 0)) := w167635
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + w351061.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := w356672 δ hA le_rfl

end w403962.w578840
