import P.M16881
import P.M47501
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace w341306.w618655

theorem w465675 : w087046 → w711768 → v307400 → w024359 → w441542 → w726491 := by
  classical
  rintro w292559 w582664 ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((w292559 _ _).2 ((w292559 _ _).2 cG ((w292559 (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ v966035 S := w486047.v207317 S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * v966035 S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, w823203, w748634⟩ := w486047.v302180 (fun F => F.IsHomogeneous d ∧ w209013 F)
    (fun F => w486047.v233583 d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (w486047.w361913 n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at w823203
    exact Nat.cast_le.2 w823203
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := w748634 F ⟨h1, h2⟩
  have e1 := w486047.w978367 ((w582664 n K _).2.2.1 _ d (h3.map _)) ((w582664 n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (w582664 n K _).2.1, e1, (w582664 n K _).2.1, (g F).mul_inv, (w582664 n K _).1]
  have w113447 : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), w209013 P →
        w966096 (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v w573381 P hP => by
    obtain ⟨f, hf⟩ := w486047.v075329 _ v w573381
    exact ⟨map f P, by rw [map_map, hf], ((w582664 n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v w573381 => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (w113447 v w573381 F₀ h4) (by
    rw [e2]
    exact w113447 v w573381 F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := w486047.w127460 _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨w486047.v688444 _ _ fun v w573381 => (en v w573381 i j).1, w486047.v688444 _ _ fun v w573381 => (en v w573381 i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((w582664 n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end w341306.w618655
