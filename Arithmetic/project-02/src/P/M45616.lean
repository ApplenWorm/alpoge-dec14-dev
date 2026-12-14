import P.M19701
import P.M12484
import P.M57909
import P.M56868

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open v024315.v651840 w657597 in
theorem w812641 : w623913 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ w463900
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.w551985 hB
  have hd : w668408 E n d := (hF b₀).adm
  obtain ⟨⟨w308160, -⟩, hH⟩ := o.w574403 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : w267866 L t) (V : ValuationSubring K), w893729.w165908 b.1 V →
      w893729.w165908 b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have w857491 : ∀ V, v115716 ((1 / N : ℚ) • v516306 t K E d) V ^ N = v115716 (v516306 t K E d) V := fun V => by
    rw [← w369150, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, v115716 (v500975 (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := w745978 V (algebraMap F K) d fun i => i.g.2
    rw [h2, w023851.1 (w745041 o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = w592866 d _ →
      v458770 d _ ^ 3 * w731930 t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      v115716 (v516306 t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := w745978 V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := w745978 V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, w911673⟩ := w745978 V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 w911673
    rw [v458770, w731930, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      w972342] at heq
    have w778375 : v115716 (w809109 t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← w369150, w809109, smul_smul, w023851.1 (w745041 o.gen V E.l (fun q => q) w308160 h3.symm), ← w911673, ← w577806,
        ← w369150, ← w247293]
      norm_num
    have n1 := w781220 (v500975 (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have w570428 := w781220 (v892529 K t) V
    rw [top, h2] at n1
    rw [w577806, w911673] at w570428
    refine v336223 three_ne_zero ?_
    rw [v516306, w247293, w962835, top, h2, w930378, ← w023851.1 (w745041 o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, w778375]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : w467740 F ρ →+ w467740 K s := (w618290.w063006 π).toAddMonoidHom.comp (w329046 F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := w048137 (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (w618290.w063006 π) this).trans (w618290.w239569 π e)
  refine ⟨w508209.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (w410163 d).image (π *ᵥ ·), (w648733 d).image T, (w648733 d').image T,
    d.image fun i => algebraMap F K i.φ, hν, w463900, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.w265582.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).w253013 _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.w596062)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).w253013 _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := w211147 (w809109 t K E) V
    have w456038 := key V u x h1 h2
    have w988487 : v893965 (w930378 K d) V (algebraMap F K u) := w745041 o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      w023851.2 (v336223 hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, w176966, inv_pow, w857491]
      exact eq_inv_of_mul_eq_one_right w456038
    · rw [v516306, w247293, w962835, div_mul_eq_mul_div, div_eq_one_iff_eq (w781220 _ _), top] at w456038
      rw [w648733, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, w023851.1 w988487, w023851.1 hθ, w456038]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, w068430]) (fun _ => rfl)
        (fun g => (w618290.w011412 π hκ _).trans (w433610 E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [w448381]; exact Submodule.subset_span (by simpa using hg)) (by rw [w448381, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [v231836, hA]⟩
  · refine w633383 (o.w262378 L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (w592866 d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact w023851.2 (v336223 hN.ne' (by rw [w857491]; simpa using this.symm))

end w439130.w893729.v024315.w386538
