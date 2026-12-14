import P.M63722

set_option autoImplicit false
noncomputable section
namespace w581521.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open w810138.F (w340002 w071643)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

open NumberField
theorem w566179 (O : ValuationSubring ℂ) {x : ℂ} (h : IsIntegral ℤ x) : x ∈ O :=
  (O.valuation_le_one_iff x).1 ((Valuation.integer.integers O.valuation).isIntegral_iff_v_le_one.1 h.tower_top)
theorem w329513 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (f : MvPolynomial κ ℤ) :
    map ρ (map (algebraMap ℤ A) f) = map (algebraMap ℤ B) f :=
  (map_map _ _ _).trans (congrArg (map · f) (RingHom.ext_int _ _))
theorem w770535 : w825476 := fun κ ι _ _ E f h1 h2 => by
  classical
  obtain ⟨x, x1, r1⟩ := v841465 (J := Ideal.span (Set.range fun i => map (algebraMap ℤ ℂ) (f i))) fun z u v =>
    (h2 z u).elim fun i e => e ((eval_map _ _ _).symm.trans (v _ (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 x1
  obtain ⟨B, s, hB⟩ := w398907 (Set.finite_iUnion fun i => (g i).coeffs.finite_toSet)
  obtain ⟨φ, -⟩ := hB 1 one_ne_zero
  choose G hG using fun i => w906576 B (Set.iUnion_subset_iff.1 s i)
  have key : ∀ e ∈ E, ∑ i, aeval e (map (φ : B →+* w340002) (G i)) * aeval e (f i) = 1 := fun e he => by
    have := w847014 B φ (η := e) (G := 1 - ∑ i, G i * map (algebraMap ℤ B) (f i)) (by
      simp only [map_sub, map_one, map_sum, map_mul, hG, w329513]
      exact w428507 κ e _ fun s c => r1 _ (h1 s c e he))
    simp only [map_sub, map_one, map_sum, map_mul, w329513, aeval_map_algebraMap] at this
    exact (sub_eq_zero.1 this).symm
  have : Algebra.IsAlgebraic ℤ w340002 := ⟨fun c => (isAlgebraic_algebraMap_iff (algebraMap w340002 ℂ).injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (w119897 c))⟩
  obtain ⟨N, w314287, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ)
    (Finset.univ.biUnion fun i => (map (φ : B →+* w340002) (G i)).coeffs)
  refine ⟨N.natAbs, Int.natAbs_pos.2 w314287, fun O o e he m => ?_⟩
  have o' : O.valuation (N : ℂ) = 1 := by
    rcases Int.natAbs_eq N with w | w
    · rw [w, Int.cast_natCast, o]
    · rw [w, Int.cast_neg, Valuation.map_neg, Int.cast_natCast, o]
  by_contra! w
  refine (O.valuation.map_sum_lt one_ne_zero fun i _ => ?_).ne ((congrArg _ (key e he)).trans (map_one _))
  rw [map_mul]
  refine mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (eval₂_mem (fun n c => ?_) m))
    (((O.valuation_le_one_iff _).2 (eval₂_mem (fun n _ => intCast_mem O _) m)).lt_of_ne (w i))
  have := (O.valuation_le_one_iff _).2 (w566179 O (map_isIntegral_int (algebraMap w340002 ℂ)
    (hN _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, mem_coeffs_iff.2 ⟨n, c, rfl⟩⟩))))
  rwa [zsmul_eq_mul, map_mul, map_intCast, map_mul, o', one_mul, O.valuation_le_one_iff] at this
theorem w505677 {K : Type} [Field K] [NumberField K] (O : ValuationSubring ℂ) {ι ι' : K →+* ℂ} (n : ι ≠ ι')
    (h : ∀ x : 𝓞 K, O.valuation (ι x - ι' x) < 1) : O.valuation (discr K : ℂ) < 1 := by
  classical
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] ℂ)) := Fintype.card_eq.1 (by
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  let M : Matrix _ _ O := .of fun i j => ⟨e j (RingOfIntegers.basis K i),
    w566179 O (map_isIntegral_int (e j) (RingOfIntegers.isIntegral_coe _))⟩
  have h1 : M.det ∈ IsLocalRing.maximalIdeal O := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    refine Matrix.det_zero_of_column_eq (e.symm.injective.ne (show ι.toRatAlgHom ≠ ι'.toRatAlgHom from fun w =>
      n (RingHom.ext (AlgHom.congr_fun w)))) fun i => Ideal.Quotient.eq.2 ((O.valuation_lt_one_iff _).2 ?_)
    change O.valuation (e (e.symm ι.toRatAlgHom) _ - e (e.symm ι'.toRatAlgHom) _) < 1
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h _
  have h2 : (discr K : ℂ) = O.subtype M.det ^ 2 := by
    rw [← map_intCast (algebraMap ℚ ℂ), coe_discr, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ e,
      RingHom.map_det]
    exact congrArg (fun A => Matrix.det A ^ 2) (Matrix.ext fun i j => congrArg (e j) (integralBasis_apply K i))
  rw [h2, _root_.map_pow]
  exact pow_lt_one₀ zero_le' ((O.valuation_lt_one_iff _).1 h1) two_ne_zero
theorem w050040 : w757445 := fun k _ p O s hp h0 hs ⟨x, x1, w838305⟩ => by_contra fun n => by
  have d := w505677 O (ι := s.toRingHom.comp (algebraMap k ℂ)) (ι' := algebraMap k ℂ)
    (fun w => w838305 (DFunLike.congr_fun w ⟨x, x1⟩)) fun z =>
      have := map_isIntegral_int (algebraMap k ℂ) z.isIntegral_coe
      hs _ this.tower_top.isAlgebraic (w566179 O this)
  obtain ⟨u, v, w⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 n
  have l : ∀ (u : ℤ) (z : ℂ), O.valuation z < 1 → O.valuation (u * z) < 1 := fun u z c =>
    (map_mul _ _ _).trans_lt (mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (intCast_mem O u)) c)
  exact (O.valuation.map_add_lt (l u _ h0) (l v _ d)).ne ((congrArg _ (by exact_mod_cast w)).trans (map_one _))

end w581521.Z.A
