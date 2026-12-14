module
public import P.M16056

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module Polynomial IntermediateField

section Algebra
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem v248178 (hK : w030724 F K) {r : K} (hr : Transcendental F r) :
    Algebra.IsAlgebraic F⟮r⟯ K := by
  obtain ⟨⟨t₀, ht₀, hfin⟩, -⟩ := hK
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun _ : Unit => t₀)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.of_finite F⟮t₀⟯ K)
  have h₀ : IsTranscendenceBasis F fun _ : Unit => t₀ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
      ⟨algebraicIndependent_unique_type_iff.2 ht₀, halg⟩
  have h₁ : IsTranscendenceBasis F fun _ : Unit => r :=
    (algebraicIndependent_unique_type_iff.2 hr).isTranscendenceBasis_of_trdeg_le_of_finite
      h₀.cardinalMk_eq_trdeg.symm.le
  have := h₁.isAlgebraic_field
  rwa [Set.range_const] at this

theorem w912874 [CharZero F] (hK : w030724 F K) (D : Derivation F K K)
    {t r : K}
    (ht : D t = 1)
    (hr : Transcendental F r) : D r ≠ 0 := by
  intro w378662
  have halg : Algebra.IsAlgebraic F⟮r⟯ K := v248178 hK hr
  have w579418 : ∀ x ∈ F⟮r⟯, D x = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact w378662
    | algebraMap x => exact D.map_algebraMap x
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  let lin : K →ₗ[F⟮r⟯] K :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        have hc : D (algebraMap F⟮r⟯ K c) = 0 := w579418 _ c.2
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
            RingHom.id_apply,
          Algebra.smul_def] }
  let D' : Derivation F⟮r⟯ K K := Derivation.mk' lin fun a b => D.leibniz a b
  have hD' : ∀ x, D' x = D x := fun _ => rfl
  have hint : IsIntegral F⟮r⟯ t := (halg.isAlgebraic t).isIntegral
  have hp := congrArg D' (minpoly.aeval F⟮r⟯ t)
  rw [Derivation.map_aeval, map_zero, hD', ht, smul_eq_mul, mul_one] at hp
  have hpos := minpoly.natDegree_pos hint
  have w579870 : derivative (minpoly F⟮r⟯ t) ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have hle := minpoly.degree_le_of_ne_zero F⟮r⟯ t w579870 hp
  exact absurd hle (not_le.2 (degree_derivative_lt (minpoly.ne_zero hint)))

theorem v354052.w764477 [CharZero F] (𝓑 : v354052 F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hd := Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set γ := IntermediateField.AdjoinSimple.gen F 𝓑.t
  have w000881 : ∀ p : F[X], aeval 𝓑.t p = algebraMap F⟮𝓑.t⟯ K (aeval γ p) := by
    intro p
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have w592256 : ∀ l, Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) else 0 :=
      by
    intro l
    split_ifs with h
    · rw [h, 𝓑.w692732, ← map_one (algebraMap F⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
        Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · exact 𝓑.w412264 l h
  have key : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map (aeval γ) := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, 𝓑.mul_eq, map_sum]
    simp only [w000881, ← Algebra.smul_def, map_smul, w592256, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.map_apply,
          Matrix.of_apply]
    ring_nf
  intro h0
  apply hd
  rw [Algebra.discr_def, key, Matrix.det_smul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h0,
      map_zero, mul_zero]

end Algebra

end w387988.w897473
