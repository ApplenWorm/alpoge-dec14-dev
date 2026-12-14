import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

theorem w253874 [CharZero F] {G : (w387038 F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : v163401 G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (w387038 L)
  set φ : w387038 F →+* w387038 L := MvPolynomial.map (algebraMap F L)
  have w096076 : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : w387038 F →+* K := (algebraMap (w387038 L) K).comp φ
  have w366857 : Function.Injective ψ := (IsFractionRing.injective (w387038 L) K).comp w096076
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (w366857.comp (MvPolynomial.C_injective _ _))
  have w428092 : G.map ψ = (lift L G).map (algebraMap (w387038 L) K) := by
    rw [lift, Polynomial.map_map]
  have w768943 : Irreducible (G.map ψ) := by
    rw [w428092]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible w768943
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective w366857 G,
      ← Polynomial.natDegree_map_eq_of_injective w366857 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have w795580 : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl w795580)
  have w062960 : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (w387038 F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (w387038 F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (w387038 F)) w062960
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (w387038 F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end w403962.w180618.w683542
