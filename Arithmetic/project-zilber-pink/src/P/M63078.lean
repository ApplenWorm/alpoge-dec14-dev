import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.LT
open IsLocalRing Algebra MvPolynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R]

theorem w423649 {S : Type} [CommRing S] [Algebra R S] [FinitePresentation R S] [FormallySmooth R S] (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s, residue R (ψ s) = φ s := by
  have := RingHom.ker_isPrime φ
  obtain ⟨f, hf, n, _, _, ⟨⟨P⟩⟩⟩ := IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := RingHom.ker φ)
  obtain ⟨χ, c⟩ : ∃ χ : Localization.Away f →+* ResidueField R, ∀ s, χ (algebraMap S _ s) = φ s :=
    ⟨IsLocalization.Away.lift f (g := φ.toRingHom) (Ne.isUnit hf), IsLocalization.Away.lift_eq f _⟩
  have l : ∀ r, algebraMap (MvPolynomial (Fin n) R) (Localization.Away f) (C r) = algebraMap S _ (algebraMap R S r) := fun r =>
    (IsScalarTower.algebraMap_apply R _ _ r).symm.trans (IsScalarTower.algebraMap_apply R S _ r)
  choose t ht using fun i => residue_surjective (χ (algebraMap (MvPolynomial (Fin n) R) _ (X i)))
  have k : ∀ a, residue R a = χ P.x → ∀ g : Polynomial (MvPolynomial (Fin n) R),
      residue R (g.eval₂ (eval t) a) = χ (Polynomial.aeval P.x g) := fun a h g => by
    rw [Polynomial.hom_eval₂, h, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact ringHom_ext (fun r => by simp [l, c]) fun i => by simp [ht]
  obtain ⟨a₀, h₀⟩ := residue_surjective (χ P.x)
  obtain ⟨a, a1, a2⟩ := HenselianLocalRing.is_henselian (P.f.map (eval t)) (P.monic_f.map _) a₀ ((residue_eq_zero_iff _).1 (by
    rw [Polynomial.eval_map, k _ h₀, P.hasMap.1, map_zero])) ((residue_ne_zero_iff_isUnit _).1 (by
    rw [Polynomial.derivative_map, Polynomial.eval_map, k _ h₀]; exact ((P.hasMap.isUnit_derivative_f _).map χ).ne_zero))
  replace k := k a ((Ideal.Quotient.eq.2 a2).trans h₀)
  let := (eval t).toAlgebra
  obtain ⟨ψ, e⟩ : ∃ ψ : Localization.Away f →ₐ[MvPolynomial (Fin n) R] R, ψ P.x = a := ⟨(P.lift a ⟨(Polynomial.eval_map _ _).symm.trans
    a1, (residue_ne_zero_iff_isUnit _).1 ((k _).trans_ne (P.hasMap.2.map χ).ne_zero)⟩).comp P.equivRing.toAlgHom,
    by
      rw [AlgHom.comp_apply, show P.equivRing.toAlgHom P.x = _ from P.equivRing_x]; exact StandardEtalePair.lift_X _ _ _⟩
  refine ⟨⟨ψ.toRingHom.comp (algebraMap S _), fun r => (congrArg ψ (l r).symm).trans ((ψ.commutes _).trans (eval_C r))⟩,
    fun s => Eq.trans ?_ (c s)⟩
  obtain ⟨p, m, o⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap S _ s)
  replace k : ∀ g, residue R (ψ (Polynomial.aeval P.x g)) = χ (Polynomial.aeval P.x g) := fun g => by
    rw [← Polynomial.aeval_algHom_apply, e]; exact k g
  refine mul_right_cancel₀ (pow_ne_zero m (P.hasMap.2.map χ).ne_zero) ?_
  rw [← map_pow, ← map_mul, o, ← k, ← o, map_pow, ← k, map_mul, map_mul, map_pow, map_pow]; rfl
theorem w841737 {σ τ : Type} [Finite σ] [Finite τ] (F : τ → MvPolynomial σ R) (h : ∀ (B : Type) [CommRing B] [Algebra R B] (I : Ideal B),
    I ^ 2 = ⊥ → ∀ x : σ → B, (∀ t, aeval x (F t) ∈ I) → ∃ y : σ → B, (∀ s, y s - x s ∈ I) ∧ ∀ t, aeval y (F t) = 0)
    {x : σ → ResidueField R} (e : ∀ t, aeval x (F t) = 0) : ∃ y : σ → R, (∀ s, residue R (y s) = x s) ∧ ∀ t, aeval y (F t) = 0 := by
  have l : ∀ (B : Type) [CommRing B] [Algebra R B] (y : σ → B), (∀ t, aeval y (F t) = 0) ↔
      ∃ g : (MvPolynomial σ R ⧸ Ideal.span (Set.range F)) →ₐ[R] B, ∀ s, g (Ideal.Quotient.mk _ (X s)) = y s := fun B _ _ y =>
    ⟨fun e => ⟨Ideal.Quotient.liftₐ _ (aeval y) fun a m => (Ideal.span_le (I := RingHom.ker (aeval y))).2
      (Set.range_subset_iff.2 e) m, aeval_X y⟩, fun ⟨g, k⟩ t => by
      rw [show aeval y = g.comp (Ideal.Quotient.mkₐ R _) from algHom_ext fun s => by simp [k]]
      exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨t, rfl⟩))).trans (map_zero g)⟩
  have := FinitePresentation.quotient (R := R) (Submodule.fg_span (Set.finite_range F))
  have : FormallySmooth R (MvPolynomial σ R ⧸ Ideal.span (Set.range F)) := .of_comp_surjective fun B _ _ I s g => by
    choose x k using fun s => Ideal.Quotient.mk_surjective (g (Ideal.Quotient.mk _ (X s)))
    obtain ⟨y, a, b⟩ := h B I s x fun t => Ideal.Quotient.eq_zero_iff_mem.1 ((comp_aeval_apply _ (Ideal.Quotient.mkₐ R I) _).trans
      ((l _ _).2 ⟨g, fun s => (k s).symm⟩ t))
    obtain ⟨u, c⟩ := (l B y).1 b
    exact ⟨u, Ideal.Quotient.algHom_ext _ (algHom_ext fun s => (congrArg (Ideal.Quotient.mk I) (c s)).trans
      ((Ideal.Quotient.eq.2 (a s)).trans (k s)))⟩
  obtain ⟨g, k⟩ := (l _ x).1 e
  obtain ⟨ψ, c⟩ := w423649 g
  exact ⟨_, fun s => (c _).trans (k s), (l R _).2 ⟨ψ, fun _ => rfl⟩⟩

end w581521.LT
