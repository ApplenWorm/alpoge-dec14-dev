module
public import P.M19450
public import P.M25773
public import P.M38682
public import P.M02327

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial w439130.V.w618655 w842550

theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : w854558 g y a) : w854558 g (y ∘ e) a := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem w322051 {G : ℕ → ℕ} (hT : v483322 G) (hG : w767388 G) (S : w192698) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {w101355 : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.w101886 g₁ w101355 o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {w005195 : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.w778601 g₂ θ (R • w101355) o' w005195 C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (w225853 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, w854558 e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, w854558 e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ w287700 : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), w596923 (G (G e)) w287700 ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (w287700.coeff k) ≠ 0) ∧
      w287700.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact w479419 hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => w446235 eT (hsy q.1 q.2)) (Ψ.η l) (w446235 eT (hη l))
    fun D hD => w664050 S Ψ hR C Γ y w225853 D (fun j l => hD (j, l)) l

theorem w489856 {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : w206673 e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (w712313 : ∀ i, W i ∈ A)
    (w514009 : ∀ i, φ ⟨W i, w712313 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, w854558 e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose w858921 w006302 w816295 w362179 using fun l => w856490 hind (hη l)
  let w709331 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, w712313 t⟩ : A)).toRingHom
  have w574023 : (algebraMap A Ω).comp w709331 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [w709331]) (fun t => by simp [w709331])
  have w207258 : ∀ q, φ (w709331 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp w709331 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [w709331]) (fun t => by simp [w709331, w514009])
    exact RingHom.congr_fun h q
  refine v230108 A φ hunit η (fun l => (w858921 l).map w709331)
    (fun l => by rw [Polynomial.eval₂_map, w574023]; exact w362179 l) fun l => ?_
  have w713276 : w709331 (w858921 l).leadingCoeff ≠ 0 := fun h0 => w816295 l (by
    have h := RingHom.congr_fun w574023 (w858921 l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero w709331 w713276, w207258]
  intro h0
  refine hgen.2 ⟨(w858921 l).leadingCoeff, fun h1 => w816295 l ?_, (w006302 l).2 _, h0⟩
  rw [h1, map_zero]

end w387988.w430892.w736963
