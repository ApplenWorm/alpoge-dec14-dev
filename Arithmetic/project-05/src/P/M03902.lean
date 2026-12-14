module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry

attribute [-instance] w596018.v398430

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w918197 {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma w436815 (Z : TopologicalSpace.Closeds w256029) (w512847 : Z ≠ ⊤) :
    genericPoint w256029 ∉ Z := by
  intro h
  apply w512847
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma w790570 (Z : TopologicalSpace.Closeds w256029)
    (w512847 : Z ≠ ⊤) : ∃ g : Γ(w256029, w702092 0), g ≠ 0 ∧
      ∀ x ∈ w702092 0, x ∈ Z → x ∉ w256029.basicOpen g := by
  have hU : IsAffineOpen (w702092 0) :=
    Proj.isAffineOpen_basicOpen _ _ (w274989 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint w256029 ∈ w702092 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (w702092 0))
    exact (genericPoint_specializes y.1).mem_open (w702092 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ w702092 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx w859824
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set w256029) := by
      change hU.fromSpec _ ∈ (Z : Set w256029)
      rw [hU.fromSpec_primeIdealOf]
      exact w859824
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply w436815 Z w512847
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set w256029) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, w249795, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx w859824 hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ w256029.basicOpen g := by
    change hU.fromSpec _ ∈ w256029.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx w859824 w249795)

private lemma w223469 (e : Γ(w256029, w702092 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : w256029) (hx : x ∈ w702092 0),
      algebraMap _ w256029.functionField
          (w256029.presheaf.germ (w702092 0) x hx (e.symm Polynomial.X)) =
        w793116 (0 + 1) / w793116 0)
    (g : Γ(w256029, w702092 0)) (x : w256029) (hx : x ∈ w702092 0)
    (hxg : x ∉ w256029.basicOpen g) (s : w256029.presheaf.stalk x)
    (hs : algebraMap _ w256029.functionField s = w097255)
    (F : Type) [Field F] [Algebra ℚ F] (ι : w256029.residueField x ≃+* F) :
    Polynomial.aeval (ι ((w256029.residue x).hom s)) (e g) = 0 := by
  have hX : w256029.presheaf.germ (w702092 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (w256029.presheaf.stalk x)
      w256029.functionField
    rw [he x hx, hs]
    simp [w793116]
  let φ : Polynomial ℚ →+* w256029.presheaf.stalk x :=
    (w256029.presheaf.germ (w702092 0) x hx).hom.comp e.symm.toRingHom
  let ψ : w256029.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (w256029.residue x).hom
  have hφ : φ (e g) = w256029.presheaf.germ (w702092 0) x hx g := by
    simp [φ]
  have w247376 : ¬ IsUnit (w256029.presheaf.germ (w702092 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (w256029.presheaf.germ (w702092 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 w247376
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have w000881 : (ψ.comp φ) Polynomial.X = ι ((w256029.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← w000881, ← w918197]
  exact hres

theorem w971202 : w539711 := by
  intro w724196 Z w512847
  obtain ⟨e, he⟩ := w724196 0
  obtain ⟨g, hg0, w455624⟩ := w790570 Z w512847
  have w029106 : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv w029106, ?_⟩
  intro F _ _ P s hs w144009
  let x : w256029 := P.pt
  let s' : w256029.presheaf.stalk x := s
  have hs' : algebraMap _ w256029.functionField s' = w097255 := hs
  have hx : x ∈ w702092 0 := (w484017 x).1.2 ⟨s', hs'⟩
  have w432456 :
      Polynomial.aeval (P.iso ((w481650.X.residue P.pt).hom s)) (e g) = 0 :=
    w223469 e he g x hx (w455624 x hx w144009) s' hs' F P.iso
  simp [w432456]

end w439130.V.w052580
