import P.M28454
import P.M40118

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def w569116.v688623 (C : w569116 R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def w569116.w864198 (C : w569116 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : w569116 R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) ∧ C'.v225906 ∧ C'.w658876 = S ∧
    ∃ Φ, C.v463352 C' 1 Φ ∧ Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1

def w569116.w869807 (C : w569116 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : w569116 R g) : Prop :=
  C.w864198 S b C' ∧ C'.v645707 ∧ IsUnit C'.v511422

def w569116.v294300 (C : w569116 R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def w569116.w220208 (C : w569116 R g) {ι : Type} (C' : ι → w569116 R g) : Prop := (∀ a, ∃ b, C.w869807 (C' a).w658876 b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : w569116 L g), (C.map ρ).w869807 S b D → ∃ a, D = (C' a).map ρ

def w569116.w184541 (C : w569116 R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def w753846 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g), 0 < g → IsUnit (small g : R) → C.v225906 →
  (∀ S b C', C.w864198 S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.w864198 S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).w864198 S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.v225906 → C.v463352 C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.w864198 C'.w658876 b C' ∧
    Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1

def w253448 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.v225906 → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).w869807 S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def v184042 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.v225906 → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) → ∃ C', C.w864198 C.w658876 b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.v294300 h - C.v294300 h) - ∑ h', b h' * C.v137121 C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def v722125 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : w569116 R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.v225906 → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.w869807 S b C' → C.w869807 S b' C'' → b = b'

def v092584 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g), 0 < g → IsUnit (small g : R) → C.v225906 →
  C.v307400 → IsUnit C.v511422 ∧ (∃ b C', C.w869807 C.w658876 b C' ∧ C'.v307400) ∧
    ∀ C' Φ, C.v645707 → C'.v225906 → C'.v645707 → C'.w658876 = C.w658876 → C.v463352 C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def w032881 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : w569116 K g) (μ : Kˣ), C.v225906 →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.v463352 C' μ Φ → C.v463352 C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, w575226 μ Φ → ∃ C' : w569116 K g, C'.v225906 ∧ C'.v307400 ∧ C.v463352 C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, w575226 μ Φ ∧ ∀ f, ι f = Φ f.1

def v758221 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : w569116 O g), 0 < g → IsUnit (small g : O) → C.v225906 → (C.map (residue O)).v307400 → ∃ b C', C.w869807 C.w658876 b C'

def w428741 : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def w993431 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : w569116 R g), 0 < g → IsUnit (small g : R) → C.v225906 → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → w569116 R' g), (C.map (algebraMap R R')).w220208 C'

def v741728 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def v827334 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : w569116 K g), 0 < g → C.v225906 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, w371391 j y ∧ v804745 (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), v804745 (algebraMap O K).range (a • C.f h)) →
    ∃ D : w569116 O g, D.v225906 ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).v307400

def w557413 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : w569116 K g) (C' : ι → w569116 K g) (D : w569116 O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.v225906 → C.w220208 C' → D.v225906 → C.v463352 (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : w569116 O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.v225906 ∧ (C' a).w644832 μ (D'.map (algebraMap O K)) ∧
      D.v463352 D' 1 Ψ ∧ (D'.map (residue O)).v307400

def w498032 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : w569116 O g), 0 < g → IsUnit (small g : O) →
  D.v225906 → (D.map (residue O)).w839332 → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), w575226 1 Ψ ∧
    v524605 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def w760012 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : w569116 K g) (C' : ι → w569116 K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.v225906 →
  C.w220208 C' → (∃ a, ∀ p ∈ w767092 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ w767092 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : w569116 O g), D.v225906 ∧ (C' a).w644832 μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).w839332

def w304816 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : w569116 K g), 0 < g → C.v225906 →
  (C.w839332 → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.v645707 → (∀ p ∈ w767092 g, C.c p.1 p.2 = 0) → C.w839332) ∧
  (∀ C' μ Φ, C.v463352 C' μ Φ → C.w839332 → C'.w839332) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.w839332 → (C.map ρ).w839332

def w157996 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : w569116 L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.v225906 → 0 < a → 0 < b → a.Coprime b → w371391 a y.1 → w371391 b z.1 →
  w707149 a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def v911848 : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : w569116 L g), C.v225906 →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : w569116 R g), C.v225906 → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def w868897 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : w569116 R g), 0 < g → IsUnit (small g : R) →
  C.v225906 → ∃ (r : ℕ) (δ : Fin r → R), C.w184541 δ

def w880451 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  w742906 g A → ∃ (C : w569116 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.v225906 ∧ C.v307400 ∧ C.v645707 ∧ C.w184541 (fun _ : Unit => 1) ∧
    w575226 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, w060234 g A w.1 →
      ∃ (O : Subring F) (D : w569116 O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.v225906 ∧
        D.w184541 (fun _ : Unit => 1) ∧ C.v463352 (D.map O.subtype) μ Ψ

def w935514 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : w569116 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : w569116 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.v225906 →
  w575226 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.v225906 → (C.map (algebraMap F E)).v463352 D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v ι μ

end w439130.w705092.w541206
