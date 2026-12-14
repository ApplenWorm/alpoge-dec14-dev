module
public import P.M45195
public import P.M85181

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain w681870 Dual Matrix
open scoped NNReal ENNReal

def w405265 {K Ω : Type} [Field K] [Field Ω] {A : w864268 K} {i : K →+* Ω} (P : A.v566686 i)
    (χ : A.v777681 →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def w984574 {K : Type} [Field K] (A : w864268 K) (n : ℕ) (φ : A.v777681 →ₐ[K] A.v777681) : Prop :=
  ∃ P : A.v566686 (algebraMap K A.v777681), w405265 P (RingHom.id _) ∧ w405265 (n • P) (φ : _ →+* _)

def v489386 {K F : Type} [Field K] [Field F] [Algebra w687479 F] (A : w864268 K) (a : K →+* w687479)
    (ψ : A.v777681 →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra w687479 Φ) (i₁ i₂ μ : F →ₐ[w687479] Φ)
    (P Q : A.v566686 ((algebraMap w687479 Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), w919700 i₁ i₂ ∧ v873174 μ i₂ ∧
    w405265 P ((i₁ : F →+* Φ).comp ψ) ∧ w405265 Q ((i₂ : F →+* Φ).comp ψ) ∧
    w405265 (P + Q) ((μ : F →+* Φ).comp ψ) ∧ w416098 φ x) ∧
  ∃ (ι : F →ₐ[w687479] F) (P : A.v566686 ((algebraMap w687479 F).comp a)), w405265 P ψ ∧
    w405265 (-P) ((ι : F →+* F).comp ψ)

def v819083.w969701 {K F : Type} [Field K] [Field F] [Algebra w687479 F] (G : v819083 F) (A : w864268 K)
    (ψ : A.v777681 →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[w687479] F), w984574 A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id w687479 F)

structure w530379 [Algebra w687479 ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F]
    {g M : ℕ} {A : w864268 K} {a : K →+* w687479} (u : (Fin g → ℂ) →+ A.v566686 ((algebraMap w687479 ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : w935068 g M → E) (ψ : A.v777681 →+* F) (j : F →ₐ[w687479] E) :
    Prop where
  closure : w475692 a ψ
  back : Nonempty (E →ₐ[w687479] F)
  point : ∀ z ev, w078688 τ x z ev → w405265 (u z) (((ev.comp j : F →ₐ[w687479] ℂ) : F →+* ℂ).comp ψ)

def w953830 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : w864268 K) (i : K →+* Ω),
  (∀ χ : A.v777681 →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.v566686 i, w405265 P χ) ∧
  (∀ (P : A.v566686 i) χ, w405265 P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', w405265 P χ' → χ' = χ) ∧
  (∀ P : A.v566686 i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, w405265 P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.w565484 l h) ∧
    ∀ (P : A.v566686 i) χ, w405265 P χ → w405265 (A.w565484 l h P) (l.comp χ)

def w338863 : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def w073935 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K) (𝒩 : w611878 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.v777681, 𝒩.w461946 z = O ∧
    w605109 K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def w731699 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K) (𝒩 : w611878 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → w481522 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.v777681)
    (m : ℕ) (φ : A.v777681 →ₐ[K] A.v777681), 0 < m ∧ 𝒩.w461946 z = O ∧ w605109 K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ w984574 A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def w922753 : Prop := w129274 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : w267866) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.w652623 a w → w449565 w O T → v359387 L T →
    (∀ c, v (algebraMap w687479 F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → w399005 s v ∧ w012146 v (ψ ∘ T)

def w911493 : Prop := w129274 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : w267866) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.w652623 a w → w449565 w O T → v359387 L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[w687479] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ w578634 v (ν ^ j) = v ∧
      w399005 s v ∧ w012146 v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def v809032 : Prop := w368175 fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : w864268 K) (a : K →+* w687479) (m : ℕ) u, w089917 A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F) (ψ : A.v777681 →+* F) (j : F →ₐ[w687479] E),
      w530379 (g := g) u τ x ψ j

def w913602 : Prop := ∀ [Algebra w687479 ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w208862 τ →
  w208862 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def w230455 : Prop := w368175 fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra w687479 Φ)
  (i₁ i₂ : E →ₐ[w687479] Φ) (φ : Φ) (x : Fin (g + g) → Φ), w919700 i₁ i₂ ∧ w416098 φ x

def w425368 : Prop := w368175 fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra w687479 F] (A : w864268 K) (a : K →+* w687479) u (ψ : A.v777681 →+* F) (j : F →ₐ[w687479] E), 0 < g →
    w530379 (a := a) u τ x ψ j → v489386 A a ψ g

def w762181 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra w687479 F] (A : w864268 K) (a : K →+* w687479)
  (ψ : A.v777681 →+* F) (g : ℕ), w475692 a ψ → v489386 A a ψ g → ∃ G : v819083 F, G.w969701 A ψ

def v922250 : Prop := w990715 fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra w687479 Φ]
  (i₁ i₂ : F →ₐ[w687479] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), v024771 φ x → w919700 i₁ i₂ → w416098 φ' x' →
    G.v935088 φ x

def w079302 (P : ∀ (K : IntermediateField ℚ w687479) [NumberField K] (A : w864268 K),
    w219925 K A.v777681 A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ w687479) [NumberField K] (A : w864268 K) m, m.v703907 → P K A m

def v868193 : Prop := w079302 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F)
  (ψ : A.v777681 →+* F) (G : v819083 F), w475692 (algebraMap K w687479) ψ ∧
    w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.v935088 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.w969701 A ψ

def w786084 : Prop := ∀ (F : Type) [Field F] [Algebra w687479 F] (s : w267866) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, w596148 s v (v489398 w687479 φ x) t → w620455 w687479 {y | v y ≤ 1} (v489398 w687479 φ x) → t ≤ 1) ∧
  (w041200 φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : w267866, s'.v n * w922246 s' φ x ≤ 1)

def v798222 {K F : Type} [Field K] [Field F] [Algebra w687479 F] {g : ℕ} (a : K →+* w687479) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : w267866, s.v (a c) * w922246 s φ x ≤ 1

def w910173 : Prop := w079302 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F)
  (ψ : A.v777681 →+* F), w475692 (algebraMap K w687479) ψ ∧ w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : w611878 A (𝓞 K), w481522 𝒩 ∨ IsProper 𝒩.hom → v798222 (algebraMap K w687479)
      (𝒩.w036980 (m.w876779 K A.v777681)) (ψ m.coeff) fun j => ψ (m.coord j)

def w579866 : Prop := w129274 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : w219925 L K g),
  w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ w170831 L (𝓞 L) (m.w876779 L K), c ≠ 0

def w714406 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : w219925 L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → v798222 a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → w002538 m H →
    w249072 m (𝔞 : Set L) H

def w827710 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)
  (𝔞 : Set L) (H : ℝ), w705884 m → (∃ c ∈ w170831 L (𝓞 L) (m.w876779 L K), c ≠ 0) →
    w170831 L (𝓞 L) (m.w876779 L K) ⊆ 𝔞 → w249072 m 𝔞 H → w002538 m H

end w439130.w611278.w561494
