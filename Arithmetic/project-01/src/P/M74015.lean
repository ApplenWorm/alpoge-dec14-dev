module
public import P.M50242
public import P.M60722
public import P.M18511

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height w681870 Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def w443008 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def w836993 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = w443008 τ fun j => M * n j

def v137121 (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def w101243 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = w443008 τ q ∧ ∀ l, w443008 τ l ∈ Λ → ∃ n : ℤ, v137121 l q = n

abbrev v752461 (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def v760179 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (v752461 g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = w443008 τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra w687479 ℂ]

def w208862 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := w137641 τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, w046480 (algebraMap w687479 ℂ) (w304546 M τ (w443008 τ q)) y

def w492574 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[w687479] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (w304546 M τ z c)) = κ • w304546 M τ w

variable {E : Type} [Field E] [Algebra w687479 E]

def w174664 (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : w935068 g M → E) : Prop :=
  IntermediateField.adjoin w687479 (Set.range x) = ⊤ ∧ x (w450659 hM) = 1 ∧
    ∀ (P : MvPolynomial (w935068 g M) w687479) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ w798904 w687479 (algebraMap w687479 ℂ) τ M)

def w078688 (τ : Matrix (Fin g) (Fin g) ℂ) (x : w935068 g M → E) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ) : Prop :=
  w046480 (ev : E →+* ℂ) (w304546 M τ z) x

structure w666214 (τ : Matrix (Fin g) (Fin g) ℂ) (x : w935068 g M → E) (Θ : w510663 E (v752461 g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, w078688 τ x z ev →
    w078688 τ x (z + w443008 τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : v760179 τ M (w836993 τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, v137121 (fun j => l j) (fun j => n j / M) = k

structure w089917 {K : Type} [Field K] (A : w864268 K) (a : K →+* w687479) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.v566686 ((algebraMap w687479 ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → w836993 τ 1 z
  high : ∀ z, w836993 τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  w727026 : ∀ (σ : ℂ ≃ₐ[w687479] ℂ) h z, ∃ w, A.w565484 (σ : ℂ →+* ℂ) h (u z) = u w ∧ w492574 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def w100694 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, w836993 W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ w101243 τ Λ (z (true, j))

omit [Algebra w687479 ℂ]

def w202907 (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : w935068 g R → L), w046480 i (w667951 R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def w429209 (P : ∀ [Algebra w687479 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra w687479 ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → w208862 τ → P g M hM τ

def w368175 (P : ∀ [Algebra w687479 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra w687479 E], (w935068 g M → E) → Prop) : Prop := w429209 fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra w687479 E] (x : w935068 g M → E), w174664 τ hM x → P g M hM τ E x

def w886378 : Prop := ∀ [Algebra w687479 ℂ] (E : Type) [Field E] [Algebra w687479 E] [Countable E]
  (i : E →ₐ[w687479] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[w687479] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[w687479] ℂ, ∃ σ : ℂ ≃ₐ[w687479] ℂ, ∀ y, σ (i y) = i' y

def w750708 : Prop := w429209 fun _ M _ τ => (∀ z, w304546 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, w304546 M τ z = κ • w304546 M τ w) ↔ w836993 τ M (z - w)) ∧
  (∀ σ z, ∃ w, w492574 τ M σ z w) ∧ DenseRange (w443008 τ) ∧ Function.Injective (w443008 τ) ∧
  ∀ c, Differentiable ℂ (fun z => w304546 M τ z c) ∧ ∃ z, w304546 M τ z c ≠ 0

def w521970 : Prop := w429209 fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → w208862 τ' →
  (∀ z, (∀ j, w836993 τ M (z j)) → w836993 τ' M' (T z)) →
    ∀ σ z w, (∀ j, w492574 τ M σ (z j) (w j)) → w492574 τ' M' σ (T z) (T w)

def w378177 : Prop := w429209 fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra w687479 E) (x : w935068 g M → E), w174664 τ hM x

def w597018 : Prop := w368175 fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[w687479] ℂ, (∀ j, w078688 τ x (z j) (ev j)) ∧
    v754733 (E := fun _ => E) ev

def w189488 : Prop := w368175 fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
  (∀ w521630, w078688 τ x z w521630 → w521630 = ev) ∧
  (∀ σ w, w492574 τ M σ z w ↔ w078688 τ x w ((σ : ℂ →ₐ[w687479] ℂ).comp ev)) ∧
  (∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, w492574 τ M σ z z → σ a = a

def w457048 : Prop := w368175 fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[w687479] E,
  ∀ z ev, w078688 τ x z ev → w078688 τ x (z + w443008 τ q) (ev.comp (t : E →ₐ[w687479] E))

def w957917 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : w935068 g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def w985532 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, w304546 M τ (z + w443008 τ fun j => n' j / M) (w957917 hM n) *
      w304546 M τ z (w957917 hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        w304546 M τ z (w957917 hM (n + n')) *
          w304546 M τ (z + w443008 τ fun j => n' j / M) (w450659 hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = v137121 (fun j => n j / M) (fun j => l j) + k

def w456143 : Prop := w368175 fun g M _ τ E _ _ x =>
  ∃ Θ : w510663 E (v752461 g M), w666214 τ x Θ

def w858526 : Prop := w368175 fun g M _ τ E _ _ x =>
  ∀ Θ : w510663 E (v752461 g M), w666214 τ x Θ → Θ.v480965

def v937299 : Prop := w368175 fun g M _ τ E _ _ x =>
  ∀ Θ : w510663 E (v752461 g M), w666214 τ x Θ → ∃ ν : E →ₐ[w687479] E, ∀ a y, Θ.t a (ν y) = ν y

def w174872 : Prop := w368175 fun g M _ τ E _ _ x => ∀ (Θ : w510663 E (v752461 g M)) Λ G z
  (ev : E →ₐ[w687479] ℂ) (σ : ℂ ≃ₐ[w687479] ℂ) w, w666214 τ x Θ → v760179 τ M Λ G → w078688 τ x z ev →
    w492574 τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def w566291 : Prop := w368175 fun g M _ τ E _ _ x => ∀ (Θ : w510663 E (v752461 g M))
  (Λ : AddSubgroup (Fin g → ℂ)), w666214 τ x Θ → (∀ z ∈ Λ, w836993 τ 1 z) → (∀ z, w836993 τ M z → z ∈ Λ) →
    ∃ G G', Θ.w353623 G G' ∧ v760179 τ M (· ∈ Λ) G ∧ v760179 τ M (w101243 τ Λ) G'

def w072139 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.v777681 ∧ ∀ P : A.v566686 i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.v777681 →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.w565484 σ h P = P ↔ σ.comp ψ = ψ

def w293855 : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra w687479 F] (a : L →+* w687479) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap w687479 F).comp a → IntermediateField.adjoin w687479 (Set.range ψ) = ⊤ → w475692 a ψ

def w262370 : Prop := w368175 fun g M _ τ E _ _ x => ∀ (Θ : w510663 E (v752461 g M)) (K : Type)
  [Field K] [NumberField K] (A : w864268 K) (a : K →+* w687479) (m : ℕ) u G (F : Type) [Field F] [Algebra w687479 F]
  (j : F →ₐ[w687479] E), w666214 τ x Θ → w089917 A a τ m u → m ∣ M → v760179 τ M (· ∈ u.ker) G →
    Θ.w306833 G j → ∃ ψ : A.v777681 →+* F, w475692 a ψ

def w904649 : Prop := w368175 fun g M _ τ E _ _ x => ∀ (Θ : w510663 E (v752461 g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (v752461 g M)) (F : J → IntermediateField w687479 E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra w687479 Ψ] (x' : w935068 g' R → Ψ), w666214 τ x Θ → (∀ j, v760179 τ M (Λ j) (G j)) →
  (∀ j, Θ.w306833 (G j) (F j).val) → Even R → w208862 W → w174664 W hR x' →
  (∀ z, w836993 W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[w687479] Ψ,
    v754733 (E := fun j => F j) i ∧ IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) = ⊤

def w195734 : Prop := w368175 fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* w687479) (y : w935068 g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (ψ : w508860 hM ρ →+* E),
    w046480 ((algebraMap w687479 ℂ).comp a) (w667951 M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    w211016 L ((algebraMap w687479 ℂ).comp a) τ M ∧ w099430 L ((algebraMap w687479 ℂ).comp a) τ M F ρ ∧
    w475692 a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (w944897 hM ρ c) = x c

def w416098 {F : Type} [Field F] [Algebra w687479 F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  v024771 φ₀ x₀ ∧ w041200 φ₀ x₀ ∧ ∀ φ x, (v024771 φ x →
    ∃ c : w687479, v489398 w687479 φ x = v489398 w687479 (algebraMap w687479 F c * φ₀) x₀) ∧ ∀ c : w687479, v359387 w687479 x → φ ≠ 0 →
      v489398 w687479 φ x = v489398 w687479 (algebraMap w687479 F c * φ₀) x₀ →
        ∀ σ : w687479 →+* ℂ, w144350 σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ₀ x₀

def w799186 : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ w368175 fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), w416098 φ₀ x₀

def w832573 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] (a : E →ₐ[w687479] F)
  (j : F →ₐ[w687479] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), w416098 φ₀ x₀ → w416098 (a φ₀) (a ∘ x₀)

def w341153 : Prop := w129274 fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  w416098 φ₀ x₀ → ∃ m : w219925 L K g, m.v703907 ∧ ∀ m' : w219925 L K g,
    m'.v703907 ↔ ∃ a : L, m'.w876779 L K = algebraMap L K a • m.w876779 L K

def w131742 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ w687479) [NumberField K] (A : w864268 K),
    ∃ (_ : Algebra w687479 ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      w208862 τ ∧ w208862 W ∧ w089917 A (algebraMap K w687479) τ m u ∧ w100694 τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.w428201 w) → w202907 W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def v469580 : Prop := ∀ [Algebra w687479 ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : w864268 K) (a : K →+* w687479) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  w208862 τ → w208862 W → w089917 A a τ m u → w100694 τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra w687479 F) (_ : Algebra w687479 Ψ) (ψ : A.v777681 →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : w935068 (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : w687479),
      w475692 a ψ ∧ w416098 φ₀ x₀ ∧ w174664 W hR x' ∧ v024771 φ₁ x₁ ∧ w041200 φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : w267866, s.v c * w922246 s φ₁ x₁ ≤ w922246 s φ₀ x₀ ^ 8) ∧
      ∀ σ : w687479 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ₁ x₁ ≤ w144350 σ φ₀ x₀ ^ 8

def v721114 : Prop := ∀ (K : IntermediateField ℚ w687479) [NumberField K] (A : w864268 K),
  (A.dim = 0 → A.w624199 ∧ Function.Surjective (algebraMap K A.v777681)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.w428201 w

end w439130.w611278.Dual
