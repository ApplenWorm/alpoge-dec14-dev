import P.M71206

noncomputable section

open MvPolynomial NumberField w341306

namespace w675311

def w677996 (Q : ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (s p m : ℕ) (_ : ι → K)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Fin p → K) (_ : (Fin m → Fin p) → K), Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (s p m : ℕ) (x : ι → K) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K)
    (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
    (∀ O : ValuationSubring K, Over ℚ O →
      w410675 ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ π) →
      Q K ι s p m x ψ τ π

def w434520 : Prop := w677996 fun K _ _ _ _ _ _ m x ψ τ π => ∀ (σ : Type) [Fintype σ] (δ : σ → Derivation ℚ K K),
  ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧ (∀ l, z l ≠ 0) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F]
    [CharZero F] (φ : B →+* F) (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → σ → F) (a), (T : Set K) ⊆ B →
    (∀ u : B, ev u = φ u) → let val := ev (v122109 τ a) * w668941 (ev ∘ π) fun i b => ∑ c, t i c * ev (δ c (τ b))
    let w553964 := fun i l => (∑ c, t i c * ev (δ c (z l))) / ev (z l)
    (∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, v (w553964 i l) ≤ Λ) → ((∀ c : ℚ, v c = |(c : ℝ)|) → v val ≤ M₀ * Λ ^ m) ∧
      (IsNonarchimedean v → v (M₀ * val) ≤ Λ ^ m)) ∧
    (IsNonarchimedean v → v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) →
      (∀ i l, v (ev (z l)) = 1 → v (w553964 i l) ≤ 1) → v val ≤ 1)

def w654715 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (x : ι → K) (T : Finset K),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ (u : MvPolynomial ι ℚ) (B : Subalgebra ℚ K) (c : ℕ), aeval x u ≠ 0 ∧
    (T : Set K) ⊆ B ∧ (∀ i, x i ∈ B) ∧ (∀ w ∈ B, w ≠ 0 → ∃ u' : MvPolynomial ι ℚ, aeval x u' ≠ 0 ∧ aeval x u' / w ∈ B) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      aeval y u ≠ 0 → ∃ (φ : B →+* F) (ev : K → F), (∀ w : B, ev w = φ w) ∧ ev ∘ x = y ∧
        ∀ w ∈ T, Height.logHeight₁ (ev w) ≤ c * (Module.finrank ℚ F + ∑ i, Height.logHeight₁ (y i))

def w068365 : Prop := w677996 fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r j : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), Module.finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤
          c * (1 + Real.log M + Real.log |(discr F : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (j + 1)

section Defs
variable {s N : ℕ} {K L : Type} [Field K] [Field L]

def w216535 (c : ℕ) (H : ℝ) [NumberField K] (F : w572068 s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, v074912 H ((w547636 g.val (map (algebraMap K L) F)).coeff α)

def w623087 (n a b : ℕ) (O : ValuationSubring L) (D : L) (I : Ideal (v288669 N L)) : Prop :=
  (∃ e γ, w487496 n a b e I γ ∧ (∀ l S α, (γ l S).coeff α ∈ O) ∧ ∀ (L' : Type) [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → w662836 I φ x → (∀ i, x i ∈ O') →
      (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D) ≤ O'.valuation (eval₂ φ x (γ l S))) ∧
  ∀ l : Fin N → L, (∀ i, l i ∈ O) → (∃ i, O.valuation (l i) = 1) → ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ w662836 I φ x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (φ D) ≤ O'.valuation (∑ i, φ (l i) * x i)

def w956267 (M D : ℕ) (g : GL (Fin N) K) : Prop := ∀ O : ValuationSubring K, O.valuation (M : K) = 1 →
  ∀ i j, (D : K) * g.val i j ∈ O ∧ (D : K) * (g⁻¹).val i j ∈ O

end Defs

def w391719 : Prop := ∀ (s N n d a b r : ℕ) (J : ℕ → ℕ), 0 < a → 0 < b → ∃ c : ℕ, ∀ (K : Type) [Field K]
  [NumberField K], Module.finrank ℚ K = r → ∀ (M : ℕ) (F : w572068 s N K), 0 < M → w371974 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w966096 (N - (n + 1)) d O F) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, v074912 (H ^ J c₀) (F.coeff α)) → w216535 c₀ (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c * H) F

def w652263 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : w572068 s N L),
  w279385 n d a b O F → w623087 n a b O 1 (w001567 d F)

def w407628 : Prop := ∀ (N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (D : L) (I : Ideal (v288669 N L))
  (g : GL (Fin N) L), 0 < b → D ∈ O → w887255 n d a b I → w623087 n a b O 1 I → w623087 n a b O D (move g I) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ D ^ (a * (n + 1) + b + 1) * (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def w197087 : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : w572068 s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → w371974 n d a b F → (∀ α, v489348 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, w623087 n a b O (D : L) (w001567 d F)

def w216952 : Prop := ∀ s N n d a b r : ℕ, 0 < b → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (F : w572068 s N K)
  (g : GL (Fin N) K) (H : ℝ), Module.finrank ℚ K ≤ r → 1 ≤ H → w371974 n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w279385 n d a b O F) → (∀ α, v489348 H ((w547636 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ w956267 M D g

def w099156 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r → ∀ D : ℕ, 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
    v489348 (c * D * |(discr K : ℝ)| ^ c) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, v489348 (c * D * |(discr K : ℝ)| ^ c) ((y - D * z : 𝓞 K) : K)

def w878110 : Prop := ∀ N r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (M D : ℕ) (g : GL (Fin N) K), 0 < D → w956267 M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ w956267 (M * t) 1 (g * γ) ∧
      ∀ i j, v489348 (c * ((D : ℝ) * |(discr K : ℝ)|) ^ c) ((D : K) * γ.val i j)

def w172586 : Prop := ∀ s N n d a b c₀ : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (M : ℕ)
  (F : w572068 s N K) (H : ℝ), 0 < M → 1 ≤ H → w371974 n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w279385 n d a b O F) → w216535 c₀ H F →
    ∃ g : GL (Fin N) K, ∀ α, v489348 (c * ((M : ℝ) * |(discr K : ℝ)| * H) ^ c) ((w547636 g.val F).coeff α)

def v900284 : Prop := ∀ s N n d a b r : ℕ, 0 < a → 0 < b → ∃ c₁ : ℕ, ∀ c₀ : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K]
  [NumberField K], Module.finrank ℚ K = r → ∀ (M : ℕ) (F : w572068 s N K) (H : ℝ), 0 < M → 1 ≤ H → w371974 n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w279385 n d a b O F) → w216535 c₀ H F →
    ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c₁ * |(discr K : ℝ)| ^ c₁ ∧ w956267 (M * t) 1 g ∧
      ∀ α, v074912 (c * ((M : ℝ) * |(discr K : ℝ)| * H) ^ c) ((w547636 g.val F).coeff α)

end w675311
