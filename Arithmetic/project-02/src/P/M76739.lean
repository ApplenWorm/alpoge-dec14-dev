import P.M14088

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def v100803 : Prop := w106247 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  w092911 (fun b : w267866 L t => v386819 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : w267866 L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, v386819 b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def v850939 : Prop := w106247 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : w267866 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), w092911 ν U → ∃ (ν' : w267866 L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    w092911 ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ w165908 ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def w370243 : Prop := w106247 fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → w267866 L t → ℝ≥0), (∀ j, v074912 (l j)) →
  w092911 (v930599 l) (⊤ : Submodule Ω (J → Ω)) ∧ w180682 (v930599 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, v463997 fun b => w553964 (l j b)

def w906029 : Prop := w106247 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : w267866 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), w092911 ν U → ∃ (w366876 ν₂ : w267866 L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    w092911 w366876 U₀ ∧ w092911 ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    w180682 w366876 U₀ + w180682 ν₂ U₂ = 2 * w180682 ν U ∧
    (∀ b, ∀ φ ∈ U₀, w366876 b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def v279338 : Prop := w106247 fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  w092911 ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → w267866 L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ w180682 ν U = ∑ i, w180682 (ν' i) (U' i) ∧ ∀ i, w092911 (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def v184584 : Prop := w106247 fun L Ω _ _ _ t => ∀ φ : w267866 L t → ℝ, v114827 φ → 0 < v463997 φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ w553964 (b.1 a) + φ b

def w630451 : Prop := w106247 fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : w267866 L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def w615724 : Prop := w106247 fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    w181039 (fun b : w267866 L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : w267866 L t → Prop, w181039 p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def v678957 : Prop := w429653 fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y), v061018 Λ ν U → 0 < w180682 ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def w353862 : Prop := w429653 fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, w534867 T → ∃ (l : List F) (R : Finset F),
    w345138 Ω l ∧ w534867 R ∧ w694117 L Ω (w709880 K l) (v510590 K T + v510590 K R)

def v265048 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ D : v445937 K, v282432 L Ω K D

def Sub : Prop := w429653 fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), w534867 S ∧ ∀ V γ w,
    w ∈ v509008 V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ v509008 V (γ * v115716 (v510590 K S) V) (G : Set W)

def w436811 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, v155653 L Ω G A w M) ∧ 
    ∀ M w' M', v155653 L Ω G A w M → v155653 L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → w900565 L Ω M M'

def w234578 (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], w078915 σ → Finset W → Basis σ K W → (σ → v445937 K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : w078915 σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → v445937 K), v887503 L Ω o G e M → p W σ o G e M

def v249888 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => w234578 L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ v509008 V 1 (G : Set W) ∧ (∀ j, w790937 o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = v115716 (M i) V) ∧ ∀ g ∈ v509008 V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def w969463 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => w234578 L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, v735472 G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ v115716 (mono M α + D) V

def w725573 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => w234578 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  v887503 L Ω o' G e M' → w694117 L Ω (∑ i, M i) (∑ i, M' i)

def v778745 : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def w099890 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : v445937 K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → v735472 G e m D V φ) → w618655 L Ω (D + (m : ℚ) • R)

def w272108 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : w078915 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, v887503 L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → v735472 G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → v445937 K),
      (∀ i, v155653 L Ω G ⊥ (w i) (N i)) ∧ w618655 L Ω (∑ i, N i + D)

def w930170 : Prop := ∀ ρ : ℕ, (∃ o : w078915 (Fin ρ), ∀ i j, w790937 o i j ↔ i < j) ∧
  ∃ o : w078915 (Fin ρ), ∀ i j, w790937 o i j ↔ j < i

def v748001 : Prop := w429653 fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  w030724 Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def w254611 : Prop := Base → w370243 → v100803
def w145673 : Prop := Base → v100803 → v850939
def w821903 : Prop := Base → w370243
def w174793 : Prop := Base → w906029
def w204326 : Prop := Base → v279338
def w097877 : Prop := Base → v184584
def w834900 : Prop := Base → w630451
def w262485 : Prop := Base → w615724
def w567980 : Prop := Base → v184584 → w630451 → v678957
def w045025 : Prop := w353862
def w881934 : Prop := v265048
def w990386 : Prop := Sub
def w717808 : Prop := Sub → w436811
def w295280 : Prop := v249888
def w326747 : Prop := v249888 → w969463
def w502745 : Prop := v249888 → w725573
def w866391 : Prop := v778745
def w926248 : Prop := w099890
def w525680 : Prop := w436811 → v249888 → w272108
def w911022 : Prop := w930170
def w727392 : Prop := Base → v748001

end w439130.w893729.w657597
