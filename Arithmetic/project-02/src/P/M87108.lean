import P.M58238
import P.M70414

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open v861911 w919280 MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def v157218 (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, v230335 q f w}

def w464321 (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, v586620 q ∈ U ↔ ∀ᶠ k in 𝒰, v586620 (p k) ∈ U) ∧ ∀ f w, v230335 q f (ℓ w) ↔ ∀ᶠ k in 𝒰, v230335 (p k) f (w k)

def w440010 (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, v230335 p f a → ∃ w, v230335 q f w ∧ W.valuation (w - algebraMap K L a) < 1

def w356741 (Φ : w919280) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (v157218 q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.w978773 (v586620 t)

structure w616494 (Φ : w945100) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  w630204 : w356741 Φ.tow919280 (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  w312409 : ∀ j, w440010 q (W j) (p j)
  mem : ∀ j : Fin n, v586620 (p j.succ) ∈ Set.range Φ.z

def w111223 {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  w486150 N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def w748591 (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  w077896 b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def w578374 (P : ∀ (Φ : w919280) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : w919280) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, v146281 𝒰 e → P Φ 𝒰 e p

def w966701 : Prop := w578374 fun _ 𝒰 _ _ _ _ e p => ∃ q, w464321 𝒰 e p q

def w631880 : Prop := w578374 fun _ 𝒰 _ _ _ _ e p => ∀ p' q, w464321 𝒰 e p q → w464321 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def w557589 : Prop := w578374 fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', v146281 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → w464321 𝒰 e p p' →
    w464321 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def w272108 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), v157218 q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def w489775 : Prop := ∀ (Φ : w919280) (P : Φ.w558414) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → v586620 q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, w868817 t (V := P.V) g (t' g)) ∧ (∀ a, v230335 q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (v157218 q)

def w525926 : Prop := ∀ (Φ : w945100) (χ : Φ.w289150) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), v146281 𝒰 e → (∀ k, w616494 Φ (q k) (W k) (p k) ∧
    w111223 (W k) N (z k) (G k) (a k) ∧ v586620 (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), w616494 Φ q' W' p' ∧
        w111223 W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          w464321 𝒰 e (fun k => p k 0) (p' 0)

def w705362 (P : ∀ (Φ : w945100) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : w945100) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), w616494 Φ q W p → P Φ q W p

def w767097 : Prop := w705362 fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    w616494 Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def w099646 : Prop := ∀ (Φ : w919280) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), w356741 Φ t q →
    ∃ (φ : Φ.w233111 K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def w027439 : Prop := w451858 fun {Φ E} _ _ φ => w356741 Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.v294081 => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.v294081,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.v294081) W, w440010 φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = w461946 x.v903378

def v743419 : Prop := ∀ (F : Type) [Field F] (C C' : w285463 F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.v294081) (x' : C'.v294081),
    (∀ g, e g ∈ w461946 x.v903378 ↔ g ∈ w461946 x'.v903378) → x.1 ≫ f.hom = x'.1

def w669541 : Prop := w705362 fun Φ {n K _} _ _ _ _ W _ => Φ.w606679 n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, w616494 Φ q W p ∧ p 0 = x}.Finite

def w705349 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def w208750 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → w486150 N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def w185380 (Φ : w945100) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.w606679 n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, w111223 W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ v157218 x, IsAlgebraic k α

def w921787 : Prop := w705362 fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → w185380 Φ W (p 0)

def w599395 : Prop := w705362 fun Φ _ _ _ _ _ _ _ W p => w185380 Φ W (p 0)

def w153460 (Φ : w945100) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.w606679 n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, w616494 Φ q W p →
    w111223 W N z G a → v586620 q ∈ U → v230335 (p 0) f α →
      logHeight₁ α ≤ c * (w338772 G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def w294573 : Prop := ∀ (Φ : w945100) (χ : Φ.w289150) (u : χ.B), w153460 Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def w431197 : Prop := ∀ Φ : w945100, w153460 Φ ⊤

def w926301 (Φ : w945100) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.w233111 E), φ.C.v294081 → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.w233111 E) (x : φ.C.v294081) (y : Fin n → φ.C.v294081) H,
  Function.Injective y → φ.i x.v903378 ∉ Set.range Φ.z → (∀ j, φ.i (y j).v903378 ∈ Set.range Φ.z) → 0 ≤ H →
    w474908 (insert x (Set.range y)) N H → P φ x H

def w064392 : Prop := ∀ (Φ : w945100) (n N : ℕ) (f : Φ.K), Φ.w606679 n → ∃ c : ℕ,
  w926301 Φ n N fun {E} _ _ φ x H => ∀ α, v230335 (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def v834856 : Prop := w796870 fun {A B} _ _ _ δ => w251316 δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def w088648 : Prop := ∀ Φ : w945100, w538774 Φ.f ∧ w538774 Φ.v222264 ∧
  ∀ y, Φ.f y ∈ w461946 y ∧ (w784698 y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def w039580 : Prop := ∀ (Φ : w945100) (χ : Φ.w289150) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  w784698 y (χ.ι a / Φ.f y) → w784698 y (χ.ι (χ.δ a))

def v687446 : Prop := ∀ Φ : w945100, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.w689945) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, w784698 z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, w784698 z ((P j).ι (a j))) ∨ ∀ z ∈ U j, w784698 z ((P j).ι ((P j).δ (a j))))

def v530871 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → w538774 c → w538774 f →
  (∀ z ∈ U, s / c z ∈ w461946 z ∧ (w784698 z (s / c z) → g / f z ∈ w461946 z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ w461946 z

def w900621 : Prop := ∀ (Φ : w919280) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), w538774 c → w538774 f →
  w440953 Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, w784698 z (η i / c z ^ m) ∧ w784698 z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ w461946 z ∧ η i / c z ^ m * (f (y i) / f z) ∈ w461946 z

def w390740 : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), w403514 fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, w147810 τ M H z) → (∀ χ : v106995 K σ, ∃ z ∈ Z, w748591 {x | ‖χ.1 x‖ ≤ N} m s z) →
      w588337 σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def w882203 : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def w577000 {E : Type} [Field E] [NumberField E] {C : w285463 E} (x : C.v294081) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), w992691 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, w884518 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, w147810 τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, w862952 β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, w862952 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, w748591 (β' N) m y.1 z

def w826127 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : w285463 E) (x : C.v294081) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  w577000 x T a b m k M N H → w043323 x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def w592288 (Φ : w919280) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.w233111 E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.w232148 (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, w868817 φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, w147810 τ M H z) ∧ ∀ β (η : Φ.K) η', w862952 β →
        v702672 φ.q (β N) U (S η) → v230335 φ.q (η / Φ.c (v586620 φ.q) ^ m) η' →
          ∃ z ∈ Z, w748591 (β (N * N')) m (η' * κ ^ m) z

def w293312 : Prop := ∀ (Φ : w919280) (P : Φ.w689945) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  w592288 Φ U (fun η => insert (η / P.e ^ m) P.w918602) (V := P.V) P.g m

def w435051 : Prop := ∀ (Φ : w919280) (P : Φ.w689945) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, w784698 z (P.ι (P.δ a))) →
    w592288 Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def w675570 : Prop := ∀ Φ : w945100, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.w689945), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, w592288 Φ.tow919280 (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.v222264 z ^ m * Φ.f z) ∈ w461946 z → S η ⊆ w461946 z

def w942018 : Prop := ∀ (Φ : w945100) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  w440953 Φ.π Φ.v222264 → Φ.w606679 n → v381033 Φ.v222264 s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    w926301 Φ n N₀ fun {E} _ _ φ x H => ∀ a b, v720516 (x.1 ≫ φ.i) s a → v720516 (x.1 ≫ φ.i) r b →
      w577000 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end w439130.w285463.v296206
