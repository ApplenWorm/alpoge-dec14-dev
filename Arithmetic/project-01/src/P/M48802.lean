module
public import P.M53424

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w681870 Dual w561494 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def w208750 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def w136300 : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def w941874 : Prop := ∀ [Algebra w687479 ℂ] (s : w267866) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), w040142 s w T) ∧
  ∀ (w : _) (T : J → ℂ), w040142 s w T → AlgebraicIndependent w687479 T ∧ (∀ c, w (algebraMap w687479 ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, w779523 T y → ∃ c, w y = s.v c

def w603376 : Prop := ∀ [Algebra w687479 ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField w687479 ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation w687479 ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation w687479 ℂ ℂ) y,
  w779523 t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField w687479 ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def w727860 : Prop := ∀ [Algebra w687479 ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField w687479 ℂ), AlgebraicIndependent w687479 (Sum.elim u t) →
  ((∀ y ∈ B, w779523 u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent w687479 x →
    (∀ j, w779523 t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent w687479 z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def v619793 {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def w168736 (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def v628191 : Prop := w168736 fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def v891957 : Prop := w168736 fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → v619793 w (algebraMap E N).fieldRange y

def w116516 : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ v619793 w E y

def w048449 (P : ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), w040142 s w T → E = Subfield.closure (Set.range (v929462 K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ v619793 w E y) → P K J w T M

def w046099 : Prop := w048449 fun _ _ _ w T M => ∀ (D : Derivation w687479 ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def w254812 (P : ∀ (K : w186652) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := w048449 fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), v359387 K x → ζ.comp (algebraMap K F) = v929462 K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def w497107 : Prop := w254812 fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, v359387 K T ∧ w549286 (v.comap (algebraMap K F)) v T

def w725435 : Prop := w254812 fun K _ F _ _ g v => ∃ T : Fin g → F, v359387 K T ∧
  w549286 (v.comap (algebraMap K F)) v T ∧ ∀ y, v619793 v (adjoin K (Set.range T)).toSubfield y

def w783048 : Prop := w254812 fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, w605109 K O ∧
  ∀ y ∈ O, v y ≤ 1

def w189488 : Prop := ∀ [Algebra w687479 ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation w687479 ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', v489398 L φ x = v489398 L φ' x' → v080867 φ x χ D = v080867 φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → w620455 L O (v489398 L φ x) →
      w (v080867 φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation w687479 ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (v080867 φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (v080867 φ x χ (E ∘ I))

def w945703 : Prop := ∀ [Algebra w687479 ℂ], w129274 fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap w687479 ℂ).comp a → ∃ b : F →ₐ[w687479] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin w687479 (Set.range χ)

def v306242 : Prop := w079302 fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F)
  (ψ : A.v777681 →+* F), w475692 (algebraMap K w687479) ψ ∧ w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra w687479 ℂ], w306002 A m.coeff fun j => m.coord j

def w376048 : Prop := ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (A : w864268 K) (g : ℕ) φ
  (x : Fin g → A.v777681) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.v566686 (v929462 K)) (χ : Option R → A.v777681 →+* ℂ), v359387 K x → w306002 A φ x →
  AlgebraicIndependent w687479 (Function.uncurry t) → (∀ r, w405265 (P r) (χ r) ∧ ∀ y, w779523 (t r) (χ r y)) →
    ∃ ζ, w405265 (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation w687479 ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      v080867 φ x ζ D = v080867 φ x (χ none) D ∨ v080867 φ x ζ D = -v080867 φ x (χ none) D

def w640836 : Prop := ∀ [Algebra w687479 ℂ] (L : w186652) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → w687479), w836735 L (discr L).natAbs θ θ'

def w910411 : Prop := ∀ [Algebra w687479 ℂ] (L : w186652) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) w687479) (Φ : ι → _), n ≠ 0 → (∀ i, w148481 L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : w186652) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → w687479), L ≤ L' ∧
      (∀ i α, ((Φ i).map (w021680 u₀)).IsRoot α → α ∈ L') ∧
      w836735 L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def w616018 : Prop := ∀ [Algebra w687479 ℂ] (L : w186652) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → w687479) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), w836735 L m θ θ' → AlgebraicIndependent w687479 T →
  (∀ r r', w847327 ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent w687479 fun a : R × I => ∑ j, τ a.1 (algebraMap w687479 ℂ (θ j)) * T (a.2, j)

def w083560 : Prop := ∀ [Algebra w687479 ℂ] (L L' : w186652) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → w687479) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), w148481 L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (w021680 u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → w040142 s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, v929462 L' c ∈ N) →
      w847327 τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def w423198 (P : ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (A : w864268 K) (L : w186652) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), v748001 A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (A : w864268 K) (L : w186652) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : v748001 A L W ι G δ n), P K A L W ι G δ n 𝒞

def w575404 : Prop := w423198 fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, v929462 L c ∈ B) → (∀ b χ, w405265 (𝒞.down b) χ → v801307 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, w405265 a χ → (∀ y, χ y ∈ B) → v801307 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, v801307 𝒞.p B b → v801307 𝒞.p B c → v801307 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent w687479 u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ v456095 𝒞.p 𝒞.f b = u ∧ w405265 (𝒞.down b) χ

def w449797 : Prop := ∀ [Algebra w687479 ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), v834387 p G →
  ∀ z : Option (Fin G) → adjoin w687479 (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent w687479 z

def w911378 : Prop := ∀ [Algebra w687479 ℂ], w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField w687479 ℂ) (w : Valuation ℂ ℝ≥0), w167902 s v T → Countable B →
  (∀ c, w (algebraMap w687479 ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[w687479] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def w612747 : Prop := ∀ [Algebra w687479 ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation w687479 ℂ ℂ), w822559 p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def w060863 (P : ∀ [Algebra w687479 ℂ] (K : w186652) [NumberField K] (A : w864268 K) (L : w186652) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), v748001 A L W ι G δ n → A.v777681 →
      (Fin g → A.v777681) → w267866 → ℝ≥0∞ → Prop) : Prop := w423198 fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.v777681) (F : Type) [Field F] [Algebra w687479 F] (ψ : A.v777681 →+* F) s,
    w475692 (algebraMap K w687479) ψ → v359387 K x → w306002 A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (w922246 s (ψ φ) (ψ ∘ x))

def v732650 : Prop := w060863 fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation w687479 ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent w687479 (v456095 𝒞.p 𝒞.f b) →
  w405265 (𝒞.down b) χ → (∀ c, w (algebraMap w687479 ℂ c) = s.v c) →
  (∀ y, w779523 (v456095 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (v455516 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (v456095 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (v080867 φ x χ (E ∘ I)) : ℝ≥0)

def v633830 : Prop := w060863 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ w170831 K (𝓞 K) (v489398 K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def w934082 : Prop := w079302 fun K _ A m => A.dim = 0 → ∃ ψ : A.v777681 →+* w687479,
  w475692 (algebraMap K w687479) ψ ∧ w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ v798222 (algebraMap K w687479)
    (w170831 K (𝓞 K) (m.w876779 K A.v777681)) (ψ m.coeff) fun j => ψ (m.coord j)

def w746227 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : w219925 L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ w170831 L (𝓞 L) (m.w876779 L K),
    ∀ s : w267866, s.v (n * a c) * w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → w002538 m H →
      H + Real.log n ≤ H' → w249072 m (w170831 L (𝓞 L) (m.w876779 L K)) H'

def w111287 : Prop := ∀ c, w041309 c → w058013 fun g d => g * ((c g d + 7) * c g d)

structure w997902 : Prop extends w872074 where
  w539467 : w603703
  w802620 : w594725
  w674331 : w041556
  w158682 : w953830
  between : v809032
  w537401 : w425368
  w096544 : v922250
  w925483 : w579866
  w366587 : w714406
  w026205 : w654008
  w562150 : w594461
  w997868 : ∃ R C, w131742 R C

structure w836271 : Prop where
  w378300 : w208750
  w758264 : w997902 → w136300
  w534150 : w997902 → w136300 → w941874
  w072832 : w603376
  exchange : w727860
  decomposition : v628191
  inertia : v628191 → v891957
  w087148 : w208750 → v891957 → w116516
  w332850 : w997902 → w941874 → w046099
  w629597 : w997902 → w941874 → w497107
  w446730 : w997902 → w941874 → w497107 → w725435
  w078450 : w997902 → w941874 → w497107 → w725435 → w783048
  w225687 : w189488
  w991886 : w997902 → w945703
  invariant : w997902 → w603376 → w189488 → w945703 → v306242
  w939391 : w997902 → w603376 → w727860 → w376048
  w392178 : w640836
  w145214 : w640836 → w910411
  w404187 : w616018
  w747221 : w941874 → w083560
  w693749 : w997902 → w208750 → w575404
  w461171 : w449797
  w937253 : w997902 → w136300 → w911378
  w813048 : w612747
  tangent : w997902 → w603376 → w727860 → w189488 → w575404 → w449797 → w911378 → w612747 →
    v732650
  w691511 : w997902 → w941874 → w603376 → w116516 → w046099 → w783048 → w189488 → w376048 →
    w910411 → w616018 → w083560 → w575404 → v732650 → v633830
  w486558 : w997902 → w941874 → w783048 → w934082
  w445411 : w997902 → w746227
  w441698 : w997902 → v306242 → v633830 → w934082 → w746227 → w111287

theorem w836271.w305471 (S : w836271) (k : w997902) : w111287 :=
  have extend : w136300 := S.w758264 k
  have w290733 : w941874 := S.w534150 k extend
  have basis : w497107 := S.w629597 k w290733
  have smooth : w783048 := S.w078450 k w290733 basis (S.w446730 k w290733 basis)
  have fields : w575404 := S.w693749 k S.w378300
  S.w441698 k (S.invariant k S.w072832 S.w225687 (S.w991886 k))
    (S.w691511 k w290733 S.w072832 (S.w087148 S.w378300 (S.inertia S.decomposition))
      (S.w332850 k w290733) smooth S.w225687 (S.w939391 k S.w072832 S.exchange)
      (S.w145214 S.w392178) S.w404187 (S.w747221 w290733) fields
      (S.tangent k S.w072832 S.exchange S.w225687 fields S.w461171 (S.w937253 k extend) S.w813048))
    (S.w486558 k w290733 smooth) (S.w445411 k)

end w439130.w611278.v274497
