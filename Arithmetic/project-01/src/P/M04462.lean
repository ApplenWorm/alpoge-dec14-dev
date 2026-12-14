import P.M04178
import P.M93984
import P.M86236

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306 w341306.w618655 w675311.E w675311.B IntermediateField
open Filter hiding map

namespace w675311.C

section w731238
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def w107962 (k : ℕ) (G : J → v288669 N L) : Prop := (∃ x, w300491 G x) ∧ ∀ a b : v288669 N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, w300491 G x → eval x (a * b) = 0) → (∀ x, w300491 G x → eval x a = 0) ∨ ∀ x, w300491 G x → eval x b = 0

def v569708 (n m e : ℕ) (G : J → v288669 N L) (h : Fin N × (Fin (N - (n + 1)) → J) → v288669 N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : v288669 N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * v015178 G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * v015178 G u.2 κ ^ m

def w721095 (n d m e : ℕ) (G : J → v288669 N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → v288669 N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, w300491 G x → eval x (v569708 n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    w300491 G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def w960028 (Z : Set L) (c e : ℕ) (G : J → v288669 N L) : Prop := (∀ j, w231743 Z e (G j)) ∧ ∀ l, v251885 Z e (w939442 c G) (X l ^ e)

def v382616 {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => w439204 (u.1.elim 1 τ * w668941 π (t ∘ u.2))) fun u => w439204 (Ξ u)

def v665085 (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  w310941 k (fun _ : Unit => (0 : L)) (fun h => v382616 τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    w310941 k y (fun h => Sum.elim (v382616 τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      w407273 ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def w128994 (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    w618655.v810589 E τ ∧ π ≠ 0 ∧ (∀ I, w787591 k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ w787591 k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ w787591 k y (z l) ∧ w618655.v375591 k τ (z l) (v l)) ∧ (∀ h, (∀ u, w787591 k y (Ξ h u)) ∧ ∀ a b, w787591 k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ v665085 k y τ π z Ξ t

def w478210 (n k : ℕ) (G : J → v288669 N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : v288669 (n + 1) L)
  (a : Option (Fin (n + 1)) → v288669 N L) (f : Fin N → v288669 (n + 1) L), χ ≠ 0 ∧ w231743 {s | w618655.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ w231743 {s | w851393 k y s} k (a o)) ∧ (∀ i, w231743 {s | w851393 k y s} k (f i)) ∧
    (∀ x t, w300491 G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, w300491 G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def w575156 (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (v288669 N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : v288669 (n + 1) L), finrank ℚ L' ≤ c ∧ w785506.w199692 (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end w731238

def w954975 (D : w704127) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, w568591 (D.N - (D.n + 1)) D.d e D.G) → w107962 k D.G → w721095 D.n D.d D.a D.e D.G →
  w960028 (w536605 D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, w128994 E k D.y τ ∧ w478210 D.n k D.G D.y τ

def w868397 (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → v288669 N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → v288669 N k) (x : Fin N → R) (y : Fin n → R) D,
    w128340 n d 0 0 G → w029298 G x → w803620.w387038 y D → Q N n d k R J G x D

def w862952 {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → v288669 N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (v015178 G ι' κ) = ρ ι' * aeval x (v015178 G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    w803620.w161820 D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def v100803 : Prop := w868397 fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, w862952 d G x D ρ

def w724312 : Prop := w868397 fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → w721095 n d m e G → GT.w909576 k R

def w474518 : Prop := w868397 fun N n d k R _ _ _ _ _ G x _ => w887255 n d 0 0 (v609327 (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (w939442 (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : v288669 N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def w885549 : Prop := w686899 fun σ m => 0 < m ∧ w868397 fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  w887255 n d 0 0 (v609327 (gen G)) → GT.w909576 k R → ∀ e, (∀ l, X l ^ e ∈ gen (w939442 (N - (n + 1)) G)) → w721095 n d m e G

def w356168 : Prop := w924654 fun _ _ _ _ _ _ G => ∀ c, w802996 c G → ((v609327 (gen G)).IsPrime ↔ ∀ k, w107962 k G)

def w274386 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → w410675 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def w871199 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → w410675 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, w128994 E k y τ

def w276790 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), w128994 E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ w128994 E k y τ

def w414838 : Prop := w686899 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (w553964 : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → v665085 k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * w553964 i l) → 1 ≤ Λ → (∀ i l, w (w553964 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * w668941 π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * w668941 π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (w553964 i l) ≤ 1) → w (o.elim 1 τ * w668941 π v) ≤ 1))

def w487413 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ w686899 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → w128994 (E σ) k y τ → (w932892 M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def w268638 : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → v288669 N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  w029298 G x → Algebra.trdeg (AlgebraicClosure K) R = n → w995979 n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, w478210 n k (w910061 φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def w207179 : Prop := w686899 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → v288669 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → w369230 n d G →
  w478210 n k (w910061 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → w575156 n c (c * B) (v609327 (gen G))

def w217398 : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → v288669 N K),
    (∀ Z, w960028 Z c e G → w960028 (φ '' Z) c e (w910061 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      w960028 Z c e (w910061 φ G) → w206144 c O G) ∧ w686899 fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → v288669 N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (w932892 M fun O => w206144 c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, w960028 (w536605 y) c e' G ∧ w932892 M fun O => ∀ i, y i ∈ O

def w211366 : Prop := w686899 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → v288669 N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → w887255 n d 0 0 (v609327 (gen G)) → w369230 n d G →
  (w932892 M fun O => w206144 (N - (n + 1)) O G) →
    w575156 n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (v609327 (gen G))

def w295982 : Prop := w686899 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (v288669 N K)), N + d ≤ σ → w785506.v407544 n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → v288669 N K), 0 < t ∧ (t : ℝ) ≤ w236842 c (finrank ℚ K) |(discr K : ℝ)| ∧
      v609327 (gen G) = move g I ∧ w887255 n D 0 0 (move g I) ∧ w369230 n D G ∧
        w932892 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => w206144 (N - (n + 1)) O G

def w345449 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := w686899 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def w290130 : Prop := w345449 fun c N n d K _ _ S => ∀ I : Ideal (v288669 N K), w785506.v407544 n d S I →
  w575156 n c (c * w341306.w063834.v966035 S) I

def w339860 : Prop := w345449 fun c N n d K _ _ S => ∃ T : Finset (Ideal (v288669 N K)),
  (T.card : ℝ) ≤ Real.exp (c * w341306.w063834.v966035 S) ∧ ∀ I, w785506.v407544 n d S I →
    ∃ J ∈ T, w785506.v407544 n d S J ∧ w785506.v405209 (AlgebraicClosure K) I J

def w060526 : Prop := w345449 fun c N n d K _ _ S => ∀ (I : Ideal (v288669 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), w785506.v407544 n d S I →
  w785506.w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def w573717 : Prop := w686899 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, w581013 {(M : K)⁻¹} y) → L ∈ T

def w463117 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, w581013 T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, w803620.v021549 K W ∧ w803620.v775441 K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    w827422 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end w675311.C
