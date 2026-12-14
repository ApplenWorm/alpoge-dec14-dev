import P.M24443
import P.M82759

noncomputable section

open MvPolynomial Topology w341306 MeasureTheory
open Filter hiding map

namespace w675311

abbrev w340002 : Type := AlgebraicClosure ℚ

section Defs
variable {k E : Type} [Field k] [Field E] [Algebra k E] {p : ℕ}

structure v696127 (τ : Fin p → E) (δ : Fin p → Derivation k E E) : Prop where
  fg : (⊤ : IntermediateField k E).FG
  basis : IsTranscendenceBasis k τ
  dual : ∀ a b, δ a (τ b) = if a = b then 1 else 0

structure w774392 (τ : Fin p → E) (δ : Fin p → Derivation k E E) {m : ℕ} (y : Fin m → E) (A : Subalgebra k E) : Prop where
  gen : A = Algebra.adjoin k (Set.range y)
  w348245 : IsFractionRing A E
  mem : Set.range τ ⊆ Set.range y
  keep : ∀ a, ∀ x ∈ A, δ a x ∈ A

def w868153 {N n a : ℕ} {A : Type} [CommRing A] (γ : w915440 N n a A) (l : Fin N) (S : Fin n → Fin N) : v288669 N A :=
  γ l fun _ => Fin.cons l S

def v703907 {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Derivation k E E) (g : E) : Prop :=
  ∀ O : ValuationSubring E, Over k O →
    ∃ u : ι → E, (∀ i, u i ∈ O) ∧ O.valuation g ≤ O.valuation (Matrix.of fun a b => D a (u b)).det

structure w668039 {N n a r m : ℕ} {J L : Type} [Field L] [Algebra k L] [Algebra E L] (b κ : ℕ) (τ : Fin p → E)
    (y : Fin m → E) (G : J → v288669 N E) (γ : w915440 N n a E) (l : Fin N) (S : Fin n → Fin N) (x : Fin r → Fin N → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  on : ∀ i, w662836 (gen G) (algebraMap E L) (x i) ∧ x i l = 1
  basis : IsTranscendenceBasis E fun q : Fin r × Fin n => x q.1 (S q.2)
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) (fun q => x q.1 (S q.2)) v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, v703907 D (ω * algebraMap E L (v122109 y i) ^ κ)
  int : ∀ (O : ValuationSubring L) (l' : Fin r → Fin N), Over k O → (∀ i, algebraMap E L (y i) ∈ O) →
    (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) → ω ^ a * ∏ i, aeval (x i) (w868153 γ l S) / x i (l' i) ^ b ∈ O

end Defs

def w685459 (Q : ∀ (s N _n _d _a _b p : ℕ) (E : Type) [Field E] [Algebra w340002 E] (_ : Fin p → E)
    (_ : Fin p → Derivation w340002 E E) (_ : w572068 s N E), Prop) : Prop :=
  ∀ (s N n d a b p : ℕ) (E : Type) [Field E] [Algebra w340002 E] (τ : Fin p → E) (δ : Fin p → Derivation w340002 E E)
    (F : w572068 s N E), 0 < a → 0 < b → v696127 τ δ → w371974 n d a b F →
    (∀ (D : Derivation w340002 E E) Y, w814801 D F = w393319 Y F → D = 0) → Q s N n d a b p E τ δ F

def w950587 : Prop := w685459 fun s N n d a b p E _ _ τ δ F => ∀ (m e κ : ℕ) (y : Fin m → E) (A : Subalgebra w340002 E)
  (G₀ : v167553 s N d → v288669 N A) (γ₀ : w915440 N n a A), w774392 τ δ y A → w910061 (A.val : A →+* E) G₀ = w553143 d F →
  w487496 n a b e (gen G₀) γ₀ →
    ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra w340002 L) (_ : Algebra E L) (_ : IsScalarTower w340002 E L) (l : Fin N)
      (S : Fin n → Fin N) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation w340002 L L) (ω : L),
      w668039 b κ τ y (w553143 d F) (fun l S => map (A.val : A →+* E) (γ₀ l S)) l S x D ω

def w062003 : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E)
  (δ : Fin p → Derivation k E E) (T : Set E), v696127 τ δ → T.Finite →
  (∃ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), w774392 τ δ y A ∧ T ⊆ Set.range y) ∧
    ∀ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), w774392 τ δ y A → ∃ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E),
      Δ ≠ 0 ∧ w774392 τ δ (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) A' ∧ T ⊆ A'

def w077298 : Prop := ∀ (N n a b e d : ℕ) (k A L J : Type) [CommRing k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] (φ : A →+* L) (G : J → v288669 N A) (γ : w915440 N n a A) (l : Fin N) (S : Fin n → Fin N) (x : Fin N → L)
  (D : Fin n → Derivation k L L), (∀ j, (G j).IsHomogeneous d) → w487496 n a b e (gen G) γ → w662836 (gen G) φ x →
  x l = 1 → (∀ i c, D i (φ c) = 0) → (∀ i j, D i (x (S j)) = if i = j then 1 else 0) → eval₂ φ x (w868153 γ l S) ≠ 0 ∧
    (∀ D' : Derivation k L L, (∀ c, D' (φ c) = 0) → (∀ j, D' (x (S j)) = 0) → ∀ i, D' (x i) = 0) ∧
    ∀ l' S', x l' ≠ 0 → eval₂ φ ((x l')⁻¹ • x) (w868153 γ l' S') * x l' ^ b =
      eval₂ φ x (w868153 γ l S) * (Matrix.of fun i j => D i (x (S' j) / x l')).det ^ a

def w826678 : Prop := ∀ (N n a b e d : ℕ) (A O J : Type) [CommRing A] [CommRing O] [IsLocalRing O] [Fintype J]
  (φ : A →+* O) (G : J → v288669 N A) (γ : w915440 N n a A) (l : Fin N) (x : Fin N → O), (∀ j, (G j).IsHomogeneous d) →
  w487496 n a b e (gen G) γ → x l = 1 → (∀ j, eval₂ φ x (G j) = 0) →
    ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), IsUnit (eval₂ φ x (w868153 γ l S)) ∧
      IsUnit (eval₂ φ x (v015178 G ι κ)) ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S

def w559781 : Prop := ∀ (k B : Type) [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.Smooth k B],
  IsIntegrallyClosed B

def w568348 : Prop := ∀ (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Field K]
  [Algebra B K] [IsFractionRing B K] (q : K), (∀ O : ValuationSubring K, IsDiscreteValuationRing O →
    (∀ z, z ∈ O ↔ ∃ u v : B, O.valuation (algebraMap B K v) = 1 ∧ z * algebraMap B K v = algebraMap B K u) → q ∈ O) →
      q ∈ (algebraMap B K).range

def w526929 (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (z : Fin N → L) (b : Fin N) :
    Subalgebra E L := Algebra.adjoin E (Set.range fun i => z i / z b)

def w597018 {E L J : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (G : J → v288669 N E) (z : Fin N → L) : Prop :=
  z ≠ 0 ∧ ∀ (f : v288669 N E) (k : ℕ), f.IsHomogeneous k → (v795985 (gen G) f ↔ aeval z f = 0)

def w518864 : Prop := ∀ (N c d : ℕ) (E L J : Type) [Field E] [Field L] [Algebra E L] [Fintype J] (G : J → v288669 N E)
  (z : Fin N → L) (b : Fin N), (∀ j, (G j).IsHomogeneous d) → w802996 c G → w597018 G z → z b ≠ 0 →
    Algebra.Smooth E (w526929 E z b)

def w321855 : Prop := ∀ (N n : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (z : Fin (N + 1) → L),
  Algebra.trdeg E L = n → (∀ b, z b ≠ 0 ∧ IsFractionRing (w526929 E z b) L ∧ Algebra.Smooth E (w526929 E z b)) →
    ∃ (d q : ℕ) (G : Fin q → v288669 (N + 1) E), w128340 n d 0 0 G ∧ w597018 G z

def w412276 : Prop := ∀ (N r : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (x : Fin r → Fin N → L),
  (⊤ : IntermediateField E L).FG → (∀ i, x i ≠ 0) → ∃ (N' : ℕ) (z : Fin (N' + 1) → L), ∀ b, z b ≠ 0 ∧
    IsFractionRing (w526929 E z b) L ∧ Algebra.Smooth E (w526929 E z b) ∧
      ∀ i, ∃ l, x i l ≠ 0 ∧ ∀ j, x i j / x i l ∈ w526929 E z b

def w712523 : Prop := ∀ (N c : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Fintype J] (ι : A →+* E)
  (G : J → v288669 N A) (f : v288669 N A), Function.Injective ι → w802996 c G → v795985 (gen (w910061 ι G)) (map ι f) →
    ∀ (k : Type) [Field k] (φ : A →+* k) x, w662836 (gen G) φ x → eval₂ φ x f = 0

structure w554150 {σ : v088177} {k E L J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] {a p : ℕ}
    (b : ℕ) (G' : J' → v288669 σ.N' E) (P : w689945 σ E) (γ : w915440 σ.N σ.n a E) (l : Fin σ.N) (S : Fin σ.n → Fin σ.N)
    (x : Fin σ.r → Fin σ.N → L) (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) :
    Prop where
  w002935 : w128340 (σ.r * σ.n) σ.d' 0 0 G'
  w630204 : w597018 G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, w662836 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, aeval z (P.h β) ≠ 0 ∧ (∀ i, P.v749107 (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.v749107 (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω ∧
    (aeval z (P.u β) / aeval z (P.h β)) ^ a * ∏ i, aeval (P.v749107 (algebraMap E L) β z i) (w868153 γ (σ.l β i) (σ.S β i)) =
      ω ^ a * ∏ i, aeval (x i) (w868153 γ l S) / x i (σ.l β i) ^ b

def w300716 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (N n _d a _b r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : J → v288669 N E) (_ : w915440 N n a E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin r → Fin N → L) (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (N n d a b e r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E)
    (y : Fin m → E) (A : Subalgebra k E) (G : J → v288669 N E) (G₀ : J → v288669 N A) (γ : w915440 N n a E) (γ₀ : w915440 N n a A) l S
    (x : Fin r → Fin N → L) D ω, 0 < a → v696127 τ δ → w774392 τ δ y A → w910061 (A.val : A →+* E) G₀ = G →
    (∀ l S, map (A.val : A →+* E) (γ₀ l S) = γ l S) → (∀ j, (G j).IsHomogeneous d) → w487496 n a b e (gen G₀) γ₀ →
    w668039 b κ τ y G γ l S x D ω → Q k E L J N n d a b r m p κ τ y G γ l S x D ω

def w674121 : Prop := w300716 fun _ E L _ _ _ _ _ _ _ _ N n d _ b r _ _ _ _ _ _ γ l₀ S₀ x D ω =>
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → v288669 N' E) (P : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), w554150 b G' P γ l₀ S₀ x D ω z

def w755918 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : v088177) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → v288669 σ.N A) (_ : J' → v288669 σ.N' A) (_ : w689945 σ A), Prop) : Prop :=
  w300716 fun k E L J _ _ _ _ _ _ _ N n d _ b r m p κ τ y G γ l₀ S₀ x D ω =>
    ∀ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → v288669 N' E) (P : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
      (z : Fin N' → L), w554150 b G' P γ l₀ S₀ x D ω z → ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E)
      (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → v288669 N A) (w315772 : Fin q' → v288669 N' A)
      (P₁ : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) → (∀ i, (y₁ i : E) = y i) →
      w910061 (A.val : A →+* E) G₁ = G → w910061 (A.val : A →+* E) w315772 = G' → P₁.w910061 (A.val : A →+* E) = P →
        Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ w315772 P₁

section Props
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : v088177} {m p : ℕ}

def w376285 (G' : J' → v288669 σ.N' A) (P : w689945 σ A) : Prop := ∀ φ : A →ₐ[k] ℂ, ∃ x β w, w662836 (gen G') (φ : A →+* ℂ) x ∧
  (∀ a, w a ∈ v466447 (gen G') (φ : A →+* ℂ) x) ∧ P.v489398 (φ : A →+* ℂ) β x w ≠ 0

def w834019 (y : Fin m → A) (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) : Prop := ∃ (B : ℝ) (c : ℕ),
  ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∀ x, w662836 (gen G') (φ : A →+* ℂ) x → ∀ β,
    eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0 → ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
      (∀ i, (∀ a, w i a ∈ v466447 (gen G) (φ : A →+* ℂ) (P.v749107 (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
        ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.v749107 (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)) →
      ‖eval₂ (φ : A →+* ℂ) x (P.u β) / eval₂ (φ : A →+* ℂ) x (P.h β) *
        ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ B * R ^ c

variable {k} in
def w166675 (τ : Fin p → A) (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) : Prop :=
  IsOpen U ∧ (∀ a, AnalyticOnNhd ℂ (fun w => Φ w a) U) ∧ ∀ w ∈ U, ∀ i, Φ w (τ i) = w i

def w214270 (κ : ℕ) (τ : Fin p → A) (y : Fin m → A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) : Prop := ∃ B : NNReal,
  ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
    (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q), w166675 τ U Φ →
    (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧
      eval₂ (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ≠ 0 ∧ (∀ᶠ z' in 𝓝 z, w662836 (gen G') (Φ z'.1 : A →+* ℂ) (x i z')) ∧
      ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) →
    ∑' i, ∫⁻ z in D i, ‖P.v489398 (Φ z.1 : A →+* ℂ) (β i) (x i z) fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + ∑ j, ‖Φ z.1 (y j)‖ ^ 2) ^ κ) ≤ B

end Props

def w838378 : Prop := w755918 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P => w128340 (σ.r * σ.n) σ.d' 0 0 G' ∧ w039318 G G' P

def w646016 : Prop := w755918 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P => w376285 k G' P

def w426383 : Prop := w755918 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P => w834019 k y G G' P

def w855431 : Prop := w755918 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P => w214270 k κ τ y G' P

def w262670 : Prop := ∀ (k L ι : Type) [Field k] [Field L] [Algebra k L] [Fintype ι] (S : Finset L) (T : ι → Finset L),
  (∀ O : ValuationSubring L, Over k O → (S : Set L) ⊆ O → ∃ i, (T i : Set L) ⊆ O) →
  ∃ (c : Finset k) (e : ℕ) (h : Finset L), ∀ (B : Subalgebra k L) (K : Type) [Field K] (φ : B →+* K)
    (v : AbsoluteValue K ℝ) (R : ℝ), (h : Set L) ⊆ B → 1 ≤ R → (∀ x ∈ c, v (φ (algebraMap k B x)) ≤ R) →
    (∀ x : B, (x : L) ∈ S → v (φ x) ≤ R) → (∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ e * R ^ e) ∧
      (IsNonarchimedean v → ∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ R ^ e)

def w271827 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ → Set (ι → ℂ)) (u : ℕ → (ι → ℂ) → ι → ℂ)
  (V : Set (ι → ℂ)) (m : ℕ), (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, AnalyticAt ℂ (u i) z ∧ u i z ∈ V) →
  (∀ w, {q : ℕ × (ι → ℂ) | q.2 ∈ D q.1 ∧ u q.1 q.2 = w}.encard ≤ m) →
    ∑' i, ∫⁻ z in D i, ‖(Matrix.of fun a b => fderiv ℂ (u i) z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ m * volume V

def w418408 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : (ι → ℂ) → ι → ℂ) (Δ : MvPolynomial ι ℂ), Δ ≠ 0 →
  volume {z | AnalyticAt ℂ u z ∧ (Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det ≠ 0 ∧ eval (u z) Δ = 0} = 0

def w066599 : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → v703907 D (g : L) →
  g ≠ 0 → ∃ (Δ : MvPolynomial ι k) (q m : ℕ) (u : Fin q → ι → B) (a : Fin q → B) (R : ℝ), Δ ≠ 0 ∧
    (∀ h (w : ι → ℂ), {φ : B →ₐ[k] ℂ | φ (aeval z Δ) ≠ 0 ∧ ∀ i, φ (u h i) / φ (aeval z Δ) = w i}.encard ≤ m) ∧
    ∀ φ : B →ₐ[k] ℂ, φ (aeval z Δ) ≠ 0 →
      (∃ h, ‖φ (a h) / φ (aeval z Δ)‖ ≤ R ∧ ∀ i, ‖φ (u h i) / φ (aeval z Δ)‖ ≤ R) ∧
      ∀ (h) (v : ι → B →ₗ[k] ℂ), (∀ i x x', v i (x * x') = φ x * v i x' + φ x' * v i x) →
        φ g * (Matrix.of fun i j => v i (z j)).det = φ (a h) / φ (aeval z Δ) * (Matrix.of fun i j =>
          (v i (u h j) * φ (aeval z Δ) - φ (u h j) * v i (aeval z Δ)) / φ (aeval z Δ) ^ 2).det

def w963489 : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → v703907 D (g : L) →
  ∃ C : NNReal, ∀ (V : ℕ → Set (ι → ℂ)) (Θ : ℕ → (ι → ℂ) → B →ₐ[k] ℂ),
    (∀ i, MeasurableSet (V i) ∧ ∀ w ∈ V i, (∀ᶠ w' in 𝓝 w, ∀ x, AnalyticAt ℂ (fun w'' => Θ i w'' x) w') ∧
      ∀ i', ∀ w' ∈ V i', Θ i' w' = Θ i w → i' = i ∧ w' = w) →
    ∑' i, ∫⁻ w in V i, ‖Θ i w g *
      (Matrix.of fun a b => fderiv ℂ (fun w' => Θ i w' (z b)) w (Pi.single a 1)).det‖ₑ ^ 2 ≤ C

end w675311
