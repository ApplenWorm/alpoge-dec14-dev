import P.M35364
import P.M94421

noncomputable section
namespace w439130.v240138.w692647
open w563048.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open w285463 w285463.v861911 w285463.v296206 w478512 w705092
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def w011663 (x : v921748 K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.v121985 z

def w528823 {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure v930162 : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure v930162.w767388 (Δ : v930162 K L) (g : ℕ) (x : v921748 K L) : Prop where
  ord : x.v121985 Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : w528823 Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ w169090 (k • v749107 x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def v930162.v804745 (Δ : v930162 K L) (g : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def w355524 (x : v921748 K L) (y : Fin m → v921748 K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def v160982 (g : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, w011663 x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ w169090 (k • v749107 x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : w903946} {d : Derivation K L L} (S : v886155 Φ d)

def v354363 (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def w135607 (y : Fin m → v921748 K L) : Prop := (∀ (P : v921748 K L) v, P.1 v ≤ 1 → v354363 S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, v354363 S {z | (y j).1 z ≤ 1} (d v / v)

def w077896 (x : v921748 K L) (u : L) (b : Set K) : Prop := v354363 S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → v921748 K L} (ν : w984841 W f Q) (i : Fin m)

abbrev w989473 : Subring L := (ν.w538610 i).v807956 f

abbrev w889499 (P : v921748 K L) : Prop := v807956 W f (w404988 W P) = w989473 ν i

end

abbrev w243281 (P : v921748 K L) (f : L) : L := f - algebraMap K L (P.ev f)

def w651180 (g : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) (τ : L) (T : Finset (v930162 K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.v804745 g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.v804745 g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure w774392 (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : v921748 K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.v121985 τ = 1
  lead : ∀ a, x.v121985 (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, w169090 (k • v749107 x) ≤ Submodule.span K (Set.range ψ)

structure w333043 (P : Pair F) (ι : P.C.field →+* L) (x : v921748 K L) (y : Fin m → v921748 K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  w236986 : w563048.V.w236986 K L = P.C.w236986
  degree : m = P.v838020
  w560302 : w355524 x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ w461946 P.x.v903378
  divisor : ∀ f, (∀ z ∈ P.Δ, w593040 z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure w465722 : Prop where
  fn : w523590 K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (w269440 (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure w529996 (π : (∀ k, v921748 (E k) (L k)) → v921748 K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ w169090 (n • v749107 (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ w169090 (n • v749107 (P k)))

end

def w073652 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], v921748 K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  w373576 fun K L _ _ _ => ∀ (x : v921748 K L) u J, w011663 x u J → P x u J

def w444724 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → v921748 K L}, w984841 W f Q → Fin m → Prop) : Prop := w982209 fun ν => ν.w021741 → ∀ i, P ν i

def w905337 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := w144963 fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, w523590 (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, w236986 (E k) (L k) = g) → P 𝒰 e ℓ g

def w945402 (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := w373576 fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def v120403 : Prop := w373576 fun K L _ _ _ => ∀ (x : v921748 K L) (u : L), (x.v121985 u = 1 ↔ ∃ J, w011663 x u J) ∧
  ∀ J, w011663 x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def w507421 : Prop := w073652 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → w714403 d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def v137734 : Prop := w073652 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → w714403 d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ w169090 C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ w169090 (k • v749107 x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def v651840 : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def w316885 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  w528823 (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := w912152 fun {K L} _ _ _ W f => ∀ (x : v921748 K L) (u : L), u ≠ 0 →
  (∀ z ∈ v807956 W f (w404988 W x), w243281 x z / u ∈ v807956 W f (w404988 W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ v807956 W f (w404988 W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ v807956 W f (w404988 W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ w528823 u (fun i => x.ev (w i)) q w

def w712526 : Prop := w073652 fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def v997034 : Prop := w444724 fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).v121985 (w243281 (Q i) f) = 1 ∧
  w243281 (Q i) f ∈ w989473 ν i ∧ (ν.w538610 i).2.v121985 ((ν.w538610 i).1.v040221 (w243281 (Q i) f)) = 1) ∧
  (∀ b : v782116 L W, b.1 ∈ w037300 W f → b.v807956 f = w989473 ν i → b = ν.w538610 i) ∧
  (∀ z, z ∈ w989473 ν i ↔ z ∈ (ν.w538610 i).1.V ∧ ∀ P : v921748 K L, w889499 ν i P → P.1 z ≤ 1) ∧
  (∀ P, w889499 ν i P → P.v121985 (w243281 P f) = 1 ∧ (P ≠ Q i → P.1 (w243281 (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ w989473 ν i, (Q i).ev z ∈ W ∧ w243281 (Q i) z / w243281 (Q i) f ∈ w989473 ν i ∧
    (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) < 1)

def v028199 : Prop := w444724 fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : w385141 K L), ∀ z ∈ w169090 D, (ν.w538610 i).1.V.valuation z = 1 →
  (∀ P, w889499 ν i P → D P = 0) → (ν.w538610 i).2.v121985 ((ν.w538610 i).1.v040221 z) ≤ D.degree

def v423675 : Prop := w444724 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, w011663 (Q i) (w243281 (Q i) f) J → ∀ z ∈ w989473 ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) ≤ exp (-n : ℤ)

def v383891 : Prop := w444724 fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, w011663 (Q i) (w243281 (Q i) f) J → ∀ k : ℕ,
  2 * w236986 K L ≤ k → ∃ z ∈ w169090 (k • v749107 (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def w333016 : Prop := w444724 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, w011663 (Q i) (w243281 (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ w169090 (k • v749107 (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * w243281 (Q i) f ^ k ∈ w989473 ν i ∧ ∀ j, (Q j).ev z ∈ W

def v810589 : Prop := w982209 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : w590459 W f) (b : v782116 L W), b.1 ∈ w037300 W f → b ∉ ν.N →
  (∀ V ∈ w037300 W f, V ≠ b.1 → 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree) →
  2 * b.1.g + ν.v259673 b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.v807956 f = a'.v807956 f → a = a') →
  ∃ z ∈ w169090 c.D, (∀ V ∈ w037300 W f, z ∈ V.V) ∧ b.2.1 (b.1.v040221 z) = exp (c.E b.1 b.2)

def w042895 : Prop := w444724 fun {K L} _ _ _ {W f m Q} ν i => ν.v776336 → 3 < 2 * w236986 K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → w714403 d C → ∃ η ∈ w169090 (16 • (C + ∑ j, v749107 (Q j) - v749107 (Q i))),
    (∀ V ∈ w037300 W f, η / d f ^ 16 ∈ V.V) ∧ w883243 (w989473 ν i) (η / d f ^ 16)

def v783589 : Prop := w982209 fun {K L} _ _ _ {W f _ Q} ν => ν.w021741 → ν.v776336 → ∀ (d : Derivation K L L) C, d ≠ 0 →
  w714403 d C → ∀ η ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))), (∀ V ∈ w037300 W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : v005280 L W) t, w492574 K V.V t → η / d t ^ 16 ∈ V.V

def w760012 : Prop := w253974 fun {K} L _ _ _ W => ∀ (m : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) (d : Derivation K L L) C,
  w355524 x y → 2 < 2 * w236986 K L + m → d ≠ 0 → w714403 d C → ∃ Δ : v930162 K L, Δ.w767388 (w236986 K L) x ∧
    Δ.v804745 (w236986 K L) x y W ∧ ∃ η ∈ w169090 (16 • (C + ∑ j, v749107 (y j))), (w404988 W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : v005280 L W) t, w492574 K V.V t → η / d t ^ 16 ∈ V.V

def w902444 : Prop := w045605 fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.v074912 U γ →
  (v354363 S U κ ↔ U.valuation κ ≤ U.valuation γ)

def w576900 : Prop := w253974 fun {K} L _ _ _ W => ∀ (Φ : w903946) (d : Derivation K L L) (S : v886155 Φ d) (m : ℕ)
  (x : v921748 K L) (y : Fin m → v921748 K L), w355524 x y → 2 < 2 * w236986 K L + m → w135607 S y →
    ∃ Δ : v930162 K L, Δ.w767388 (w236986 K L) x ∧ Δ.v804745 (w236986 K L) x y W ∧ w077896 S x Δ.u W

def v748001 : Prop := w373576 fun K L _ _ _ => ∀ (Φ : w903946) (d : Derivation K L L) (S : v886155 Φ d) (m : ℕ)
  (x : v921748 K L) (y : Fin m → v921748 K L), w355524 x y → 2 < 2 * w236986 K L + m → w135607 S y → ∃ T : Finset (v930162 K L),
    (∀ Δ ∈ T, Δ.w767388 (w236986 K L) x) ∧ ∀ W : ValuationSubring K, v542217 W →
      ∃ Δ ∈ T, Δ.v804745 (w236986 K L) x y W ∧ w077896 S x Δ.u W

def Core : Prop := w905337 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, w465722 𝒰 E ℓ M

def w262670 : Prop := w905337 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, w465722 𝒰 E ℓ M →
  ∃ π, w529996 𝒰 e ℓ M π

def w806502 : Prop := w905337 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  w465722 𝒰 E ℓ M → w529996 𝒰 e ℓ M π → w236986 K M = g

def w190744 : Prop := w905337 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : v930162 K M), w465722 𝒰 E ℓ M → w529996 𝒰 e ℓ M π → Δ.w767388 g (π x) → ∃ Δ' : ∀ k, v930162 (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).w767388 g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → v921748 (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.v804745 g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).v804745 g (x k) (y k) (b' k)

def w998548 : Prop := w905337 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : w903946) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, v886155 Φ (d k)), w465722 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (v157218 (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : v886155 Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def v992012 : Prop := ∀ (Φ : w903946) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, w373576 fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : v886155 Φ d) (x : v921748 K L) (y : Fin m → v921748 K L), w236986 K L = g →
  adjoin K (v157218 S.q) = ⊤ → w355524 x y → w135607 S y → ∃ T : Finset (v930162 K L), (∀ Δ ∈ T, Δ.w767388 g x ∧ Δ.n ≤ N) ∧
    ∀ β, w862952 β → ∃ Δ ∈ T, Δ.v804745 g x y (β N) ∧ w077896 S x Δ.u (β N)

def w521506 : Prop := w373576 fun K L _ _ _ => ∀ (Φ : w903946) (d : Derivation K L L) (S : v886155 Φ d) (x : v921748 K L) (τ : L)
  a b, x.v121985 τ = 1 → S.v074912 x.1.valuationSubring (d τ) → w781595 x.1.valuationSubring S.A a →
  w781595 x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.v121985 u = 1 → w077896 S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def w970818 : Prop := w945402 fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : v921748 K L) (y : Fin m → v921748 K L) (τ : L)
  (T : Finset (v930162 K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, w862952 β → ∃ Δ ∈ T, Δ.v804745 g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    w651180 g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def w816080 : Prop := w373576 fun K L _ _ _ => ∀ (g m N : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) (Δ : v930162 K L) (ρ : K),
  0 < g → 0 < N → w355524 x y → Δ.w767388 g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.v804745 g x y {a | (N : K) * a ∈ R} →
    v160982 g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.v804745 g x y {a | ‖χ a‖ ≤ N} → v160982 g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def v819083 : Prop := w945402 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : v921748 K L)
  (y : Fin m → v921748 K L) τ, w774392 A ψ x τ → w355524 x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def w171852 : Prop := w945402 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : v921748 K L)
  (y : Fin m → v921748 K L) τ t z, w774392 A ψ x τ → w355524 x y → x.v121985 t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      v160982 g x y t z b → ∃ ι, w206849 g χ v ι μ

def w796188 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, w945402 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → w774392 A ψ x τ →
  w355524 x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.w767388 g x ∧ Δ.n ≤ N) → w651180 g x y τ T N h →
    w148381 g I (finrank ℚ F * (h + c))

def w850933 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, w945402 fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : v921748 K L)
  (y : Fin m → v921748 K L) (t : L) T h (α : Fin n → F), t ∈ w169090 (v749107 x) → x.v121985 t = -1 → w355524 x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.w767388 0 x) → w651180 0 x y t⁻¹ T N h →
    w266979 α ≤ finrank ℚ F * (h + c)

def w105604 : Prop := w945402 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) j I,
  w333043 P ι x y → w877088 P.x j → P.v450328 j I → ∃ ψ τ, w774392 (w801563 j) ψ x τ ∧
    m = finrank F (w801563 j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def w445758 : Prop := w945402 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : v921748 K L) (y : Fin m → v921748 K L) u f,
  w333043 P ι x y → P.w990958 u f → P.C.w236986 = 0 ∧ ι u ∈ w169090 (v749107 x) ∧ x.v121985 (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def w192698 : Prop := ∀ (Φ : w903946) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.w749004 Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : w523590 K L) (ι : P.C.field →+* L) (x : v921748 K L) (y : Fin m → v921748 K L)
    (d : Derivation K L L) (S : v886155 Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), w333043 P ι x y ∧ adjoin K (v157218 S.q) = ⊤ ∧ w135607 S y ∧
      (∀ τ, x.v121985 τ = 1 → S.v074912 x.1.valuationSubring (d τ)) ∧ w781595 x.1.valuationSubring S.A (σ ∘ a) ∧
      w781595 x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def v879065 : Prop := w376205

structure w412992 : Prop extends w478512.w424773

structure w977152 : Prop extends w357898 : w692647.w412992 where
  w594559 : w692647.v120403

structure w669073 : Prop extends w096379 : w692647.w977152 where
  w445840 : w692647.w507421

structure w479136 : Prop extends w307953 : w692647.w669073 where
  w073270 : w692647.v137734

structure w177331 : Prop extends w617655 : w692647.w479136 where
  w961297 : w692647.v651840

structure w186932 : Prop extends w438855 : w692647.w177331 where
  w383549 : w692647.w316885

structure w556235 : Prop extends w273664 : w692647.w186932 where
  w640424 : w692647.System

structure w043020 : Prop extends w252610 : w692647.w556235 where
  w991996 : w692647.w712526

structure w008577 : Prop extends w865638 : w692647.w043020 where
  w223723 : w692647.v997034

structure w893714 : Prop extends w045299 : w692647.w008577 where
  w573956 : w692647.v028199

structure w268013 : Prop extends w317914 : w692647.w893714 where
  w913698 : w692647.v423675

structure w123452 : Prop extends w919833 : w692647.w268013 where
  w611764 : w692647.v383891

structure w865599 : Prop extends w792309 : w692647.w123452 where
  w672849 : w692647.w333016

structure w550261 : Prop extends w178119 : w692647.w865599 where
  w268431 : w692647.v810589

structure w086028 : Prop extends w756673 : w692647.w550261 where
  w342192 : w692647.w042895

structure w494207 : Prop extends w887008 : w692647.w086028 where
  w951444 : w692647.v783589

structure w829354 : Prop extends w586808 : w692647.w494207 where
  w333572 : w692647.w760012

structure w185475 : Prop extends w918698 : w692647.w829354 where
  w319933 : w692647.w902444

structure w481124 : Prop extends w624859 : w692647.w185475 where
  w560088 : w692647.w576900

structure w718051 : Prop extends w292725 : w692647.w481124 where
  w409212 : w692647.v748001

structure w327156 : Prop extends w290008 : w692647.w718051 where
  w048676 : w692647.Core

structure w292747 : Prop extends w063219 : w692647.w327156 where
  w978969 : w692647.w262670

structure w229134 : Prop extends w580208 : w692647.w292747 where
  w848345 : w692647.w806502

structure w432317 : Prop extends w763022 : w692647.w229134 where
  w792851 : w692647.w190744

structure w221166 : Prop extends w417488 : w692647.w432317 where
  w028748 : w692647.w998548

structure w936603 : Prop extends w024304 : w692647.w221166 where
  w156516 : w692647.v992012

structure w549834 : Prop extends w269402 : w692647.w936603 where
  w032641 : w692647.w521506

structure w673038 : Prop extends w563925 : w692647.w549834 where
  w507919 : w692647.w970818

structure w270446 : Prop extends w872928 : w692647.w673038 where
  w676820 : w692647.w816080

structure w551544 : Prop extends w228150 : w692647.w270446 where
  w039080 : w692647.v819083

structure w632501 : Prop extends w190285 : w692647.w551544 where
  w935979 : w692647.w171852

structure w742298 : Prop extends w610378 : w692647.w632501 where
  w799835 : w692647.w796188

structure w353821 : Prop extends w960227 : w692647.w742298 where
  w163805 : w692647.w850933

structure w197089 : Prop extends w146214 : w692647.w353821 where
  w503288 : w692647.w105604

structure w751822 : Prop extends w338113 : w692647.w197089 where
  w408672 : w692647.w445758

structure w424773 : Prop extends w283074 : w692647.w751822 where
  w612604 : w692647.w192698

end w439130.v240138.w692647
