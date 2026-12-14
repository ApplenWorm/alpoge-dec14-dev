module
public import P.M11539
public import P.M73884

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module Polynomial IntermediateField w439130.V Finset

structure v354052 (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  w692732 : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  w412264 : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  w495396 : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  w075722 : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  w308399 : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v024771 (k : Type) [Field k] [Algebra k K] (t s : K) : Prop := s • KaehlerDifferential.D k K t ∈ w097822 k K

abbrev v354052.v185394 (𝓑 : v354052 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def v354052.s (𝓑 : v354052 k K) (a : 𝓑.v185394) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def v354052.v374654 (𝓑 : v354052 k K) : Prop := ∀ a, v024771 k 𝓑.t (𝓑.s a)

structure v499093 (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  w981607 : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] v499093.field v499093.charZero v499093.algebra

def v499093.v121055 {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : v499093 D ι) (I : Set ι) : IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

variable {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))

def v821038 (j : 𝓑.v185394 ⊕ ι) (a : 𝓑.v185394) : P.L := P.x j (𝓑.s a)

def v239065 (a : 𝓑.v185394) : Derivation k P.L P.L :=
  ∑ j, (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j • P.pd (.inl j)

def w181392 (p : MvPolynomial 𝓑.v185394 P.L) : MvPolynomial 𝓑.v185394 P.L :=
  ∑ a, MvPolynomial.X a * ∑ β ∈ p.support, MvPolynomial.monomial β (v239065 P a (p.coeff β))

def w593185 (f : P.L) (m : ℕ) : MvPolynomial 𝓑.v185394 P.L :=
  ((m.factorial : P.L)⁻¹) • (w181392 P)^[m] (MvPolynomial.C f)

def v597120 (e : ℕ) : P.L := ∏ j, ((e : P.L) - P.x (.inl j) 𝓑.t)

def w470916 (e D : ℕ) : MvPolynomial 𝓑.v185394 P.L := w167561 (w593185 P (v597120 P e / v597120 P 0)) D

def w929602 {M : Type} [Fintype M] (p : M → ι) (f : P.L) : PowerSeries (MvPolynomial M P.L) :=
  PowerSeries.mk fun m => w578634 (fun i => v821038 P (.inr (p i))) (w593185 P f m)

structure w561820 {M : Type} [DecidableEq M] (p : M → ι) (Γ : Finset P.L) (S : w645814 P.L M) : Prop where
  w353121 : ∀ g ∈ Γ, g ∈ S.V 0 1
  w628129 : ∀ i, ∀ f ∈ P.v121055 (insert (.inr (p i)) (Set.range Sum.inl)), P.pd (.inr (p i)) f / f ∈ S.V (Pi.single i 1) 0
  diff : ∀ i l, (P.x (.inr (p i)) 𝓑.t - P.x (.inr (p l)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0
end Defs

def w861408 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : v354052 k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def w187995 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def w389901 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
  LinearIndependent k 𝓑.s ∧ (∀ s, v024771 k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.s)) ∧
    w236986 k K ≤ Fintype.card 𝓑.v185394 ∧ (𝓑.v374654 → w236986 k K = Fintype.card 𝓑.v185394) ∧
      Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def w394520 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : v354052 k K, 𝓑.t = t ∧ 𝓑.v374654

def w544233 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → v024771 k t s → v024771 k t (t * s) →
    ∀ σ : Fin (w236986 k K) → K, LinearIndependent k σ → (∀ a, v024771 k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (w236986 k K) ∧ w887255 G t (∑ a, σ a * (e : K) ^ a.val) ∧
        w027929 G (n (w236986 k K)) ∧ G.IsPrimitive

def v748001 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (t : K),
  w030724 k K → D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, v024771 k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : v294081 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def w922596 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  w030724 k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E) (y : K →ₐ[k] E),
    w030724 L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def w692618 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (v499093 D ι)

def w871276 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : v499093 D ι) (P' : v499093 D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def w963766 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : v499093 D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def w855826 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K) (ι : Type) [DecidableEq ι]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)),
    (∃ T : P.L →+* PowerSeries (MvPolynomial 𝓑.v185394 P.L), (∀ f m, PowerSeries.coeff m (T f) = w593185 P f m) ∧
      ∀ f, PowerSeries.derivativeFun (T f) = ∑ a, PowerSeries.C (MvPolynomial.X a) * T (v239065 P a f)) ∧
    ∀ e D, (w470916 P e D).IsHomogeneous (D ^ 2) ∧ ∀ β, (w470916 P e D).coeff β ∈ P.v121055 (Set.range Sum.inl)

def w433320 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
  𝓑.v374654 → ∀ (ι : Type) [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (D₀ : ℕ) (y : 𝓑.v185394 → AlgebraicClosure P.L),
    (∀ e ≤ Fintype.card 𝓑.v185394, ∀ D, D₀ ≤ D → MvPolynomial.aeval y (w470916 P e D) = 0) → y = 0

def w015888 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (𝓑 : v354052 k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))
    (p : M ↪ ι) (e₀ : ℕ), ∃ (Γ : Finset P.L) (A : M → ℕ → M → ℕ → P.L)
      (W : ℕ → M → ℕ → Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L) (κ : PowerSeries (MvPolynomial M P.L))
      (γ χ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
      w909978 MvPolynomial.X (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ ∧
      (∀ e n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (v597120 P e)) *
          (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
            γ l j • (W e l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
        w968657 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) *
          w929602 P p (v597120 P e)) ∧
      ∀ S, w561820 P p Γ S →
        (∀ (l : M) (j : ℕ) (i : M) (j' : ℕ), A l j i j' ∈ S.V (Pi.single l (j + 1 : ℤ) + Pi.single i (j' : ℤ)) 3) ∧
        ∀ e ≤ e₀, ∀ (l : M) (j : ℕ) a b, W e l j a b ∈ S.V (Pi.single l (j + 1 : ℤ)) 3

def w525946 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (𝓑 : v354052 k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))
    (p : M ↪ ι), ∃ Γ : Finset P.L, ∀ η > (0 : ℝ), ∃ D₀ : ℕ, ∀ e ≤ Fintype.card 𝓑.v185394, ∀ D : ℕ, D₀ ≤ D →
      ∀ S, w561820 P p Γ S → S.Poly (fun i => Pi.single i 1)
        (w578634 (fun i => v821038 P (.inr (p i))) (w470916 P e D)) 0 (η * D ^ 2)

def w260052 : Prop := w187995 → w389901
def w494505 : Prop := w861408 → w187995 → w394520
def w781928 : Prop := w394520 → w389901 → ∃ n, w544233 n
def w421538 : Prop := w922596 → w692618
def w865507 : Prop := v957773 → v651840.w089210 → w389901 → w963766 → w855826 → w433320
def w596519 : Prop := w922596 → w389901 → w963766 → w855826 → w989958 → w015888
def w925944 : Prop :=
  w015888 → w855826 → w709938 → w849874 → w835728 → v873513 → w243077 → w525946
def w022811 : Prop := w861408 → w187995 → w389901 → w500844 ∧ w283900

end w387988.w897473
