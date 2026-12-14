import P.M51818
import P.M35042
import P.M36762

noncomputable section

open Matrix IntermediateField Set w803620 w740347.w196953.J
open w848704 (w687479)

namespace w675311.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def w133201 (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def w193074 (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, w220459 k O u i → w369767 O (u i) → w387038 (k := k) u D → ∀ I,
  O.valuation (w668941 π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def w524132 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, w141995 D μ M (fun O => (ht x O)⁻¹) g

def w731189 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), w220459 k O u i ∧ w369767 O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, w746031 (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, w369767 O π → w588642 D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → w141995 D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure w214054 (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), w220459 k O u i ∧ w369767 O (u i) ∧ w387038 u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure v383891 (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : w613573 E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, w214054 (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def v383891.co (X : v383891 k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def v383891.v319926 (X : v383891 k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (w341306.v122109 x i)))

structure w359631 (X : v383891 k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  w408651 : w651999 X.A c
  slope : w700385 X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def w324956 {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def w449432 {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (w341306.v122109 x)) ^ N ∧ b j ∈ Submodule.span k (range (w341306.v122109 x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → w324956 η a b w = 0) → ∀ w, w324956 η a b w = 0

end Defs

def w872796 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, w387038 z D → w133201 k y μ → Q k E n q z D y μ

def v420879 : Prop := w872796 fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, w731189 D μ 𝒜

def w996063 : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def w998795 : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → w369767 O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), v021549 k E → w220459 k O u i → w369767 O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), w214054 O μ v F ξ

def w701582 : Prop := w872796 fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → w524132 D μ x ∨ ∃ X : v383891 k (AlgebraicClosure E) n μ,
    w651999 X.A (X.co z) ∧ X.v319926 x = 1 ∧ v957260 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def w886009 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : v383891 k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : v383891 k (AlgebraicClosure E) n μ), w387038 (k := k) z D → w651999 X.A (X.co z) →
    Q k E n z μ X

def v939668 : Prop := w886009 fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  w193074 k z μ (fun O => (ht x O)⁻¹) π → 0 < X.v319926 x → ¬ w700385 X.A (X.co z) univ 0

def w680117 : Prop := w886009 fun k E _ _ _ n z _ X => v957260 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ w700385 X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ w359631 X η c ε

def w090445 : Prop := w886009 fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  w359631 X η c ε → w449432 η x

def w696459 : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (w341306.v122109 x)) ^ N) ≤ C * (N + 1) ^ n

def w070431 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), w387038 (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, w324956 η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def v028199 : Prop := w070431 fun _ _ _ _ _ n r z η => w449432 η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def v745445 : Prop := w070431 fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ v021549 k Ω ∧
    v775441 Ω E ∧ w387038 y D

def v476997 : Prop := w988133 fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), w387038 (k := k) z D → w387038 (k := Ω) y D' → π ≠ 0 → w193074 k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ w193074 Ω y μ w π'

def w126824 : Prop := w872796 fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → w524132 D μ x → w269095 D μ

def w634080 (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [IsScalarTower w687479 Ω R]
  (d r q : ℕ) t z D y μ, v021549 w687479 Ω → IsTranscendenceBasis w687479 t → w387038 z D → v775441 Ω R → w133201 Ω y μ → w269095 D μ →
    Q Ω R d r q t z D y μ

def w604403 : Prop := w634080 fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : w236054 Ω R, w911996 w687479 ν t z D ∧
  (∀ O, w927134 Ω O → ν.v122109 O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def v689195 (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    w141995 D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, w220459 k O u i → ¬ w955610.Over Ω O →
      w588642 D O (m * (s + 1)) G (O.valuation (γ O))

def w271666 : Prop := w634080 fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), w225957 w687479 Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    w387038 (k := w687479) (w803620.Z t z ι) D → (∀ O, w927134 w687479 O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      w588642 D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, w955610.Over w687479 O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def w966937 : Prop := w133799 fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), v021549 k Ω → IsTranscendenceBasis k t → w387038 y D → v775441 Ω R → ∀ (O : ValuationSubring R) i₀,
    w220459 k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, w225957 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | w220459 k O' (w803620.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (w369767 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, w387038 (k := k) (w803620.Z t y ι) D → ∀ a, w746031 (D a) O' univ)

def v810778 : Prop := w634080 fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => v689195 w687479 D μ

def w545069 : Prop := w886009 fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → w359631 X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → w387038 y D → ¬ v689195 k D μ

def w277772 : Prop := w872796 fun k E _ _ _ n _ z D _ μ => ∀ [Algebra w687479 k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), v021549 w687479 k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    w193074 k z μ (fun O => (ht x O)⁻¹) π → w524132 D μ x

def w349122 (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := w988133 fun k E K _ _ _ _ _ _ => v021549 k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def w589242 : Prop := w349122 fun k E K _ _ _ _ _ _ p r => ∀ (w848696 : ValuationSubring E) (u : Fin p → E) i, w220459 k w848696 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = w848696 ∧
    w220459 k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      w220459 k O u' i' → O.comap (algebraMap E K) = w848696 → ∃ w : Fin r → K, w220459 k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def w647378 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, w220459 k O u i → w387038 (k := k) u D → w369767 O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def w069822 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  w369767 (O.comap (algebraMap E K)) π₀ → w369767 O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def w831098 : Prop := w349122 fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), w220459 k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, w341306.Over k O →
      w410675 k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, w133201 k y μ ∧ w193074 k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, w069822 (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def w115538 : Prop := w349122 fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], w387038 (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), w220459 k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), w133201 k y μ → (∀ O ∈ ℬ, ∃ e, w069822 (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → w141995 D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * w707046 δ (algebraMap E K ∘ τ) ^ M)

def w071642 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), v021549 k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, w341306.Over k O → w410675 k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def w867291 : Prop := ∀ (K : Type) [Field K] [Algebra w687479 K] (p m c : ℕ) (A : Fin c → Subalgebra w687479 K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), v021549 w687479 K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent w687479 τ → π ≠ 0 → (∀ O : ValuationSubring K, w341306.Over w687479 O →
    w410675 w687479 O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, w341306.Over w687479 O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation w687479 K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * w341306.v122109 τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation w687479 K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * w341306.v122109 τ i * w707046 δ τ ^ M)

def w446166 : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), v021549 ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, w341306.Over ℚ O → w410675 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, w341306.Over ℚ O →
      ∃ ρ, w341306.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * w341306.v122109 τ i * ρ ^ M ∈ O

end w675311.K
