import P.M51105
import P.M96987
import P.M47533
import P.M93603

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w548559 w357961.w560388.w846893 w439130.V.w618655
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def w724118 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def w652623 {ι S : Type} [CommRing S] (w : ℕ) (P : v129527 S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => w724118 p m v.1.2) a

def v804236 {ι S : Type} [CommRing S] (w : ℕ) (P : v129527 S fun _ : ι => m + 1) : v129527 S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => w724118 p m v.1.2) w P

def v957874 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (v129527 S fun _ : ι => m + 1) →ₐ[S] v129527 S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : w300491 p ι S) (Q :
    w759676.w330045 K (m + 1) ι) :
    v129527 S fun _ : ι => m + 1 := ev K _ (w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x + w317477 p _ S) Q

def v849713 {ι κ S : Type} [Fintype κ] [CommRing S] (x : w300491 p ι S) (J : ι → κ → S)
    (x' : w300491 p ι (v129527 S fun _ : κ => m + 1)) : Prop :=
        ∀ v : v973332 fun _ : ι => m + 1, w652623 p m (w724118 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - v957874 p m J (X v))

def w605237 (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : w300491 p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', v849713 p m x J x' ∧ ∀ f : w759676.w330045 K (m + 1) ι, ev K _ x f = 0
        →
        w652623 p m t (ev K _ x' f)

def v882934 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def w936987 (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : w759676.w330045 K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (w759676.w092630 p K (w317477 p
      (fun _ : σ ⊕ ν => m + 1) K) (v882934 ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        w759676.w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ w360719 p (fun _ : ν => m + 1) K 1 θ})

def w529072 (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : w759676.w330045 K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ w271546 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : w300491 p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, w759676.w931022 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def v190655 {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def w712000 (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : w759676.w330045 K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, w731930 p a l ≤ (D + 1) * p ^ m) ∧ w936987 p m K ρ θ Q ∧
    ∀ e ε N, v190655 p D W e ε N → w529072 p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def w487246 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * w506519.w234217 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (w759676.w272743 p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w234970 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w759676.w087422 p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (w759676.w272743 p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w759676.w087422 p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (w759676.w272743 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (w759676.w087422 p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (w759676.w272743 p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def w266209 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → w759676.w049458 (MvPolynomial (Fin s) K) s m, (∀ v, w821299
      (w759676.w087422 p) (w759676.w087422 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * w759676.w087422 p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : w300491 p (Fin s) A) (v : Fin s × Fin m),
      (w759676.w092630 p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * w759676.w087422 p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (w759676.w092630 p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def w636801 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, w712000 p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def w684324 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : w759676.w330045 K (m + 1) ι) (x : w300491 p ι S) (J : ι → κ → S)
      (x' : w300491 p ι (v129527 S fun _ : κ => m + 1)) (w : ℕ),
  w652623 p m w (shift p m x Q) → v849713 p m x J x' →
    w652623 p m w (ev K _ x' Q) ∧ v804236 p m w (ev K _ x' Q) = v957874 p m J (v804236 p m w (shift p m x Q))

def w573378 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : w300491 p ι S) (J : ι → κ → S), (v849713 p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * w317477 p (fun _ : κ => m + 1) S k) ∧
    ∀ x', v849713 p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      v849713 p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def w126181 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : w300491 p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, w759676.w931022 (m + 1) (eval x (ρ i)) 0) →
  w991101 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', v849713 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        w652623 p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def w694892 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : w300491 p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, w759676.w931022 (m + 1) (w759676.w092630 p K x (ρ i)) 0) →
  w991101 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (w759676.w092630 p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    w605237 p m K x J

def v922250 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : w759676.w330045 K (m + 1) ι) (x : w300491
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  w652623 p m w (shift p m x Q) → w605237 p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), v957874 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((v804236 p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          v957874 p m ν ((v804236 p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def w255163 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w759676.w330045 K (m + 1) (σ ⊕ ν)) (x
      : w300491 p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), w936987 p m K ρ θ Q →
      (∀ i, w759676.w931022 (m + 1) (w759676.w092630 p K x (ρ i)) 0) →
  (w759676.w092630 p K x (v882934 ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (w759676.w092630 p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    w652623 p m w (shift p m x Q) → ∀ I ∈ (v957874 p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (v804236 p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          w731930 p I (.inr k)

def w971137 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : v129527 S fun _ : Fin n => m + 1)
  (I : v174850 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (w731930 p I') ≤ toLex (w731930 p I)) →
  (∀ i j, j < i → a i j = 0) → (v957874 p m a P).coeff I = (∏ i, a i i ^ w731930 p I i) * P.coeff I

def w746244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : w759676.w330045 K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : v174850
      fun _ : μ => m + 1),
  w529072 p m K Q D k e ε N → v957260 p 1 I ≤ θ →
    ∃ R ∈ w271546 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : w300491 p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      w652623 p m w (shift p m x Q) → Finsupp.weight (fun v => w724118 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (v957874 p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (v804236 p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev v696134 (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def v976633 {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def w579700 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : w759676.w330045 K (m + 1) (σ ⊕
      Fin r))
  (x : w300491 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), w712000 p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, w759676.w092630 p K x (ρ i) = 0) → (w759676.w092630 p K x (v882934 ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (w605237 p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (w759676.w092630 p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ w271546 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), v190655 p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ w271546 p (fun _ : v696134 (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : w300491 p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := w300491.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          v976633 (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def w448165 (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * w506519.w234217 p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w759676.w272743 p i) b) ≤
        4 * w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * w506519.w234217 p (m := 2 ^ l) x
          (fun b => Finsupp.weight (w759676.w272743 p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w970494 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : w759676.w049458 R s m),
    (∀ N, w821299 (w759676.w087422 p) N Q →
        w821299 (w759676.w087422 p) N (w759676.w193775 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (w759676.w193775 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (w759676.w193775 p R m e i₀ Q) =
          eval₂ f (fun v => ((w759676.w058437 p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else w759676.w058437 p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def w630668 : Prop := (∀ (p : ℕ) [Fact p.Prime], w448165 p) → w487246 → w234970
def w691395 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  w970494 p K ∧ w759676.w735338 p K ∧ w759676.w442344 p K ∧
      w759676.w752820 p K) → w234970 →
  w266209 → w636801
def w184760 : Prop := w573378 → w126181
def w503573 : Prop := w126181 → w694892
def w415990 : Prop := w573378 → w684324 → v922250
def w529402 : Prop := w573378 → w684324 → w126181 → w255163
def w665074 : Prop := w573378 → w684324 → w746244
def w255216 : Prop := v922250 → w255163 → w971137 → w746244 →
    w579700

end w403962.w820376.w057328
