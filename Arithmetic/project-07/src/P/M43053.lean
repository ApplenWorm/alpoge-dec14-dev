module
public import P.M99312

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217

def v176865 : Prop := v483322 → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : w007973 K n (α ⊕ β))
  (I : v174850 fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ w271546 p _ K 1 b →
  w445050 p K n den ^ e * A - C * Y ∈ w717044 p K n (θ + 1 : ℕ) b (rel p K n den num) * w271546 p _ K 1 b → v957260 p 1 I ≤ θ →
  w445050 p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ w783971 p K n b (rel p K n den num)) *
      w271546 p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def w683356 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def w737394 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : w300491 p κ (w007973 K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : w007973 K n ι) (u : φ → w007973 K n ι) (𝒳 : Submodule K (w007973 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ w783971 p K n k r * w271546 p _ K 1 k → a ∈ w271546 p _ K 1 1 → g ∈ w271546 p _ K 1 k → t ∈ w271546 p _ K 1 1 →
  w ∈ w271546 p _ K 1 1 → h ∈ w271546 p _ K 1 k → ℓ ∈ w271546 p _ K 1 1 → ℓ ∈ w271546 p _ K τ (γ 2) → 𝒳 ≤ w271546 p _ K 1 k → 𝒳 ≤ w271546 p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ w271546 p _ K 1 k, X - u f * B ∈ w271546 p _ K 1 k ∧ X - u f * B ∈ w271546 p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ w783971 p K n k r * w271546 p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ w783971 p K n k r) * w271546 p _ K 1 k → ℓ - (t * h + v * w) ∈ w783971 p K n k r →
  ℓ ∈ null p K n k' r τ γ (w683356 v u) 3
def w164863 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, w199037 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (w317477 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : w300491 p κ (w007973 K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ w783971 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    w199037 p (fun _ : ι => n) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (w664217 p K z) (w199037 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def w579639 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ v023688 (1 + a * d ^ E) ∧ v023688 (1 + a * d ^ E) ≤ X + E * v023688 d + 2 ∧ v023688 a ≤ X + 1
def w956705 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, v023688 (F.coeff a) ≤ A) → (∀ l, v023688 (z l) ≤ B) → v023688 (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev w331980 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def w630761 : Prop := w528128 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (w331980 σ κ))
  (_ : DecidableEq (w331980 σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, v023688 (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ v023688 v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ v665907 κ m J H ∧ eval x H = 0) →
    ∃ (t : w331980 σ κ → ℤ) (w y : w331980 σ κ → w331980 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ v023688 (Matrix.of y).det ≤ C * v023688 v ∧
      ∀ b i, v023688 (y b i) ≤ v023688 v - J / (4 * m) ∧ v023688 (t b) ≤ v023688 v ∧ v023688 (w b i) ≤ v023688 v
def w311403 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → v665907 k Q J den → (∀ l, v665907 k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, v023688 (z (.inl (u f))) / J → M ≠ 0 → v023688 M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ w271546 p _ (w080701.w702044 p) τ γ,
      v734020 p (w080701.w702044 p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ v665907 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def w333928 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : w007973 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    w445050 p K n (β := β) den ≠ 0 → v734020 p K n den num e u k P → ∃ 𝒳, w808508 p K n den num e u a t κ E k' P 𝒳

def w934162 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (w331980 σ κ)] [DecidableEq (w331980 σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, v023688 (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ v023688 v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ v665907 κ m J H ∧ eval x H = 0) →
    ∃ (t : w331980 σ κ → ℤ) (w y : w331980 σ κ → w331980 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ v023688 (Matrix.of y).det ≤ C * v023688 v ∧
      ∀ b i, v023688 (y b i) ≤ v023688 v - J / (4 * m) ∧ v023688 (t b) ≤ v023688 v ∧ v023688 (w b i) ≤ v023688 v

abbrev w620892 (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ w331980 σ κ ⊕ w331980 σ κ × w331980 σ κ ⊕ w331980 σ κ × w331980 σ κ)
abbrev w287700 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ w331980 σ κ × w331980 σ κ)
def w042063 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def w766367 : Prop := v483322 → w737394 → w164863 → w579639 → w956705 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ w730600 w205314 w993658 : ℕ)
    [Fintype (w331980 σ κ)] [DecidableEq (w331980 σ κ)], 0 < n → 0 < k → 0 < m →
    w333928 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → w934162 σ κ m k J₁ C₁ →
    w933915 (w620892 α β σ κ) (w287700 β σ κ) (Option φ) n 3 w730600 w205314 w993658 → w042063 k κ E k' m C₁ (k * (k * t + 1)) ≤ w730600 →
    w311403 α β σ φ n k κ m (w205314 + J₁ + k * Fintype.card α + 4 * w993658 + 1) (2 * w993658 + 1)

def w065807 : Prop := w737394 → w164863 → w579639 → w956705 → w630761 → w808822

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def w409182 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → v665907 k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → v667774 k m J t
def w851483 : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → v665907 k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  v665907 k' Q J (rename e F * monomial a 1) ∧ v665907 k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def w008488 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ v023688 N ≤ Fintype.card ι * B ∧ (∀ l, v023688 (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def w710782 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      v023688 (u f) ≤ v023688 (a f) ∧ v023688 (A f) ≤ v023688 (a f) ∧ v023688 (B f) ≤ v023688 b ∧ v023688 (lam f) ≤ v023688 (a f) ∧ v023688 (mu f) ≤ v023688 b + v023688 (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, v023688 (u f)
def w407161 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev v810589 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev w153461 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def v454453 (σ ν : Type) (T : Finset φ) : MvPolynomial (v810589 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def o097893 (σ : Type) (f : Option φ) : MvPolynomial (v810589 σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def w931249 : MvPolynomial (v810589 σ ν φ) ℤ := rename .inl (hom k D) * (o097893 bi σ none * v454453 σ ν Finset.univ)
def w800194 : w153461 ζ φ → MvPolynomial (v810589 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * o097893 bi σ none * v454453 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (v454453 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * o097893 bi σ (some f) * X (.inr (.inl none)) ^ a
      else o097893 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def w099640 : Prop := v483322 → w409182 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : w007973 (w080701.w702044 p) n σ)
    (R : Option φ → w007973 (w080701.w702044 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ w271546 p _ _ 1 k → (∀ f, R f ∈ w271546 p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, v734020 p (w080701.w702044 p) n (up p (w931249 k D bi)) (fun l => up p (w800194 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : v810589 σ ν φ ⊕ w153461 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ w271546 p _ _ τ (t₀ * (n * k : ℕ))
def w996363 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : w007973 (w080701.w702044 p) n σ)
    (R : Option φ → w007973 (w080701.w702044 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ w271546 p _ _ 1 k → (∀ f, R f ∈ w271546 p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, v734020 p (w080701.w702044 p) n (up p (w931249 k D bi)) (fun l => up p (w800194 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : v810589 σ ν φ ⊕ w153461 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ w271546 p _ _ τ (t₀ * (n * k : ℕ))

def w492142 (n k k' w205606 w351312 w187785 w162877 : ℕ) : ℕ :=
  8 * (n * k + 2) * (w187785 + 1) * (w205606 + w351312 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * w162877 + n * k + 3

def w270373 : Prop := w409182 → w851483 → w008488 → w710782 → w407161 → w956705 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' w132921 κ m w546469 w762839 : ℕ),
    0 < n → 0 < k → w996363 σ ν ζ φ n k k' →
    w311403 (v810589 σ ν φ) (w153461 ζ φ) (Option σ) φ n w132921 κ m w546469 w762839 →
    w492142 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ w132921 →
    w679151 σ ν ζ φ n k κ m (w546469 + w132921 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * w762839 + 1)
      (3 * w762839 + 2 * n * k ^ 2 + 1)

def w041575 : Prop := w270373 → w409182 → w851483 → w008488 → w710782 → w407161 → w956705 → w099640 → w705271

end w439130.w966260.w249689
