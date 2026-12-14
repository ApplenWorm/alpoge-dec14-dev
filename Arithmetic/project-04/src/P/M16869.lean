module
public import P.M67441
public import P.M99312
public import P.M95527

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
open w439130.v896959 (w168457 w627752)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def w363468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (w007973 K n (α ⊕ β)), 𝒳 ≤ w271546 p _ K 1 k ∧ 𝒳 ≤ w271546 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k, w445050 p K n den ^ E * (Q - w397321 p K n u ^ a * B) ∈
      w783971 p K n k (rel p K n den num) * w271546 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      w445050 p K n den ^ E * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ w783971 p K n k (rel p K n den num)) * w271546 p _ K 1 k

def v861911 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → w007973 K n (α ⊕ β)) (A : Fin m → w007973 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ w271546 p _ K τ γ ∧ P i ∈ w271546 p _ K 1 k ∧ R i ∈ w271546 p _ K 1 k ∧ A i ∈ w271546 p _ K 1 k ∧
      w138053 p K n den num (P i - w397321 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w138053 p K n den num (w445050 p K n den * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def w556778 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → w445050 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  v861911 p K n den num e u τ γ κ k → w363468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure w980936 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : w627752 F ≤ ρ * J
  small : ∀ g, w168457 (c g) ≤ ρ * J
  size : ∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k
  w330723 : w021680 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, w021680 c (z ∘ .inl) den * z (.inr l) = w021680 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ v023688 M ≤ k * J

def w094033 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, w168457 (H.coeff a) ≤ r) ∧ eval y H = 0

def w836271 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w845276 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      v861911 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w244667 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    w627752 F ≤ ρ * J → (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (v023688 (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def w389789 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (w007973 K n ι)) (g : w007973 K n ι) (h ℓ t w v : Fin d → w007973 K n ι), g ∈ w271546 p _ K 1 c →
  (∀ i, h i ∈ w271546 p _ K 1 c ∧ ℓ i ∈ w271546 p _ K 1 c ∧ t i ∈ w271546 p _ K 1 c ∧ w i ∈ w271546 p _ K 1 c ∧ v i ∈ w271546 p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → w007973 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ w271546 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * w271546 p _ K 1 k

def w650853 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, w168457 (y i) ≤ Y) → L + Y + C * w627752 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w627752 F ∧
      w168457 (t b) ≤ 2 * Real.log w ∧ w168457 (v b i) ≤ 2 * Real.log w

def w798085 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, w168457 (c g) ≤ L) →
    (∀ a, w168457 ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, w168457 (x l) ≤ L) → w168457 (w021680 c x f) ≤ N * L

def w041269 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * w627752 F

def w210387 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w168457 y ≤ v023688 m + C * w627752 F

def w452771 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ w168457 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ w627752 F ∧ ∀ x y : 𝓞 F,
  w168457 (x * y) ≤ w168457 x + w168457 y ∧ w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 ∧ w168457 (-x) = w168457 x ∧ 0 ≤ w168457 x ∧
  (y ≠ 0 → w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y) ∧ ht (x : F) ≤ w168457 x ∧
  v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * w168457 x ∧
  (x ≠ 0 → v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, w168457 (n : 𝓞 F) = v023688 n

def w802908 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (w627752 F) * t w

abbrev v409706 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def w101214 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (v409706 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def w740849 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, w363468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : w300491 p (v409706 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := v409706 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
          (w101214 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, w199037 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def v631890 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w627752 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w168457 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ w168457 (w f s i) ≤ ν) ∧
      (∀ f, w168457 (y f) ≤ ν' ∧ w168457 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ w168457 U ≤ N * J ∧ M ≠ 0 ∧
      w168457 M ≤ N * w627752 F ∧ w168457 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + w136331 β a b ≤ v023688 (Algebra.norm ℤ U) + N * w627752 F

abbrev v810589 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev v834387 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def v810589.v796865 {ι φ : Type} (f : φ) (s : Bool) : v810589 ι φ := .inr (.inl (f, if s then 1 else 0))
def v810589.v412643 {σ ν φ : Type} (o : Option σ) : v810589 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def w604323 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : v810589 ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (v810589.v796865 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def w807485 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (num : v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R),
    (IsUnit (w021680 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → w930919 c t Θ 𝒜.W = 0 →
      let D := w021680 c t 𝒜.D
      let β := fun f => w930919 c t Θ (𝒜.β f)
      (IsUnit (w021680 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (v810589.v796865 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (w604323 A x D β 2 true)) ∧
      w021680 c' x den * x (.inl none) ^ e * ∏ f, β f =
        w021680 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * w604323 A x D β 2 true ∧
      (IsUnit (w021680 c' x den) → ∀ w : v834387 ζ φ → R, (∀ l, w021680 c' x den * w l = w021680 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (v810589.v796865 f s) * w930919 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * w604323 A x D β 2 true =
          x (.inr (.inr 0)) * (w604323 A x D β 3 false + w none * w604323 A x D β 2 true))

def w213646 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, w807485 𝒜 A e den cof num

def w914032 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → w807485 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (w080701.w702044 p))
    (c : γ → WittVector p (w080701.w702044 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → w007973 (w080701.w702044 p) n σ) (R : Fin m → φ → w007973 (w080701.w702044 p) n ζ)
      (h : MvPolynomial σ (w080701.w702044 p)), h ≠ 0 → h.totalDegree ≤ e → w199037 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k ∧ 𝒜.w042895 p n c f (Q i) (R i f)) →
    ∀ (τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (v810589.v796865 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', v861911 p _ n (specialize c' den) (fun l => specialize c' (num l)) v810589.v412643 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def w020976 : Prop := w291650 → w922935 → w244667
def w236609 : Prop := v483322 → w389789 → w740849
def w627530 : Prop :=
  w291650 → w244667 → w740849 → w650853 → w798085 → w041269 → w836271
def w266674 : Prop := v483322 → w556778
def w246640 : Prop := w291650 → w556778 → w798085 → w836271 → w845276
def w823393 : Prop := w291650 → w041269 → w210387 → w452771 → v631890
def w550979 : Prop := v483322 → w798085 → w914032
def w492471 : Prop := w291650 → w845276 → v631890 → w213646 → w914032 → w452771 →
  w798085 → v861628 (· = 1)
def w145351 : Prop := w291650 → (w802908 → w041269) ∧ w798085 ∧ w452771
def w504554 : Prop := w291650 → w966260.Core.w198181 → w210387 ∧ w650853

theorem w184462 (w564485 : v483322) (main : w266674) (lattice : w966260.Core.w198181) (w727006 : w291650)
    (w226454 : w802908) (integers : w145351) (w171289 : w504554) (wide : w020976)
    (w691511 : w389789) (algebra : w236609) (w652370 : w627530) (w729032 : w246640) (merge : w823393)
    (w215121 : w213646) (input : w550979) (w119037 : w492471) : w935471 := fun w166170 =>
  let ⟨w392772, bound, denominator⟩ := integers w727006
  let ⟨residue, short⟩ := w171289 w727006 lattice
  w119037 w727006 (w729032 w727006 (main w564485) bound
      (w652370 w727006 (wide w727006 w166170) (algebra w564485 w691511) short bound (w392772 w226454)))
    (merge w727006 (w392772 w226454) residue denominator) w215121 (input w564485 bound) denominator bound

end w439130.V.v801307
