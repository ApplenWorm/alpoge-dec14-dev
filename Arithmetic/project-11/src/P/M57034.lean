import P.M45421
import P.M70909

noncomputable section
namespace w403962.w003258

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module _root_.w351061
    w487073.v801307
open Fintype (card)
variable (G : ℕ → ℕ)

def w080016 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : w413887 γ ι ζ φ) : Prop :=
  w439130.V.w618655.v992012 g 𝒜.D ∧ w439130.V.w618655.w596923 g 𝒜.W ∧
    (∀ f i, w439130.V.w618655.w596923 g (𝒜.z f i)) ∧ ∀ f, w439130.V.w618655.w596923 g (𝒜.β f)

def w649349 {γ σ ν ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → w002467 c t 𝒜.D ≠ 0 → w678977 c t ϑ 𝒜.W = 0 →
      (∀ f, w678977 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (w678977 c t ϑ (𝒜.z (b w) i) / w002467 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (w678977 c t ϑ (𝒜.z (a v) i) / w002467 c t 𝒜.D) ≤ 1) →
      δ * J ≤ w136331
          (fun f => w678977 c t ϑ (𝒜.β f) / w002467 c t 𝒜.D) a b →
      w764877 e (r * J) fun l => t (.inl l)

def _root_.w439130.V.w618655.v477383.w457236 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.w940079 I → 𝒜.w026080 I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    w080016 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ w649349 𝒜 I d e δ C r ρ

def w338079 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → w759676.w128597 p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  w138391 p K n den num e u τ γ κ k →
    w363468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def w682094 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  w439130.V.w618655.v992012 g den →
  (∀ l, w439130.V.w618655.v992012 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * w439130.v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w759676.w128597 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    w655542 κ (r * J) fun i => z (.inl (e i))

def w047292 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  w439130.V.w618655.v992012 g den →
  (∀ l, w439130.V.w618655.v992012 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ w439130.v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w138391 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    w655542 κ (r * J) fun i => z (.inl (e i))

def w876456 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    w439130.v896959.w627752 F ≤ ρ * J → (∀ l, w439130.v896959.w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w439130.v896959.w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → w439130.v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) ∧
      ∀ Q ∈ w439130.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def w627133 : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (w759676.w330045 K n ι)) (g : w759676.w330045 K n ι)
  (h ℓ t w v : Fin d → w759676.w330045 K n ι), g ∈ w271546 p _ K 1 c →
  (∀ i, h i ∈ w271546 p _ K 1 c ∧ ℓ i ∈ w271546 p _ K 1 c ∧ t i ∈ w271546 p _ K 1 c ∧ w i ∈ w271546 p _ K 1 c ∧
    v i ∈ w271546 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → w759676.w330045 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ w271546 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * w271546 p _ K 1 k

def w854760 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, w439130.v896959.w168457 (y i) ≤ Y) → L + Y + C * w439130.v896959.w627752 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, w439130.v896959.w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      w439130.v896959.w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w439130.v896959.w627752 F ∧
      w439130.v896959.w168457 (t b) ≤ 2 * Real.log w ∧ w439130.v896959.w168457 (v b i) ≤ 2 * Real.log w

def w709533 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    w439130.V.w618655.v992012 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, w439130.v896959.w168457 (c j) ≤ L) →
    (∀ a, w439130.v896959.w168457 ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, w439130.v896959.w168457 (x l) ≤ L) → w439130.v896959.w168457 (w002467 c x f) ≤ G g * L

def w973198 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w439130.v896959.w168457 y ≤ w439130.v023688 m + G (finrank ℚ F) * w439130.v896959.w627752 F

def w615660 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : w195809 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, w363468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : w300491 p (w195809 α β μ × Fin d) K,
      (∀ Q ∈ w439130.null (ι := w195809 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => w317477 p (fun _ : w195809 α β μ × Fin d => n) K (l, q.2))
          (w101214 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, w199037 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def w583528 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w439130.v896959.w627752 F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w439130.v896959.w168457 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ w439130.v896959.w168457 (w f s i) ≤ ν) ∧
      (∀ f, w439130.v896959.w168457 (y f) ≤ ν' ∧ w439130.v896959.w168457 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      w439130.v896959.w168457 U ≤ N * J ∧ M ≠ 0 ∧
      w439130.v896959.w168457 M ≤ N * w439130.v896959.w627752 F ∧ w439130.v896959.w168457 μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + w136331 β a b ≤ w439130.v023688 (Algebra.norm ℤ U) + N * w439130.v896959.w627752 F

def w341158 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : w413887 γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → w080016 g 𝒜 →
  ∃ den cof num, w439130.V.w618655.v992012 (G g) den ∧ w439130.V.w618655.v992012 (G g) cof ∧
    (∀ l, w439130.V.w618655.v992012 (G g) (num l)) ∧ w807485 𝒜 A e den cof num

def w825353 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  w807485 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → w080016 g 𝒜 →
  w439130.V.w618655.v992012 g den → w439130.V.w618655.v992012 g cof →
  (∀ l, w439130.V.w618655.v992012 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (w080701.w702044 p))
    (c : γ → WittVector p (w080701.w702044 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → w759676.w330045 (w080701.w702044 p) n σ)
      (R : Fin m → φ → w759676.w330045 (w080701.w702044 p) n ζ)
      (h : MvPolynomial σ (w080701.w702044 p)), h ≠ 0 → h.totalDegree ≤ e →
      w199037 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ w271546 p _ _ 1 k ∧
      ∀ f, R i f ∈ w271546 p _ _ 1 k ∧ 𝒜.w215566 p n c f (Q i) (R i f)) →
    ∀ (τ : w033810 (σ ⊕ ν) φ ⊕ w658867 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (w033810.v796865 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      w138391 p _ n (specialize c' den) (fun l => specialize c' (num l)) w033810.v412643
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def w650997 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w772351 G →
    w876456 G'
def w898324 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w627133 G'
def w662345 : Prop := w759676.w025335 → ∀ G G', w439130.V.w618655.Lift G G' →
    w627133 G → w615660 G'
def w360748 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w709533 G'
def w162428 : Prop := w198181 → ∀ G G', w439130.V.w618655.Lift G G' →
  w973198 G' ∧ w854760 G'
def w972461 : Prop := w911012 → ∀ G G', w439130.V.w618655.v383889 1 G G' →
    w876456 G → w615660 G → w854760 G →
    w709533 G → w682094 G'
def w792984 : Prop := w759676.w025335 → ∀ G G', w439130.V.w618655.Lift G G' →
    w338079 G'
def w403886 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w338079 G →
    w709533 G → w682094 G → w047292 G'
def w465750 : Prop := w911012 → w960397 → ∀ G G', w439130.V.w618655.Lift G G' →
    w973198 G → w583528 G'
def w089648 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w341158 G'
def w115130 : Prop := w759676.w025335 → ∀ G G', w439130.V.w618655.Lift G G' →
    w709533 G → w825353 G'
def w884190 : Prop := w960397 → ∀ G G', w439130.V.w618655.Lift G G' →
    w047292 G → w583528 G → w341158 G → w825353 G →
    w709533 G → w439130.V.w618655.w332159 G → w439130.V.w618655.v477383.w457236 G' (· = 1)

end w403962.w003258
