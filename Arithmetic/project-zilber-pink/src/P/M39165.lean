import P.M04412
import P.M26770

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959
open w351061 (ht)
open w439130.w966260.Core (v827334)
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.v756704 (v943885 w787351)
open w439130.V.w618655 (v992012 w674945 w332159)
open Fintype (card)

def w649349 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    w067547 B F ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → w021680 c t 𝒜.D ≠ 0 → w930919 c t ϑ 𝒜.W = 0 → (∀ f, w930919 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (w930919 c t ϑ (𝒜.z (b w) i) / w021680 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (w930919 c t ϑ (𝒜.z (a v) i) / w021680 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b →
    w739731 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def w457236 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I →
    𝒜.w026080 I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → w618655.v477383.w420545 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ w649349 𝒜 I e (G g) δ C r ρ

def w016928 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), w067547 (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) → M ≠ 0 → w370835 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), IsUnit (σ M) ∧ k < p ∧
      w546075 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def w682094 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → v992012 g den → (∀ l, v992012 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w505932 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * w370835 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k < p → IsUnit (s M) →
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w066775 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → v992012 g den → (∀ l, v992012 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w505932 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ w370835 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k < p → IsUnit (s M) →
      v861911 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w369845 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, w168457 (y i) ≤ Y) →
    L + Y + C * w697787 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * w697787 F ∧
      w168457 (t b) ≤ 2 * Real.log w ∧ w168457 (v b i) ≤ 2 * Real.log w

def w615660 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (v608917 p)) (num : β → MvPolynomial α (v608917 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → w363468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : v409706 α β μ → v608917 p,
      w546075 p n 3 k' x (w101214 den num e E mon) (w632513 u) (w001111 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def w583528 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w697787 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w168457 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ w168457 (w f s i) ≤ ν) ∧
      (∀ f, w168457 (y f) ≤ ν' ∧ w168457 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ w168457 U ≤ N * J ∧ M ≠ 0 ∧
      w168457 M ≤ N * w697787 F ∧ w168457 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + w136331 β a b / finrank ℚ F ≤ w370835 U + N * w697787 F

def w675986 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, w618655.v477383.w216022 g' κ) → w787351 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
      w067547 (G g') F ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
      (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b → w739731 e (r * J) t

def w731413 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), w067547 (G g') F ≤ ρ * J →
      w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        w739731 e (r * J) t

def w080762 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.v961944 I → v748001.w754724 E τ → v748001.v696127 𝒜 M τ ℬ →
    w649349 ℬ I e B δ C r ρ → w649349 𝒜 I e B δ C r ρ

def w225484 : Prop := w155274 → ∀ G G', w618655.Lift G G' → w984917 G → w016928 G'
def w451143 : Prop := w643609 → w407550 → ∀ G G', w618655.Lift G G' → w369845 G'
def w487287 : Prop := v483322 → ∀ G G', w618655.Lift G G' → w615660 G'
def w542569 : Prop := w155274 → w668615 → ∀ G G', w618655.Lift G G' → w016928 G → w615660 G →
  w369845 G → w618655.v477383.w709533 G → w682094 G'
def w059584 : Prop := w155274 → ∀ G G', w618655.Lift G G' → w618655.v477383.w338079 G →
  w618655.v477383.w709533 G → w682094 G → w066775 G'
def w546717 : Prop := w610532 → w224522 → w017911 → ∀ G G', w618655.Lift G G' → w583528 G'
def w467986 : Prop := w155274 → w053831 → ∀ G G', w618655.Lift G G' → w066775 G → w583528 G →
  w618655.v477383.w341158 G → w618655.v477383.w825353 G → w332159 G → w457236 G' (· = 1)
def w633369 : Prop := w155274 → w080762 → ∀ G G', w618655.Lift G G' → w618655.v477383.w029875 G →
  w618655.v477383.w923546 G → w618655.v477383.w780614 G → w457236 G (· = 1) →
  w457236 G' fun _ => True
def w326947 : Prop := w155274 → ∀ G G', w618655.Lift G G' → w618655.v477383.w432690 G →
  w618655.v477383.w746291 G → w618655.v477383.w018133 G → (w457236 G fun _ => True) → w675986 G'
def w682526 : Prop := w155274 → w915604 → ∀ G G', w618655.Lift G G' → w618655.v477383.w967666 G →
  w675986 G → w731413 G'

end w439130.w906888.w487073.w451509
