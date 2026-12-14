import P.M32675
import P.M93258
import P.M61831

set_option autoImplicit false
noncomputable section
namespace w957154.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial w957154.K w955610
open scoped NNReal ENNReal
open Function (Injective update)
open w447820.w488775 (w142202 w664428 w964983)
open w265859.w056596 (E w265480 v439092)

section w395860
variable {ι : Type} [Fintype ι] {k : ℕ}
def v973332 (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ w142202 p | eval x σ ≠ 0}
def w534867 (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def v187697 (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def w151962 (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := w027524 D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, w534867 Z P → w534867 (γ '' D) P
def w435135 (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * v208596 x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, v783589 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, w027524 D γ Z → w119390 D (u ∘ γ) (w · ∘ γ)
def w931492 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, w534867 Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, w151962 Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = w845128 D (u · ∘ γ) A
def w317680 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (w931492 Z u)
def w392597 {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, w534867 Z' P → w534867 (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def w962180 (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def v276258 (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ w142202 p | x o = 1}
def w996845 (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end w395860
def w572055 (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), v973332 k Z → P k Z

def w252930 : Prop := (w572055 fun {ι _} k Z => (∀ P, w534867 Z P → v973332 k (v187697 Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ w142202 p ∧ w664428 p ⊥ (ev (μ := Fin k) y) N w ∧
    w534867 Z (bind₁ y w) ∧ v187697 (w142202 p) (bind₁ y w) ⊆ Z ∧ (∀ P, w534867 Z P ↔ P ∉ p) ∧ ∀ x ∈ w142202 p, v208596 x ≤ C * v208596 (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), w996845 r p o → v973332 r (v276258 p o) ∧ ∀ m P, P.IsHomogeneous m → (w534867 (v276258 p o) P ↔ P ∉ p)
def w911734 : Prop := w572055 fun _ Z => ∀ P, w534867 Z P → Z ⊆ closure (v187697 Z P) ∧ ∃ w, w534867 Z w ∧ P ∣ w ∧ IsPreconnected (v187697 Z w)
def w451202 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), w435135 Z u → w435135 Z v → w435135 Z (fun x => u x + c * v x + a) ∧ w435135 Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → w435135 Z (v642264 ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, w435135 Z (u l) ∧ v783589 fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, w027524 D γ Z → w236753 D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → w435135 Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, w027524 D γ Z → v364617 D (u · ∘ γ)
def w635875 : Prop := w572055 fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → w931492 Z u (w317680 Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → w534867 Z Q → m Zᶜ = 0 →
  (∀ P, w534867 Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, w151962 Z D γ → MapsTo γ D (v187697 O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def w352884 : Prop := w572055 fun {ι _} k Z => ∀ p y N w, p.IsPrime → w664428 p ⊥ (ev (μ := Fin k) y) N w → Z = v187697 (w142202 p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, w435135 Z (u i) ∧ w435135 Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → w317680 Z u K = w317680 Z u' K
def w261464 : Prop := w572055 fun k Z => ∀ u u' : Fin k → _, (∀ i, w435135 Z (u i) ∧ w435135 Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  w317680 Z u univ ≤ w317680 Z u' univ ∧ w317680 Z u' univ ≠ ⊤
def w975152 : Prop := w572055 fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), w435135 Z u → w435135 Z u' → w435135 Z a → w435135 Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (w317680 Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (w317680 Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (w317680 Z fun _ : Fin k => u').real univ
def w412175 : Prop := w572055 fun k Z => w572055 fun j Z' => ∀ π, w392597 Z π Z' → (∀ (D : Set (E k)) γ, w151962 Z D γ → (∀ z ∈ D, v857391 (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, v857391 (π ∘ γ) z = j) ∧
  (j = k → (∀ P, w534867 Z P → ∃ Q, w534867 Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ w534867 Z' Q ∧ ∀ y ∈ v187697 Z' Q, {x ∈ Z | π x = y}.encard = N)
def w216344 : Prop := w572055 fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), v973332 k Z' → w392597 Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂w317680 Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂w317680 Z' u
def w184742 : Prop := w572055 fun k Z => w572055 fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), v973332 k Z₀ → w392597 Z π Z' → w392597 Z π₀ Z₀ →
  (w317680 Z (fun i => if i ∈ s then v208596 ∘ π else v208596 ∘ π₀) = 0 ↔ j < s.card)
def w804172 : Prop := ∀ (T : w911996 ℂ) G, w265480 T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (v439092 T) → w435135 Z (G ∘ ev q)

variable (S : w911996 ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def v665522 (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (w317680 (v276258 p o) (fun _ : Fin r => G) univ)⁻¹ • w317680 (v276258 p o) fun _ : Fin r => G
def v688623 (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := w962180 o (S.v987712^[n] x)
def w992674 (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  w152664 univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (v665522 S G o r p).map (v688623 S o n)) (v665522 S G o (S.n - 1) S.I)
def w380327 {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := w964983 s c e ∧
  ∀ w ∈ ball c e, s w ∈ v276258 p o ∧ v688623 S o n (s w) o = 1 ∧ l (v688623 S o n (s w)) = w ∧ ‖v688623 S o n (s w)‖ ≤ C
def w744042 : Prop := ∀ (S : w911996 ℂ) G o r p, w265480 S G → S.I ≤ p → w996845 r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ v276258 p o | v688623 S o n x o = 1 ∧ l (v688623 S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (v665522 S G o r p).real {x | v688623 S o n x o = 1 ∧ ‖v688623 S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, w380327 S o p n l (l (v688623 S o n x)) e C s ∧ s (l (v688623 S o n x)) = x} ≤ ε
def w606974 : Prop := ∀ (S : w911996 ℂ) o r p, S.I ≤ p → w996845 r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ w664428 p ⊥ (fun x => (Fin.cons (S.v987712^[n] x o) (g (S.v987712^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ w142202 p, S.v987712^[n] x o = 0 → g (S.v987712^[n] x) ∘ φ = 0 → x = 0
def w951829 : Prop := w572055 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → w534867 Z b →
  w392597 (v187697 Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, w534867 Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ w385141 : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (w385141 v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ v187697 Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (w385141 v P)
def w858447 : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def w786356 {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def w745613 : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (w786356 φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖w786356 φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖w786356 φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖w786356 φ c v j‖ ≤ t ^ j) → ∃ ψ, w964983 ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def w117227 {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖w786356 (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def w020806 {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def w785269 : Prop := w572055 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  w534867 Z b → w392597 (v187697 Z b) (w020806 (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), w534867 Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, w435135 (v187697 Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ v187697 Z δ, A J x ≤ c * m * v208596 x + C) ∧ ∀ x ∈ v187697 Z δ, ∀ t ≥ (1 : ℝ),
      (w117227 Z (w020806 (q ∘ φ) b) (fun x => Sum.elim x (w020806 q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → w117227 Z (w020806 (q ∘ φ) b) (fun x => Sum.elim x (w020806 q b x)) t x)
def w576432 : Prop := w572055 fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (w317680 Z fun _ : Fin k => v208596 ∘ w020806 q b) ≤ ∑ φ : Fin k ↪ μ, w317680 Z fun i x => ‖w020806 q b x (φ i)‖ ^ 2
def w193504 : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), w996845 r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → w664428 p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ w142202 p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → w392597 (v187697 (v276258 p o) b) (w020806 (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ v187697 (v276258 p o) b | w020806 (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ v187697 (v276258 p o) b | w020806 (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖w020806 q b x‖ ≤ R ∧
      ¬ w117227 (v276258 p o) (w020806 (q ∘ φ) b) (fun x => Sum.elim x (w020806 q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def w612151 : Prop := w018890 → w961900 → w218758 → w252930 → w451202 → w635875 → w261464 → w975152 → w216344 → w184742 → w804172 → w606974 → w745613 → w785269 → w576432 → w193504 → w744042

def w832396 : Prop := ∀ (S : w911996 ℂ) G o, w265480 S G → X o ∉ S.I → MeasurePreserving (v688623 S o 1) (v665522 S G o (S.n - 1) S.I) (v665522 S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (v665522 S G o (S.n - 1) S.I) ∧ ∀ N e, w447820.w488775.w775528 S N e → N = S.d ^ S.n
def w363160 : Prop := w447820.w488775.w189009 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, w447820.w488775.w151962 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ w447820.w488775.w931005 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.v987712^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.v987712^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.v987712^[k] (σ j z) - S.v987712^[k] (σ j a)‖ ≤ ε)

end w957154.Z
