import P.M20449
import P.M91874
import P.M94713

noncomputable section

open MvPolynomial Topology w341306 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace w675311.w776185
open w341306.w776185

variable {n m r N : ℕ}

def v569708 (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def v804236 (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def w625473 {X : w990568 n} {Y : w990568 (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → w289150 n X.M) (c' : w289150 (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = v569708 fun i => c i (π y i)

structure w039256 (X : w990568 n) (Y : w990568 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  w528749 : ∀ y, w625473 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, w671236 (Y.g y) w = ∑ i, w671236 (X.g (π y i)) (v804236 w i)

def w910573 {Z : w990568 m} {X : w990568 n} (ψ : Z.M → X.M) (c : w289150 m Z.M) (c' : w289150 n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def w863118 {Z : w990568 (r * n)} {X : w990568 n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : w289150 (r * n) Z.M) (c' : Fin r → w289150 n X.M) (f : E (r * n) → ℂ), w660551 c ∧ z ∈ c.source ∧ w608761 f (c z) ∧
    (∀ i, w660551 (c' i) ∧ ψ i z ∈ (c' i).source ∧ w608761 (w910573 (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), w229792 Ω c y = f y * (v511422 (fderiv ℝ (fun y => v569708 fun i => w910573 (ψ i) c (c' i) y) y)).det

def w455481 {Z : w990568 m} {X : w990568 n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  w645109 ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, v113175 μ c W z ∧ ∀ i, ∃ c' W', v113175 ν c' W' (ψ i z) ∧
    w608761 (fun y => w255332 c' (w910573 (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (w910573 (ψ i) c c') y (W y) +
      W' (w910573 (ψ i) c c' y)) (c z)

def w990445 (Z : w990568 n) (g : Z.M → w427199 n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, w660551 c ∧ x ∈ c.source ∧ w693941 (w646849 g c) θ (c x)
abbrev w990568.v382633 (Z : w990568 n) (g : Z.M → w427199 n) (h : w990445 Z g) : w990568 n := { Z with g := g, pos := h.1, w250974 := h.2 }

def w458788 {Z₀ Z : w990568 n} (g₀ : Z₀.M → w427199 n) (g : Z.M → w427199 n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M), w660551 c₀ → w660551 c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (w930615 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), w693941 (w646849 g₀ c₀) w930615 (c₀ x) ∧ w693941 (w646849 g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ w959177 η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (w833574 j ∘L v159054 c₀ (v037707 Φ c) y) - ∑ j, w930615 y j • w833574 j + fderiv ℝ ψ y

def v436660 {Z : w990568 n} (e : Z.M → w427199 N) (c : w289150 n Z.M) (q : E n → E N) (x : Z.M) : Prop := w660551 c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ w314679 (q y) = e (c.symm y)
def w365094 {Z : w990568 n} (e : Z.M → w427199 N) (γ : Z.M → w427199 n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : w289150 n Z.M, w660551 c → x ∈ c.source → ∃ q, v436660 e c q x) ∧
  ∀ c q x, v436660 e c q x → w646849 γ c =ᶠ[𝓝 (c x)] v208596 q ∧ w693941 (w646849 γ c) (w250974 q) (c x)

def v827334.v500975 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n} (K : v827334 G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => w718061 b (K.w076561 μ)).prod *ᵥ co b (K.top Ω)

def w095059 : Prop := ∀ (n r : ℕ) (X : w990568 n), ∃ (Y : w990568 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), w039256 X Y π
def w353424 : Prop := ∀ (n r : ℕ) (X : w990568 n) (Y : w990568 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), w039256 X Y π →
  (∀ c : Fin r → w289150 n X.M, (∃ c', w625473 π c c') ∧ ∀ c', w625473 π c c' → (∀ i, w660551 (c i)) → w660551 c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = v569708 (fun i => toP (c i) (c i (π y i)) (v804236 w i)) ∧
      w255332 c' (c' y) w = v569708 fun i => w255332 (c i) (c i (π y i)) (v804236 w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → w289150 n X.M) c' (W : Fin r → E n → E n) y, w625473 π c c' → (∀ i, v113175 ν (c i) (W i) (π y i)) →
      v113175 ν' c' (fun z => v569708 fun i => W i (v804236 z i)) y) ∧
    ∀ a : ℝ, (∀ x w, w671236 (X.g x) (v034485 (ν x) w) ≤ a ^ 2 * w671236 (X.g x) w) →
      ∀ y w, w671236 (Y.g y) (v034485 (ν' y) w) ≤ a ^ 2 * w671236 (Y.g y) w

def w370167 : Prop := ∀ (n : ℕ) (Z X : w990568 n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ w608761 (v807956 ψ c c') (c z) ∧ w608761 f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), w229792 Ω c y = f y * (v511422 (fderiv ℝ (v807956 ψ c c') y)).det) →
    ∃ F, v607959 ψ F ∧ Ω = fun z => F z * (v511422 (v797047 ψ z)).det

def w883078 : Prop := ∀ (n : ℕ) (g : E n → w427199 n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), w608761 τ y₀ →
  w693941 g θ (τ y₀) → w693941 (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* v511422 (fderiv ℝ τ y)) y₀
def w790365 : Prop := ∀ (n : ℕ) (Z X : w990568 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), v607959 ψ F →
  (∀ ε > (0 : ℝ), w990445 Z fun z => pull (v797047 ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (v797047 ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def w480528 : Prop := w170443 fun n _ _ _ _ G Z K => ∀ (g : Z.M → w427199 n) (h : w990445 Z g) (K' : v827334 G (Z.v382633 g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.v382633 g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.w012146 b → K'.P.w012146 b' → v256876 (n := n) Ω → (∀ μ ∈ l, w645109 μ ∧ w654877 (w718061 b K.P.T) (w718061 b (K.w076561 μ)) (-2)) →
      w142498 (K.v500975 b l Ω) ≤ w142498 (K'.v500975 b' l Ω)

def w468015 : Prop := w155838 fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : w990568 n) (K : v827334 G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    v607959 ψ F → K.P.w012146 b → (∀ q ∈ l, w371575 ψ q.1 q.2 ∧ w654877 (w718061 b K.P.T) (w718061 b (K.w076561 q.1)) (-2) ∧
      ∀ x w, w671236 (X.g x) (v034485 (q.2 x) w) ≤ a ^ 2 * w671236 (X.g x) w) →
      w142498 (K.v500975 b (l.map Prod.fst) fun z => F z * (v511422 (v797047 ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * w142498 (K.v500975 b [] fun z => F z * (v511422 (v797047 ψ z)).det)
def w512361 : Prop := ∀ (n r m : ℕ) (G : w451715 (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : w990568 (r * n)) (X : w990568 n)
  (K : v827334 G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), w863118 ψ Ω → K.P.w012146 b →
    (∀ i, w455481 ψ (μ i) (ν i) ∧ w654877 (w718061 b K.P.T) (w718061 b (K.w076561 (μ i))) (-2) ∧
      ∀ x w, w671236 (X.g x) (v034485 (ν i x) w) ≤ a ^ 2 * w671236 (X.g x) w) →
      w142498 (K.v500975 b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * w142498 (K.v500975 b [] Ω)

def w015866 : Prop := w424814 fun n _ _ _ _ _ Z₀ Z K₀ K Φ => w244907 Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → w427199 n) (γ : Fin r → Z.M → w427199 n),
  (∀ i, w458788 (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def w916737 : Prop := ∀ (n N : ℕ) (Z : w990568 n) (e : Z.M → w427199 N), (∀ x, ∃ c q, v436660 e c q x) → ∃ γ, w365094 e γ
def w680154 : Prop := ∀ (n N : ℕ) (Z₀ Z : w990568 n) (e₀ : Z₀.M → w427199 N) (e : Z.M → w427199 N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  w365094 e₀ γ₀ → w365094 e γ → w826695 Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → w458788 γ₀ γ Φ

def w500002 : Prop := w155838 fun n _ _ _ _ G => ∀ Z₀ : w990568 n, w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n) Φ μ 𝓢,
  w111623 O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : v827334 G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.w012146 b → ∀ v,
    w654877 (w718061 b K.P.T) (w718061 b (K.w076561 (μ t v))) (-2)
def w415922 : Prop := w859573 fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  v788731 (fun t => w142498 (x (s + t • w))) 0 (-(w142498 (θ s w *ᵥ x s) / w142498 (x s)))

def w922719 : Prop := ∀ (n : ℕ) (Z : w990568 n) (γ : Z.M → w427199 n),
  (∀ x, ∃ c : w289150 n Z.M, w660551 c ∧ x ∈ c.source ∧ ContinuousAt (w646849 γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def w355541 : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), w566318 p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, w314679 (q z) = w314679 (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => w142141 p (fun _ => q z) (τ z)) y)

def w286818 : Prop := w170443 fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, v256876 (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : w289150 n Z.M, w660551 c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, w229792 Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def w496935 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → w704041 N),
  w675311.w505523 n d a b U G → ∀ y ∈ U, ∀ x ∈ v439092 (G y), ∀ v ν, (∀ j, w327731 (G y) x ν j + eval x (w219778 d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ v439092 (G (y + t • v))

def w889430 : Prop := ∀ (N : ℕ) (J : Type) (G : J → w704041 N) (x : E N), (w662836 (gen G) (RingHom.id ℂ) x ↔ x ∈ v439092 G) ∧
  (x ∈ v439092 G → ∀ w, w ∈ w675311.v466447 (gen G) (RingHom.id ℂ) x ↔ w327731 G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → w314679 (a • x) = w314679 x) ∧
  (x ≠ 0 → ContinuousAt w314679 x ∧ w530770 x x ≠ 0 ∧ ∀ z, z ≠ 0 → (w314679 x = w314679 z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (w314679 x * w314679 z) ≠ 0 ↔ w530770 x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ v439092 G → w327731 G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ v439092 G ∧ ∀ w, w327731 G (a • x) w = 0 ↔ w327731 G x w = 0

def w146681 : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => w815918 (x i) (A i a) (A i b)).det.re

def w908344 : Prop := w634080 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, w678736 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, w678736 G O Z ε s Φ D c₀ c φ P → v547350 O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, w244907 (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' t v - μ)

structure w042025 : Prop extends w240972 where
  (w638856 : w512361) (w348495 : w015866) (w548382 : w916737) (w491482 : w680154) (w161335 : w500002) (w805104 : w415922) (w624980 : w922719)
  (w237851 : w355541) (w969087 : w286818) (w740907 : w496935) (w453604 : w889430) (w457163 : w146681) (w249953 : w908344) (w916073 : w317489)

structure w692077 : Prop where
  w413276 : v285448 → w095059
  w565278 : v285448 → w353424
  w904834 : v285448 → v714409 → w370167
  w261417 : w056416 → w883078
  w869872 : v285448 → w750898 → w883078 → w922719 → w790365
  w036596 : w623878 → w922719 → w480528
  w419764 : w623878 → w750898 → w108405 → w790365 → w480528 → w468015
  w638856 : v285448 → w750898 → w095059 → w353424 → w370167 → w468015 → w512361
  w348495 : w623878 → w496871 → w480528 → w922719 → w015866
  w548382 : w240972 → w889430 → w916737
  w491482 : w240972 → w889430 → w680154
  w161335 : w623878 → w112862 → w357411 → w036057 → w500002
  w805104 : w804453 → w285585 → w415922
  w624980 : v285448 → w922719
  w237851 : w313805 → w889430 → w355541
  w969087 : v285448 → w286818
  w740907 : w170231 → w889430 → w496935
  w453604 : w889430
  w457163 : w804453 → w146681
  w249953 : w240972 → w908344

theorem w692077.v651521 (R : w692077) (o : w240972) (w138154 : w750898) (ol : w108405) (w628036 : w496871) (w871141 : w112862)
    (w457948 : w357411) (w398810 : w285585) (w093127 : w317489) : w042025 :=
  have h : w623878 := o.tov426013.tow623878
  have c : v285448 := h.tov285448
  have w694181 := R.w624980 c
  have w330112 := R.w036596 h w694181
  ⟨o, R.w638856 c w138154 (R.w413276 c) (R.w565278 c) (R.w904834 c o.w725849) (R.w419764 h w138154 ol (R.w869872 c w138154 (R.w261417 c.tow056416) w694181) w330112), R.w348495 h w628036 w330112 w694181,
    R.w548382 o R.w453604, R.w491482 o R.w453604, R.w161335 h w871141 w457948 o.w032855, R.w805104 o.w064955 w398810, w694181, R.w237851 o.w214124 R.w453604, R.w969087 c, R.w740907 o.w468464 R.w453604,
    R.w453604, R.w457163 o.w064955, R.w249953 o, w093127⟩

end w675311.w776185
