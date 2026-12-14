import P.M61239
import P.M19081

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

variable {n N k : ℕ} {J : Type}

def w530770 (x y : E N) : ℂ := star x ⬝ᵥ y
def w314679 (x : E N) : w427199 N := Matrix.of fun i j => x i * star (x j) / w530770 x x

def w815918 (x u u' : E N) : ℂ := w530770 u' u / w530770 x x - w530770 x u * w530770 u' x / w530770 x x ^ 2

def v078156 (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def v208596 (p : E n → E N) (y : E n) : w427199 n := Matrix.of fun j l => w815918 (p y) (v078156 p y j) (v078156 p y l)
def w250974 (p : E n → E N) (y : E n) (j : Fin n) : ℂ := w530770 (p y) (v078156 p y j) / w530770 (p y) (p y)
def w142141 (p Y : E n → E N) (y : E n) : E n := (fun l => w815918 (p y) (Y y) (v078156 p y l)) ᵥ* (v208596 p y)⁻¹

def w566318 (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def w327731 (G : J → w704041 N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def w478944 (G : J → w704041 N) (ε : M → w427199 N) (c : w289150 n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), w566318 p y ∧ p y ∈ v439092 G ∧ w314679 (p y) = ε (c.symm y) ∧
    ∀ w, w327731 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def w548065 (ε : M → w427199 N) (c : w289150 n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), w566318 p y ∧ w314679 (p y) = ε (c.symm y)

def w826602 (G : J → w704041 N) (ε : M → w427199 N) : Prop := IsEmbedding ε ∧ Set.range ε = w314679 '' v439092 G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → w704041 N) (ε : M → w427199 N) (c : w289150 n M) (p Y : E n → E N) (x : M) : Prop := w660551 c ∧ w478944 G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, w327731 G (p y) (Y y) j + eval (p y) (ξ j) = 0

def w473805 (d : ℕ) (G ξ : J → w704041 N) (ε : M → w427199 N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : w289150 n M) p x, w660551 c → w478944 G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : w289150 n M) p Y x, Loc G ξ ε c p Y x → v113175 μ c (-w142141 p Y) x
end

structure v547096 (d : ℕ) (G : J → w704041 N) (Z : w990568 n) (ε : Z.M → w427199 N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : w826602 G ε
  w499379 : ∀ c : w289150 n Z.M, w660551 c ↔ ∀ x ∈ c.source, ∃ p, w478944 G ε c p x
  metric : ∀ (c : w289150 n Z.M) p x, w660551 c → w478944 G ε c p x → w646849 Z.g c =ᶠ[𝓝 (c x)] v208596 p

structure w127666 (G : E k → J → w704041 N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  w187987 : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  w464246 : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ v439092 (G t) ∩ Ω ∧ w530770 l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, w327731 (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  w069986 : ∀ t ∈ O, ∀ z ∈ v439092 (G t) ∩ Ω, w530770 l z = 1 → L z ∈ D ∧ P (L z, t) = z

def w634080 (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → w704041 N) (Z : E k → w990568 n)
    (_ε : ∀ t, (Z t).M → w427199 N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → w704041 N) (Z : E k → w990568 n) (ε : ∀ t, (Z t).M → w427199 N), w675311.w505523 n d a b U G →
    (∀ t ∈ U, v547096 d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def w313805 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), w566318 p y → (∀ᶠ z in 𝓝 y, w566318 p z) ∧ (v208596 p y).PosDef ∧
  w693941 (v208596 p) (w250974 p) y ∧ (∀ w, w671236 (v208596 p y) w = (w815918 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, w142141 p Y y = w ↔ ∀ u, w815918 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (w142141 p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, v024928 l (fun z => w530770 (p z) (Y z) / w530770 (p z) (p z)) y = ∑ j, w142141 p Y y j * v208596 p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (w142141 p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), w566318 p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → v208596 p y = pull (fderiv ℝ τ y) (v208596 p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → w142141 p' Y' (τ y) = fderiv ℝ τ y (w142141 p Y y))

def w736837 : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → w704041 N) (ε : M → w427199 N) (c c' : w289150 n M)
  (p p' : E n → E N) (x : M), (w478944 G ε c p x → w548065 ε c p x ∧ ∀ᶠ y in 𝓝 (c x), w478944 G ε c p (c.symm y)) ∧
    (w548065 ε c p x → w548065 ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → w478944 G ε c' p' x → w478944 G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def v714409 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), w608761 f y → AnalyticAt ℂ f y

def w170231 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → w704041 N),
  w675311.w505523 n d a b U G → ∀ s ∈ U, ∀ x ∈ v439092 (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), w127666 G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ w530770 l x = 1

def w960306 : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → w704041 N) Ω (D : Set (E n)) O l L P, w127666 G Ω D O l L P →
  D.Nonempty → ∃ A : Set (w427199 N), IsOpen A ∧ ∃ f : w427199 N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → w427199 N), w826602 (G t) ε → ∃ c : w289150 n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = w314679 (P (c x, t)) ∧ w478944 (G t) ε c (fun y => P (y, t)) x

def w938512 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → w704041 N),
  w675311.w505523 n d a b U G → ∀ s ∈ U, ∃ (Z : w990568 n) (ε : Z.M → w427199 N), v547096 d (G s) Z ε

def v947285 : Prop := ∀ (n : ℕ) (Z : w990568 n) (𝓦 : w289150 n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → w660551 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → w608761 (fun y => W' (c' (c.symm y)) - v159054 c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → v113175 μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = v159054 c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', v113175 μ c W x ∧ v113175 μ' c W' x ∧ 𝓦 c (W - W') x) → w148085 (μ - μ'))

def w605949 : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → w704041 N) (Z : w990568 n) (ε : Z.M → w427199 N), v547096 d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : w289150 n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, w473805 (n := n) d G ξ ε μ) ∧
    w473805 (n := n) d G 0 ε 0 ∧ ∀ μ, w473805 (n := n) d G ξ ε μ → w645109 μ ∧ (∀ μ', w473805 d G ξ ε μ' → w148085 (μ - μ')) ∧
      ∀ (a : ℂ) w005195 μ', w473805 d G w005195 ε μ' → w473805 d G (a • ξ + w005195) ε (a • μ + μ')) ∧
  w634080 fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ) ∧
    ∀ (c : w289150 n (Z t).M) (P : E n × E k → E N) x, w660551 c → w478944 (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ v439092 (G q.2)) →
        Loc (G t) (w219778 d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def w366316 : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def w869441 : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure w678736 (G : E k → J → w704041 N) (O : Set (E k)) (Z : E k → w990568 n) (ε : ∀ t, (Z t).M → w427199 N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : w289150 n (Z s).M) (c : ∀ t : O, w289150 n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  w069869 : w660551 c₀
  w499379 : ∀ t, w660551 (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    w478944 (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ w478944 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ v439092 (G q.2)) ∧ w530770 (P (y, s)) (P (φ (y, t), t)) ≠ 0

def w255824 : Prop := w634080 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, w678736 G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def w709329 : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → w704041 N) (Z₀ Z : w990568 n) (ε₀ : Z₀.M → w427199 N) (ε : Z.M → w427199 N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : w427199 N), v547096 d G₀ Z₀ ε₀ → v547096 d G Z ε → (∀ x, ∃ (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M), ∃ p₀ p,
    w660551 c₀ ∧ w660551 c ∧ w478944 G₀ ε₀ c₀ p₀ x ∧ w478944 G ε c p (Φ x) ∧ w530770 (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → w244907 Φ

def w821432 : Prop := w634080 fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', w111623 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' t v - μ)

def w068248 : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → w704041 N) (Z₀ Z : w990568 n) (ε₀ : Z₀.M → w427199 N) (ε : Z.M → w427199 N)
  (g : w427199 N), v547096 d G₀ Z₀ ε₀ → v547096 d G Z ε → g.det ≠ 0 → (∀ x, x ∈ v439092 G₀ ↔ g *ᵥ x ∈ v439092 G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, w844029 Φ ∧ w244907 Φ ∧ ∀ (c : w289150 n Z.M), (w660551 c ↔ w660551 (v037707 Φ c)) ∧
      ∀ p x, w478944 G₀ ε₀ (v037707 Φ c) p x ↔ w478944 G ε c (fun y => g *ᵥ p y) (Φ x)

def w731581 : Prop := w634080 fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → w704041 N) (g : E k → w427199 N) (t v : E k) (Z' : w990568 n)
  (ε' : Z'.M → w427199 N) μ μ', w675311.w505523 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G' y) ↔ g y *ᵥ x ∈ v439092 (G y)) → t ∈ U → v547096 d (G' t) Z' ε' →
  w473805 d (G t) (w219778 d G t v) (ε t) μ → w473805 d (G' t) (w219778 d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    w844029 Φ ∧ w244907 Φ ∧ (∀ x, ∃ c W, v113175 μ c W (Φ x) ∧ v113175 μ₀ (v037707 Φ c) W x) ∧ w148085 (μ₀ - μ')

def w906708 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), w566318 p y → AnalyticAt ℂ Y y →
  w815918 (p y) (fderiv ℂ p y (v034485 (fderiv ℝ (w142141 p Y) y) u)) (fderiv ℂ p y u') =
    w815918 (p y) (Y y - fderiv ℂ p y (w142141 p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def w604607 : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → w704041 N) (Z : w990568 n) (ε : Z.M → w427199 N) μ
  (R ρ : ℝ), v547096 d G Z ε → w473805 d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ v439092 G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (v015178 G ι κ)‖) →
    ∀ x w, w671236 (Z.g x) (v034485 (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * w671236 (Z.g x) w

def w133938 : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → w704041 N) (Z : w990568 n) (ε : Z.M → w427199 N) γ, v547096 d G Z ε →
  w487496 n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, v256876 (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def w943419 : Prop := w634080 fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → w704041 N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), w473805 d (G t) ξ (ε t) μ → (∀ c x, w660551 c → x ∈ c.source → v113175 μ c (w996800 w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, v024928 l (f ∘ c.symm) (c x) = ∑ j, w996800 w c (c x) j * w646849 (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, w909775 (v439092 (G t)) (Y i)) ∧ ∀ x ∈ v439092 (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def v907411 (n d : ℕ) (θ : v821188 N J) : Prop := ∃ (m : ℕ) (Γ : w451715 n (Fin m → ℂ)) (Z : (J → w704041 N) → w990568 n)
  (ε : ∀ G, (Z G).M → w427199 N) (K : ∀ G, v827334 Γ (Z G)), ∀ G, (∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N), v547096 d G Z' ε') →
    v547096 d G (Z G) (ε G) ∧ ∀ r, (K G).v857391 = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] w807669), (K G).P.w012146 b ∧
        ∀ ξ μ, w473805 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (v821038 (w718061 b ((K G).w076561 μ)))

def w380424 (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (w217599 : v821188 N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : v821188 N J), v907411 n d θ → q n N d J θ

def w831864 : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : v821188 N J, v907411 n d θ

def w604217 : Prop := w380424 fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, w675311.w505523 n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ w467075 n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪w456816 d θ G t v, w456816 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪v821038 (θ' t v), v821038 (θ' t w)⟫_ℂ

def w668057 : Prop := w380424 fun n _ d _ _ θ => ∀ a b, ∃ c, w675311.w869881 n d a b c θ

def w368264 : Prop := w380424 fun n _ d _ _ θ => w659242 n d 1 0 θ

structure w280261 : Prop where
  w214124 : w313805
  w778853 : w736837
  w468464 : w170231
  w441309 : w960306
  w803503 : v714409 → w313805 → w736837 → w170231 → w960306 → w938512
  w544509 : v714409 → v947285
  w864864 : w313805 → w736837 → w170231 → w960306 → v947285 → w605949
  w854356 : w366316
  w002806 : w869441
  w342249 : w313805 → w736837 → w170231 → w960306 → w366316 → w869441 → w255824
  w358809 : w313805 → w736837 → w709329
  w928675 : w313805 → w736837 → v947285 → w605949 → w255824 → w709329 → w821432
  w082748 : w736837 → w709329 → w068248
  w502780 : w313805 → w736837 → w170231 → w960306 → v947285 → w605949 → w068248 → w731581
  w769078 : w313805 → w906708
  w286417 : w313805 → w906708 → w604607
  w781470 : w736837 → w133938
  w308390 : v714409 → w313805 → w736837 → w170231 → w960306 → w943419
  w688618 : w613263 → w820133 → w012867 → w605949 → w831864
  w942975 : w012867 → w036057 → w938512 → w605949 → w821432 → w604217
  w887316 : w012867 → w775204 → w590136 → w223993 → w938512 → w605949 → w731581 → w604607 → w604217 → w668057
  w564252 : w162955 → w313805 → w938512 → w605949 → w133938 → w943419 → w368264
  w725849 : v714409

theorem w280261.v080706 (R : w280261) (ge : w613263) (hg : w590136) (w592866 : w223993) (om : w820133)
    (of : w012867) (w354858 : w775204) (w243276 : w036057) (w163234 : w162955) : w675311.w023567 1 0 := by
  intro N n d J _
  have w041592 := R.w725849
  have co := R.w544509 w041592
  have w855738 := R.w803503 w041592 R.w214124 R.w778853 R.w468464 R.w441309
  have w161593 := R.w864864 R.w214124 R.w778853 R.w468464 R.w441309 co
  have cl := R.w358809 R.w214124 R.w778853
  obtain ⟨θ, hθ⟩ := R.w688618 ge om of w161593 n N d J
  obtain ⟨c, hc⟩ := R.w887316 of w354858 hg w592866 w855738 w161593 (R.w502780 R.w214124 R.w778853 R.w468464 R.w441309 co w161593 (R.w082748 R.w778853 cl)) (R.w286417 R.w214124 (R.w769078 R.w214124))
    (R.w942975 of w243276 w855738 w161593 (R.w928675 R.w214124 R.w778853 co w161593 (R.w342249 R.w214124 R.w778853 R.w468464 R.w441309 R.w854356 R.w002806) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.w564252 w163234 R.w214124 w855738 w161593 (R.w781470 R.w778853) (R.w308390 w041592 R.w214124 R.w778853 R.w468464 R.w441309) n N d J θ hθ⟩

end w675311.w776185
