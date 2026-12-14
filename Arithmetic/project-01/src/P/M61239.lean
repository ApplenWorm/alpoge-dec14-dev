import P.M47487

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

variable {n : ℕ}

abbrev w289150 (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section w874488
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def v159054 (c c' : w289150 n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : w289150 n M) (y : E n) : E n →L[ℝ] E n := v159054 c (chartAt (E n) (c.symm y)) y
def w255332 (c : w289150 n M) (y : E n) : E n →L[ℝ] E n := v159054 (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def w091285 (c : w289150 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (v159054 c (chartAt (E n) x₀) (c x)).det
def w660551 (c : w289150 n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def w646849 (g : M → w427199 n) (c : w289150 n M) (y : E n) : w427199 n := pull (toP c y) (g (c.symm y))
def w996800 (w : M → E n) (c : w289150 n M) (y : E n) : E n := w255332 c y (w (c.symm y))
def w225892 (μ : M → E n →L[ℝ] E n) (c : w289150 n M) (y : E n) : E n →L[ℝ] E n := w255332 c y ∘L μ (c.symm y) ∘L toP c y
def w959177 (η : M → E n →L[ℝ] ℂ) (c : w289150 n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def w229792 (Ω : M → ℂ) (c : w289150 n M) (y : E n) : ℂ := (v511422 (toP c y)).det * Ω (c.symm y)

def w789560 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : w289150 n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, w660551 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def w693941 (g : E n → w427199 n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, v024928 k (fun z => θ z j) y = g y j k ∧ w044465 k (fun z => θ z j) y = w044465 j (fun z => θ z k) y

def v256876 (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : w289150 n M, w660551 c ∧ x ∈ c.source ∧ w608761 (w229792 Ω c) (c x)

def v113175 (μ : M → E n →L[ℝ] E n) (c : w289150 n M) (W : E n → E n) (x : M) : Prop := w660551 c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ v034485 (w225892 μ c y) = v034485 (fderiv ℝ W y)

def w645109 (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, v113175 μ c W x
def w148085 (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, v113175 μ c (w996800 w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

def w451715.rep (u : M → V) (c : w289150 n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def w451715.w745287 (a : M → V →L[ℂ] V) (c : w289150 n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (w255332 c y)
def w451715.w069117 (u : M → V) (x : M) : V := G.w544493 (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def w451715.ext (c : w289150 n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (w255332 c (c x)) (f (c x))

end w874488

structure w990568 (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [w115587 : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  w499379 : ∀ x : M, w660551 (chartAt (E n) x)
  g : M → w427199 n
  pos : ∀ x, (g x).PosDef
  w250974 : ∀ x : M, ∃ c θ, w660551 c ∧ x ∈ c.source ∧ w693941 (w646849 g c) θ (c x)

attribute [instance] w990568.top w990568.t2 w990568.w115587 w990568.ch
instance (Z : w990568 n) : MeasurableSpace Z.M := borel Z.M
instance (Z : w990568 n) : BorelSpace Z.M := ⟨rfl⟩

def w990568.w188144 (Z : w990568 n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : w289150 n Z.M, w091285 c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure v827334 (G : w451715 n V) (Z : w990568 n) where
  μ : Measure Z.M
  w907786 : Z.w188144 μ
  S : Type
  [grp : NormedAddCommGroup S]
  [w857745 : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ w789560 (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.w069117 (ι s)

attribute [instance] v827334.grp v827334.w857745

namespace v827334
variable {G : w451715 n V} {Z Z₀ : w990568 n} (K : v827334 G Z)

def w140551 (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def v847465 (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.w140551 X a then h.choose else 0
open Classical in
def v489398 (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : w189363 K.S := ⟨n, K.d, K.v847465 fun _ => G.N, K.v847465 fun x => G.L (Z.g x), K.v847465 fun x => G.Λ (Z.g x), K.v847465 fun _ => G.h⟩
def w076561 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.v847465 fun x => G.w076561 (μ x)
def w128196 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.v847465 fun x => G.w128196 (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.v489398 fun x => Ω x • G.top
def v857391 : ℕ := Module.finrank ℂ K.P.w712746
end v827334

def v037707 {Z₀ Z : w990568 n} (Φ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) : w289150 n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def w826695 {Z₀ Z : w990568 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, w091285 (v037707 Φ (chartAt (E n) z))
def w844029 {Z₀ Z : w990568 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, w660551 (v037707 Φ (chartAt (E n) z))

def w714790 {G : w451715 n V} {Z₀ Z : w990568 n} (K₀ : v827334 G Z₀) (K : v827334 G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, w091285 c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (v037707 Φ c) y = G.rep (K.ι s) c y

def w244907 {Z₀ Z : w990568 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : w289150 n Z₀.M)
  (c : w289150 n Z.M) (w930615 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), w660551 c₀ ∧ w660551 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    w693941 (w646849 Z₀.g c₀) w930615 (c₀ x) ∧ w693941 (w646849 Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      w959177 η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (w833574 j ∘L v159054 c₀ (v037707 Φ c) y) - ∑ j, w930615 y j • w833574 j + fderiv ℝ ψ y

section w878740
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure v547350 (O : Set B) (Z : B → w990568 n) (Z₀ : w990568 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : w289150 n Z₀.M)
    (c : ∀ t : O, w289150 n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  w069869 : w660551 c₀
  w499379 : ∀ t, w660551 (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → w427199 n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → w646849 (Z t).g (c t) (φ (y, t)) = γ (y, t)
  w219778 : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, v034485 X = v034485 (w225892 (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → w229792 (Ω t) (c t) (φ (y, t)) = F (y, t)

structure w111623 (O : Set B) (Z : B → w990568 n) (Z₀ : w990568 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, v547350 O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, w244907 (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, v256876 (n := n) (Ω t)

end w878740

def w170443 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : w451715 n V) (Z : w990568 n) (_K : v827334 G Z), Prop) : Prop :=
  w155838 fun n V _ _ _ G => ∀ (Z : w990568 n) (K : v827334 G Z), p n V G Z K

def w820133 : Prop := w155838 fun n _ _ _ _ G => ∀ Z : w990568 n, Nonempty (v827334 G Z) ∧
  ∀ K : v827334 G Z, K.P.w652286 ∧ ∃ b : Fin K.v857391 → Completion K.S, K.P.w012146 b

def w012867 : Prop := w170443 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.w012146 b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, w645109 μ → w645109 μ' →
    (∀ a : ℂ, w645109 (a • μ + μ') ∧ K.w076561 (a • μ + μ') = a • K.w076561 μ + K.w076561 μ') ∧
    (w148085 (μ - μ') → w718061 b (K.w076561 μ) = w718061 b (K.w076561 μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, w671236 (Z.g x) (v034485 (μ x) w) ≤ c ^ 2 * w671236 (Z.g x) w) → ‖v821038 (w718061 b (K.w076561 μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def w775204 : Prop := w170443 fun n _ _ _ _ G Z K => ∀ (Z₀ : w990568 n) (K₀ : v827334 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), w844029 Φ →
  w244907 Φ → K.v857391 = K₀.v857391 ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.w012146 b →
    K₀.P.w012146 b₀ → ∀ μ μ₀, (∀ x, ∃ c W, v113175 μ c W (Φ x) ∧ v113175 μ₀ (v037707 Φ c) W x) →
      ‖v821038 (w718061 b (K.w076561 μ))‖ = ‖v821038 (w718061 b₀ (K₀.w076561 μ₀))‖

def w036057 : Prop := w170443 fun n _ _ _ _ G Z₀ K₀ => w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n)
  (K : ∀ t, v827334 G (Z t)) Φ μ 𝓢, w111623 O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).v857391 = K₀.v857391 ∧ ∀ v, w645109 (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.w012146 (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = w718061 (b t) ((K t).w076561 (μ t v))) ∧
        w467075 n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def w162955 : Prop := w170443 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.w012146 b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), v256876 (n := n) Ω → (∀ x, Ω x ≠ 0) → w718061 b (K.w076561 μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, v113175 μ c W x ∧ w693941 (w646849 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, v024928 k φ y = ∑ j, W y j * w646849 Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, w660551 c → x ∈ c.source → v113175 μ c (w996800 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, v024928 k (f ∘ c.symm) (c x) = ∑ j, w996800 w c (c x) j * w646849 Z.g c (c x) j k

def w305097 : Prop := w170443 fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, v256876 (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.w199037 (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end w675311.w776185
