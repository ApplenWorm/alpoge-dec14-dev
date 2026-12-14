import P.M62199

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

variable {n : ℕ} {Z X : w990568 n}

def v807956 (ψ : Z.M → X.M) (c : w289150 n Z.M) (c' : w289150 n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def v797047 (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (v807956 ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : w289150 n Z.M) (c' : w289150 n X.M) (z : Z.M) : Prop :=
  w660551 c ∧ w660551 c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def v607959 (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ w608761 (v807956 ψ c c') (c z) ∧
  w608761 (fun y => (v511422 (toP c' (v807956 ψ c c' y))).det * F (c.symm y)) (c z)

def w371575 (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := w645109 ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', v113175 μ c W z ∧ v113175 ν c' W' (ψ z) ∧
    w608761 (fun y => w255332 c' (v807956 ψ c c' y) (w (c.symm y)) - fderiv ℝ (v807956 ψ c c') y (W y) + W' (v807956 ψ c c' y)) (c z)

def w451715.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (v797047 ψ z) (a z G.top)

def w451715.w554305 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.w076561 (ν x)).prod

def w676653 : Prop := w155838 fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : w427199 n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → w368574 A → (∀ w, w671236 g' (A w) ≤ w671236 g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), w608761 τ y → w608761 φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.w317159 u (τ y) = 0 → G.w317159 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → w608761 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (w z) (u (τ z)))) y ∧
        G.w317159 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (w z) (u (τ z)))) y =
          G.w076561 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.w076561 (fderiv ℝ W' (τ y)) (u (τ y))))

def w750898 : Prop := w670182 fun n V _ _ _ G Z => ∀ (X : w990568 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), v607959 ψ F →
  v256876 (n := n) (fun z => F z * (v511422 (v797047 ψ z)).det) ∧ (∀ z, w368574 (v797047 ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → w608761 (v807956 ψ c c') (c z) ∧
    w608761 (fun y => (v511422 (toP c' (v807956 ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((v511422 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (v807956 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (w255332 c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, w645109 ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.w745287 (G.w554305 l) c' y G.top) y ∧ G.w317159 (fun y => G.w745287 (G.w554305 l) c' y G.top) y = 0

def v786130 : Prop := w170443 fun n _ _ _ _ G Z K => ∀ (X : w990568 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), v607959 ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.w012146 b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, w371575 ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.w554305 (l.map Prod.snd) (ψ z)) ∧ K.P.w199037 s = 0 ∧
        co b s = (l.map fun q => w718061 b (K.w076561 q.1)).prod *ᵥ co b (K.top fun z => F z * (v511422 (v797047 ψ z)).det)

def w108405 : Prop := w155838 fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : w990568 n) (K : v827334 G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  v607959 ψ F → (∀ z w, w671236 (X.g (ψ z)) (v797047 ψ z w) ≤ w671236 (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.w012146 b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, w371575 ψ q.1 q.2 ∧
      ∀ x w, w671236 (X.g x) (v034485 (q.2 x) w) ≤ c ^ 2 * w671236 (X.g x) w) →
      w142498 ((l.map fun q => w718061 b (K.w076561 q.1)).prod *ᵥ co b (K.top fun z => F z * (v511422 (v797047 ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def w496871 : Prop := w424814 fun _ _ _ _ _ _ _ _ K₀ K Φ => w244907 Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure w392248 : Prop where
  L1 : w056416 → w676653
  L2 : v285448 → w750898
  w556393 : w623878 → w676653 → w750898 → v786130
  w129794 : w623878 → w676653 → w750898 → v786130 → w108405
  w311857 : w623878 → w496871

theorem w392248.v651521 (R : w392248) (h : w623878) : w108405 ∧ w496871 :=
  have l1 := R.L1 h.tov285448.tow056416
  have w079641 := R.L2 h.tov285448
  ⟨R.w129794 h l1 w079641 (R.w556393 h l1 w079641), R.w311857 h⟩

end w675311.w776185
