import P.M46378

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593
open Order v256363 Complex

def v296056 {B : Type} [TopologicalSpace B] (A : v298554 B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def w684022 : Prop := ∀ (B : Type) [TopologicalSpace B] (A : v298554 B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → v296056 A x g) ∧
    (Function.Periodic x (2 * Real.pi) → v296056 A x g → ∀ (ω : ℝ) (n : ℕ), v296056 A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → v296056 A (fun θ => x (θ, 0)) g →
    v296056 A (fun θ => x (θ, 1)) g

def w014785 : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : v298554 B) (y : X → B),
  Continuous y → ∃ A' : v298554 X, ∀ σ, (∀ m, A.v858877 (y ∘ σ) (A.w648708 m) → A'.v858877 σ (A'.w648708 m)) ∧
    ∀ p : Prop, (A.v858877 (y ∘ σ) fun g => g = 1 ↔ p) → A'.v858877 σ fun g => g = 1 ↔ p

abbrev w767388 (k d : ℕ) : Type := {u : w209440 k d // u.w767388}

variable {k d : ℕ}

def w767388.v717013 (u : w767388 k d) : v114827 d := ⟨u.1.2, u.2.2⟩

open Classical in
def v352400.at (R : v352400 d) (u : w767388 k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.v717013 i ∈ O}

def w837046 (R : v352400 d) (S : Frame k d) (u : w767388 k d) (ε : Fin d → Sym2 (Fin k)) : Prop := w141930 ε ∧
  (∀ i, ¬(u.1.F (R.y u.v717013 i)).Separable) ∧ ∀ a b h v, w668408 u.1 a b h →
    S.M u.1 a b h v = v380217 ε v (v394181 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def w548008 : Prop := ∀ (k d : ℕ) (R : v352400 (d + 2)) (S : Frame k (d + 2)) (u : w767388 k (d + 2)), 0 < k →
  ∃ ε, w837046 R S u ε

structure w032377 (k d : ℕ) where
  R : v352400 d
  S : Frame k d
  ε : w767388 k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, w837046 R S u (ε u)
  pos : 0 < k
  w236986 : k ≤ d

def w080205 : Prop := ∀ (k d : ℕ) (Q : w032377 k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, w891620 (Q.R.K u.v717013 u'.v717013) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → w767388 k (d + 2)) φ,
    Continuous x → w750543 Q.R.K (fun θ => (x θ).v717013) φ → w891620 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def w032377.w163708 (Q : w032377 k d) (A : v298554 (w767388 k d)) (Ω : Set (w767388 k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → w767388 k d) φ g, Continuous x → x 0 ∈ Ω → w750543 Q.R.K (fun θ => (x θ).v717013) φ → v296056 A x g →
    (g = 1 ↔ w847327 φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), w932892 (Q.ε (x 0)) .univ v w →
      φ w = (v394181 .univ ^ (k * n))⁻¹ * w * v394181 .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def w453243 : Prop := ∀ (k d : ℕ) (Q : w032377 k (d + 2)) (u : w767388 k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.w163708 A Ω v

def v916798 (u : w209440 k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (v730958 u.2).IsRoot T → ∃ t < L, T = β t

def v635191 : Prop := ∀ (k d : ℕ) (u : w209440 k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  v916798 (w209440.v563462 (exp (η * I)) u) L a β

def w291932 (R : v352400 d) (u : w767388 k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.v717013 i).re ∈ Ioo (a (col i)) (a (col i + 1))

def w476437 : Prop := ∀ (k d : ℕ) (Q : w032377 k (d + 2)) (u₀ : w209440 k (d + 2)) L a β, v916798 u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.w192684 T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : w767388 k (d + 2), u.1 ∈ O → ∃ col, w291932 Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (v730958 u₀.2).rootMultiplicity (β t) ∧
      u₀.w744116 (β t) (w639045 (Q.ε u) {i | col i = t}) ∧ (u₀.w192684 (β t) ↔ ∀ v, v556251 (Q.ε u) {i | col i = t} v)

def w717625 : Prop := ∀ (k d : ℕ) (R : v352400 d) (x : ℝ → w767388 k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', w291932 R (x θ) L a col') → w291932 R (x 0) L a col →
  w750543 R.K (fun θ => (x θ).v717013) φ → ∀ t,
    φ (v394181 {i | col i ≤ t}) = v394181 {i | col i ≤ t} ∧ φ (v394181 {i | col i = t}) = v394181 {i | col i = t}

def w712526 : Prop := ∀ (k d : ℕ) (u : w209440 k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.w767388 →
  (∀ z ∈ u.w482450 O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.w482450 univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(v730958 u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.w482450 O, e z = ∑ a, f z.1 a * b z a

def v604456 : Prop := ∀ (k d : ℕ) (Q : w032377 k (d + 2)) (u : ℂ → w209440 k (d + 2)) L a β t b, ContinuousAt u 0 →
  v916798 (u 0) L a β → t < L → w209440.w012146 u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : w767388 k (d + 2)) (col : _), w.1 = u s ∧
    w291932 Q.R w L a col ∧ ∀ v, ∀ g ∈ v121055 {i | col i = t}, ∃ n : ℕ,
      v380217 (Q.ε w) v g = v380217 (Q.ε w) v (v394181 {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).w482450 (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).w482450 (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).w482450 (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def w547146 : Prop := ∀ (k d : ℕ) (Q : w032377 k (d + 2)) (u : ℂ → w209440 k (d + 2)) L a β v, ContinuousAt u 0 →
  v916798 (u 0) L a β → ¬w209440.w519440 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : w767388 k (d + 2)) col, w.1 = u s →
    w291932 Q.R w L a col → ∃ n t : ℕ, w932892 (Q.ε w) .univ v (v394181 .univ ^ n * v394181 {j | col j ≤ t})

def w338580 (P : ∀ {k d : ℕ}, v298554 (w767388 k d) → Set (w767388 k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : w032377 k (d + 2)) A Ω v, Q.w163708 A Ω v → P A Ω

def w093672 : Prop := w338580 fun {k d} A Ω => ∀ u₀ : w209440 k d, u₀.v645707 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → v296056 A x g → g = 1

def w882912 : Prop := w338580 fun {k d} A Ω => ∀ (H : ℝ × ℂ → w209440 k d) x x' g, Continuous H → (∀ w, (H w).v645707) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).w767388}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → v296056 A x g → x' 0 ∈ Ω ∧ v296056 A x' g

def w643673 : Prop := w338580 fun {k d} A Ω => ∀ (u : ℂ → w209440 k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬w209440.w519440 u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = w209440.v563462 (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    v296056 A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def w585304 : Prop := w338580 fun {k d} A Ω => ∀ u : ℂ → w209440 k d, AnalyticAt ℂ u 0 → ¬(u 0).v645707 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).w767388) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    v296056 A x g → g ≠ 1

def w491452 : Prop := w338580 fun {k d} A Ω => ∀ (y : ℂ → w767388 k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → w209440.w887255 (fun s => (y s).1) N e u → ¬w209440.w519440 u →
    A.v858877 y (A.w648708 (-(e / N))) ∧ A.v858877 y fun g => g = 1 ↔ e = 0 ∧ (u 0).v645707

end w439130.w705092.w823593
