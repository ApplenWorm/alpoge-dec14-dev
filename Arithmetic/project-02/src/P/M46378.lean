import P.M81945
import P.M48040
import P.M72197

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593
open Order v256363 Complex

def v339536 {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def w750543 {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, v339536 K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def w917394 : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), w538774 K →
  (∀ x : ℝ → B, Continuous x → (∃! g, w750543 K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → w750543 K x g →
    ∀ n : ℤ, w750543 K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → w750543 K (fun θ => x (θ, 0)) g →
    w750543 K (fun θ => x (0, θ)) g' → Commute g g' ∧ w750543 K (fun θ => x (θ, θ)) (g' * g)

abbrev v114827 (d : ℕ) : Type := {b : Fin d → ℂ // (v730958 b).Separable}

structure v352400 (d : ℕ) where
  y : v114827 d → Fin d → ℂ
  π : v114827 d → v114827 d → Perm (Fin d)
  K : v114827 d → v114827 d → MulAut (Order.v895175 d)
  prod : ∀ b, v730958 b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  w305471 : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : w538774 K
  lift : ∀ b b', w076961 (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (v394181 P) = v394181 (P.map (π b b').toEmbedding)

def w860681 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.v895175 d), (∀ π, w076961 π (lift π)) ∧
  (∀ π π', w557707 π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (v394181 P) = v394181 (P.map π.toEmbedding)

def w335791 : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (v730958 b).Monic ∧ (v730958 b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, v730958 (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', v730958 b' = v730958 b → b' = b) ∧ ∀ y : Fin d → ℂ, v730958 b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, v730958 b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def w601198 : Prop := ∀ d : ℕ, Nonempty (v352400 d)

def w636955 : Prop := ∀ (d : ℕ) (R : v352400 d) (x : ℝ → v114827 d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → w750543 R.K x g → g (v394181 .univ) = v394181 .univ ∧
    g (v394181 {i | (R.y (x 0) i).re < a}) = v394181 {i | (R.y (x 0) i).re < a}

def w594537 : Prop := ∀ (d : ℕ) (R : v352400 d) (x : ℝ → v114827 d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, v730958 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → w750543 R.K x g → w670651 col m g

def w961126 : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (v730958 (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), v730958 (b (s ^ N)) = ∏ i, (X - C (y s i))

def w779961 : Prop := ∀ (d : ℕ) (R : v352400 d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → v114827 d) g,
    (∀ θ, v730958 (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → w750543 R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.v895175 d)) (l : List (MulAut (Order.v895175 d))), g = l.prod * φ ∧ Monotone col ∧
        w670651 col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ w670651 col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def w799124 (u : w209440 k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def w668408 (u : w209440 k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, w799124 u a t ∧ w799124 u b t) ∧ ∀ x ∈ Icc a b, w799124 u x h

def w734492 : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : w209440 k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : w209440 k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.w744116 β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.w482450 O) → DifferentiableOn ℂ Y O

def w443646 : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : w209440 k d → ℝ) (W : w209440 k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → w209440 k d × ℝ × ℝ → ℂ
  M : w209440 k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, w799124 u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, w799124 w.1 w.2 t
  cross : ∀ u a b h j, w668408 u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, w668408 u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, w668408 u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def w540610 : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def w348369 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : w209440 k d) (a b h : ℝ), 0 < k → w668408 u a b h →
  (∀ c, w668408 u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', w799124 u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, w668408 u' a b h ∧ S.M u' a b h = S.M u a b h

def v153663 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : w209440 k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t) →
  u.w744116 β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def w024404 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : w209440 k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → w668408 u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.w482450 {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.w482450 univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, w799124 u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def w110070 : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × w209440 k d => w209440.v563462 w.1 w.2) univ ∧
  ∀ (u : w209440 k d) (κ : ℂ), w209440.v563462 1 u = u ∧ (∀ κ', w209440.v563462 (κ' * κ) u = w209440.v563462 κ' (w209440.v563462 κ u)) ∧
    (∀ y : Fin d → ℂ, v730958 u.2 = ∏ i, (X - C (y i)) → v730958 (w209440.v563462 κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((w209440.v563462 κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((w209440.v563462 κ u).v645707 ↔ u.v645707) ∧ ((w209440.v563462 κ u).w767388 ↔ u.w767388)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → w209440 k d, w209440.w519440 (fun s => w209440.v563462 κ (v s)) → w209440.w519440 v)

end w439130.w705092.w823593
