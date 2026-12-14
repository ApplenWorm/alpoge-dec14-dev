import P.M49245

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092

abbrev v167553 (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev w209440 (k d : ℕ) : Type := (v167553 k → ℂ) × (Fin d → ℂ)

def v730958 {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace w209440
variable {k d : ℕ} (u : w209440 k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : v167553 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def v563462 (κ : ℂ) (u : w209440 k d) : w209440 k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def w482450 (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def w744116 (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.w482450 (ball β r \ {β}))) = n

def w192684 (β : ℂ) : Prop := ∃ n, u.w744116 β n ∧ (v730958 u.2).rootMultiplicity β + n = k

def v645707 : Prop := ∀ β, u.w192684 β

def w767388 : Prop := u.v645707 ∧ (v730958 u.2).Separable

def w012146 (u : ℂ → w209440 k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).w482450 univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).w482450 (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (v730958 (u s).2).eval T * χ (s, T) ^ 2

def w519440 (u : ℂ → w209440 k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).w192684 β') ∧ (u 0).w744116 β n ∧
  (v730958 (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, w012146 u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).w482450 (ball β r \ {β}), ∀ z' ∈ (u 0).w482450 (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).w482450 (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def w887255 (y : ℂ → w209440 k d) (N : ℕ) (e : ℤ) (u : ℂ → w209440 k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → w209440 k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).v645707) ∧
    {l | ¬(H (s, l)).w767388}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = v563462 (s ^ e) (u s) ∧ (u s).w767388

end w209440

def w166840.w013670 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : w166840 X n) (y : X → w209440 k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.w650034 σ → ∃ N e u, w209440.w887255 (y ∘ σ) N e u ∧ ¬w209440.w519440 u ∧ w253765 σ ψ (e / N) ∧
      (w253765 σ θ 0 ↔ e = 0 ∧ (u 0).v645707)

def w307671 : Prop := ∀ (k d : ℕ) (u : w209440 k d) (X : Type) [TopologicalSpace X] (C : w166840 X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.w169128 → C.w038698 β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.v288850 fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.w744116 b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def w250992 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → w209440 k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).w767388) → U.w013670 y ψ θ →
    ∃ A : v298554 X, A.v225917 U ψ ∧ A.w768802 U θ

end w439130.w705092
