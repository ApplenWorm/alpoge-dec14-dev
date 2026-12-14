import P.M81945

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w494574

abbrev w490443 (k d n : ℕ) : Type := w209440 k d × (Fin n → ℂ × ℂ)

namespace w490443
variable {k d n : ℕ} (u : w490443 k d n)

def v563462 (κ : ℂ) (u : w490443 k d n) : w490443 k d n :=
  (w209440.v563462 κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def v645707 : Prop := u.1.v645707 ∧ Function.Injective u.2

def w767388 : Prop := u.1.w767388 ∧ (∀ i, u.2 i ∈ u.1.w482450 univ) ∧ Function.Injective fun i => (u.2 i).1

def w206673 : Prop := u.1.v645707 → ∀ i, (u.1.F (u.2 i).1).Separable

def w519440 (u : ℂ → w490443 k d n) : Prop := w209440.w519440 (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.w192684 ((u 0).2 i).1

def w887255 (y : ℂ → w490443 k d n) (N : ℕ) (e : ℤ) (u : ℂ → w490443 k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).w206673 ∧ ¬w519440 u ∧ ∃ H : ℂ × ℂ → w490443 k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).v645707) ∧ {l | ¬(H (s, l)).w767388}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = v563462 (s ^ e) (u s) ∧ (u s).w767388

end w490443

def w977690 {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : w166840 X m) (y : X → w490443 k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.w650034 σ →
  (∃ N e u, w490443.w887255 (y ∘ σ) N e u ∧ w253765 σ ψ (e / N) ∧ (e = 0 → (u 0).v645707 → w253765 σ θ 0)) ∧
  (w253765 σ θ 0 → ∃ N u, w490443.w887255 (y ∘ σ) N 0 u ∧ (u 0).v645707)

def w769090 : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X m)
  (y : X → w490443 k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).w767388) → w977690 U y ψ θ → ∃ A : v298554 X, A.v225917 U ψ ∧ A.w768802 U θ

end w439130.w705092.w494574
