module

public import P.M27867
public import P.M83893
public import P.M14410
public import P.M16886
public import P.M36598
public import P.M25414

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem w101815 (hℓ : ∀ i, w225675 (ℓ i).1 ≤ ρ / 2 ∧ w225675 (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → v721114 h.toExt ρ y ∧ v721114 h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → w225675 z ≤ ρ / 2 → w225675 x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = w225675 z := by
      unfold w225675
      conv_lhs => rw [← w834850 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : w225675 x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace v232698

structure v798222 (U : v232698 h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  w341588 : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  w775305 : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem v255836 (U : v232698 h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, w225675 (ℓ i).1 ≤ ρ / 2 ∧ w225675 (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.v798222 γ) : Indep U.s.v963957 (w038703 h.toExt ℓ o) A ρ γ :=
  ⟨w101815 hℓ ho, U.v479243 hb.sup, U.w775305 hb.w775305, U.w341588 hb.w341588, U.drop hb.drop, U.v121055 hb.sub,
    U.v815277 hρ hb.strip⟩

end v232698

end w920300.w196431
