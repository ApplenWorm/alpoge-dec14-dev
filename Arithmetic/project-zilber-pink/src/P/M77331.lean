module
public import P.M41177
import P.M41269

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w628217
variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F)
theorem w075439 : v748064 s z (w220534 Λ z') = w530770 z z' := by
  rw [v748064, w220534, w560912.w833468, w044525, w560912.w911232]
  exact congrArg (w560912.w615686 · z') (funext fun S => w775528.w075439 s z S)
theorem w831344 : v748064 s (0 : M.F) ξ = 0 := w040767.w831344 ξ s
theorem w981724 : v748064 s z (0 : w628217 Λ M) = 0 := w560912.w069632 (w040767.w253695 s z)
theorem w148742 (a : ℝ≥0) : v748064 s z (a • ξ) = a * v748064 s z ξ := w040767.w148742 s z a ξ
theorem w366098 (a : ℝ≥0) : v593690 (a • ξ) = a * ξ.v593690 :=
  w560912.w742655 (by rw [← w775528.w985357]; exact w775528.w537502 _)
    (by rw [← w775528.w070763]; exact w775528.w537502 _) a ξ
theorem w168996 : v748064 s z ξ - v748064 s z η ≤ w225675 z * dist ξ η := w040767.w168996 ξ η s z
theorem w935685 : v748064 s z ξ + w530770 (w220534 Λ z') ξ ≤ v748064 s (z ⊞₂ z') ξ :=
  w040767.w222796 (F := fun ξ => v748064 s z ξ + w530770 (w220534 Λ z') ξ) (G := v748064 s (z ⊞₂ z'))
    (by unfold w530770 w225675; fun_prop) (by fun_prop) (fun f c => w040767.w939227 c f s z z') ξ
theorem w863831 : v748064 s z ξ ≤ w530770 z (ξ.v892529 s) :=
  w040767.w222796 (F := v748064 s z) (G := fun ξ => w530770 z (ξ.v892529 s)) (by fun_prop)
    (w491093.comp (continuous_const.prodMk (w040767.w899967 s)))
    (fun f c => w040767.w863565 c f s z) ξ
theorem w169465 : (v748064 s z ξ - v748064 s z' ξ) - (v748064 s z η - v748064 s z' η) ≤ dist z z' * dist ξ η :=
  w040767.w827473 (F := fun ξ η => (v748064 s z ξ - v748064 s z' ξ) - (v748064 s z η - v748064 s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => w040767.w589115 c c' f s z z') ξ η
theorem w887848 : v748064 s z ξ - v748064 s z' ξ ≤ dist z z' * w225675 ξ :=
  w040767.w222796 (F := fun ξ => v748064 s z ξ - v748064 s z' ξ) (G := fun ξ => dist z z' * w225675 ξ)
    (by fun_prop) (by unfold w225675; fun_prop) (fun f c => w040767.w897957 c f s z z') ξ
theorem w508263 : w496661 fun z => v748064 s z ξ := by
  intro x y t ht
  exact w040767.w222796 (F := fun ξ => (1 - t) * v748064 s x ξ + t * v748064 s y ξ) (G := v748064 s (w281695 x y t))
    (by fun_prop) (by fun_prop) (fun f c => w040767.w224967 c f s x y t ht) ξ
theorem w457008 : w530770 ξ η - √(dist z z' ^ 2 + w225675 ξ ^ 2 - 2 * (v748064 s z' ξ - v748064 s z ξ)) * w225675 η ≤
    v748064 s z' η - v748064 s z η :=
  w040767.w827473
    (F := fun ξ η => w530770 ξ η - √(dist z z' ^ 2 + w225675 ξ ^ 2 - 2 * (v748064 s z' ξ - v748064 s z ξ)) * w225675 η)
    (G := fun _ η => v748064 s z' η - v748064 s z η) (by unfold w530770 w225675; fun_prop) (by fun_prop)
    (fun f c c' => w040767.w604690 c c' f s z z') ξ η
theorem w743235 (h : dist z z' * w225675 ξ ≤ v748064 s z' ξ - v748064 s z ξ) :
    dist z z' * w530770 ξ η ≤ w225675 ξ * (v748064 s z' η - v748064 s z η) := by
  rcases (w603083 ξ).eq_or_lt with h0 | h0
  · obtain rfl := w196176.1 h0.symm; simp
  have e := w457008 ((dist z z' / w225675 ξ).toNNReal • ξ) η s z z'
  have hΔ : v748064 s z' ξ - v748064 s z ξ = dist z z' * w225675 ξ := le_antisymm (by simpa [dist_comm] using w887848 ξ s z' z) h
  rw [w126598, w889675, w148742, w148742, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / w225675 ξ * (dist z z' * w225675 ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
theorem w884748 : (ξ.hom φ hφ).v892529 s = w322504.w842033 φ hφ (ξ.v892529 s) := rfl
theorem w199524 : v748064 s (w322504.w842033 φ hφ z) (ξ.hom φ hφ) = v748064 s z ξ := by
  rw [v748064, v748064, hom, w560912.w833468]; exact congrArg (w560912.w615686 · ξ) (funext (w775528.w199524 φ hφ s z))
end
theorem w154097 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.w091073 γ).v892529 s = ξ.v892529 (γ • s) := rfl
theorem w870212 [DecidableEq K] (γ : GL (Fin 2) K) : w530770 (ξ.w091073 γ) (η.w091073 γ) = w530770 ξ η ∧ (ξ.w091073 γ).v593690 = ξ.v593690 ∧
    v748064 s z (ξ.w091073 γ) = v748064 (γ • s) z ξ := by
  refine ⟨w560912.w008466 _ _ _ (fun a b => (w775528.w091073 γ).map_inf a b) ξ η,
    lintegral_congr fun a => w775528.w496410 γ _, ?_⟩
  exact (w560912.w833468 _ _ _ _ ξ).trans (congrArg (w560912.w615686 · ξ) (funext (w775528.w332658 γ s z)))
theorem w654918 : ξ.v254319.v892529 s = ξ.v892529 (Λ.up 1 s) := w560912.ext (funext fun _ => w775528.w836051 _ s)
theorem w577112 : w530770 ξ.v254319 η.v254319 = w530770 ξ η ∧ ξ.v254319.v593690 = Λ.q * ξ.v593690 ∧
    v748064 s ((Λ.q : ℝ≥0) • z) ξ.v254319 = Λ.q * v748064 (Λ.up 1 s) z ξ := by
  refine ⟨w560912.w008466 _ _ _ (fun a b => w775528.v254319.map_inf a b) ξ η, ?_, ?_⟩
  · rw [v593690, v593690, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => w775528.w752959 _
  · exact (w560912.w833468 _ _ _ _ ξ).trans
      ((congrArg (w560912.w615686 · ξ) (funext (w775528.w079398 s z))).trans (w560912.w105663 _ _ ξ))
theorem w376284 {N : w322504.{0} K} (d : w322504.w976979 M N) :
    w530770 ξ η ≤ w530770 (ξ.w954380 d) (η.w954380 d) ∧ w225675 (ξ.w954380 d) = w225675 ξ :=
  w560912.w023146 (w775528.w954380 d) (w775528.w453174 d) (w775528.w784232 d) ξ η
end w628217
end w904492
end w357961
