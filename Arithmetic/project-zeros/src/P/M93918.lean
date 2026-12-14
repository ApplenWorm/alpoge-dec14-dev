module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M94311
public import P.M10674
public import P.M44585
public import P.M75375

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

private theorem w517104 (lim : w521680) {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w080701.w702044 p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, w623087 x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => w623087.v419109 x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem w266286 {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w080701.w702044 p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : w623087 x y c) : w623087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974, w903466.v720974]
    exact w623087.v419109 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [w560912.w927538 ht, w560912.w927538 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem w980481 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    w012146 (1 : Matrix σ σ (v608917 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (v608917 p)) α l).coeff 0) = fun α => Pi.basisFun (w080701.w702044 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold w012146
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem w610244 : w365421 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b w512847 hw => ?_, fun {A σ} _ _ _ Z w t a w512847 hw => ?_⟩
  · obtain ⟨E, hE, w305471⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] w512847 hw
      fun _ => w980481
    refine w517104 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := w305471 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have w570428 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 w570428
    rw [w169362, w322504.w127528] at w570428
    have := w570428.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, w305471⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] w512847 hw
      fun _ => w980481
    refine w517104 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := w305471 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [w169362, w322504.w919229] at n1
    have := n1.symm.trans (w266286 t n0)
    exact this.mono (by nlinarith)

end w920300.w296662.w565755.v249888
