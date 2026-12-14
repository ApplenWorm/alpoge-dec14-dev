module

public import P.M03453
public import P.M75473
public import P.M97304
public import P.M48366
public import P.M08298
public import P.M23301

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w161017

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w483985 {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, w551197 w sc q (a x))
    (hζ : ∀ x, w648824.w464626 (ζ x)) (X : w131897 → σ → ZMod q) (hX : w369767 X) :
    w225675 ((w889322.v361912 fun x => (ζ x).tow889322).Y X) ^ 2 ≤
      ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : w369767 fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := w834876.1 hX'
  have hreg := (w154686 (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (w889322.v361912 fun x => (ζ x).tow889322).Y X = w381257 Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).w803044 _ (hu x)
  linarith [le_abs_self (w225675 ((ζ x).Y fun o => X o x) ^ 2 - w081091 sc.n (a x) (a x))]

theorem w780246 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : w386538 Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, w551197 w sc q (a x)) (hζ : ∀ x, w648824.w464626 (ζ x))
    (v : v617641) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => q') (w512847 : w369767 Z) :
    w225675 ((w803705 v q' (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ^ 2 ≤
      ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card (w386538 Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card (w386538 Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (w288658 β r : ℝ≥0)
  set Y := w889322.v361912 fun x => (ζ x).tow889322
  have hS : 0 ≤ S := by
    have hpos : ∀ X : w131897 → w386538 Φ β r → ZMod q, w369767 X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (w483985 ζ hζ X hX)
    by_cases h : ∃ X : w131897 → w386538 Φ β r → ZMod q, w369767 X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, w081091 sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold w081091
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (w386538 Φ β r) : ℝ) / sc.T := by
        have := sc.w487912
        positivity
      linarith
  have hF : w117493 (w889322.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold w117493
    split_ifs with h
    · change w225675 (ρ • Y.Y h.choose) ≤ _
      rw [w889675]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (w603083 _)]
      exact Real.sqrt_le_sqrt (w483985 ζ hζ _ h.choose_spec)
    · positivity
  have hE : w225675 ((v173046.v493246 (fun _ : w386538 Φ β r => q') v (2 * r : ℝ≥0) (w889322.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← w865476 _ Z w512847]
    exact (v173046.w251047 _ _ _).trans hF
  have hL : w225675 ((w803705 v q' Y).Y Z) ≤ Real.sqrt S := by
    change w225675 (ρ⁻¹ • _) ≤ _
    rw [w889675]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * w225675 ((v173046.v493246 (fun _ : w386538 Φ β r => q') v (2 * r : ℝ≥0) (w889322.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc w225675 ((w803705 v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (w603083 _) hL 2
    _ = S := Real.sq_sqrt hS

theorem w249453 {sc : w816080} (hT : w648824.w841544 sc) : 1 / sc.T ≤ w648824.v670591 sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold w648824.v670591
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem w146303 : ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q w397086 : ℕ} [NeZero q] [NeZero w397086] {a : w386538 Φ β r → ℕ → ℝ → ℝ≥0},
    w648824.w841544 sc → (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q (a x), (∀ x, w648824.w464626 (ζ x)) →
      ∀ (v : v617641) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086), w369767 Z →
        w225675 ((w803705 v w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ^ 2 ≤
          ∑ x, w883580.w081091 sc.n (a x) (a x) + C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q w397086 _ _ a hT _ ζ hζ v Z w512847
  have h := w780246 ζ hζ v Z w512847
  have hc : (0 : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (w386538 Φ β r) : ℝ) / sc.T ≤ 1 * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (w249453 hT) hc
  linarith

end w920300.v468098.w990366.w161017
