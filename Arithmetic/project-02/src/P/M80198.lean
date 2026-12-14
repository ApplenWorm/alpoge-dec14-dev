import P.M30414

noncomputable section

namespace w439130.w893729.Val.w545982

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w049717 (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem w006831 (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : w101466 X ψ) (h2 : w101466 X (c • ψ)) : v159054 X (c • ψ) = C c * v159054 X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem w125860 (v : k → ℝ) (w573381 : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : w290733 v (C a * p) c ρ = v a * w290733 v p c ρ := by
  unfold w290733
  rw [Real.mul_iSup_of_nonneg (w573381 a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem w789033 (v : k → ℝ) (w573381 : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ w290733 v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (w573381 _) (pow_nonneg hρ j)

end w439130.w893729.Val.w545982

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial w545982
open scoped NNReal Classical

theorem w213371 : w192611 := by
  intro hO hF k K _ _ _ _ X s b hb v w573381 _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (v957260 X), w290733 v (v159054 X ((φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (v957260 X), w290733 v (v159054 X ((a • φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (v957260 X), w290733 v (v159054 X ((φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (w789033 v w573381 _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (w573381 a)]
    congr 1
    ext i
    have w387345 : (a • φ * v809484 X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * v809484 X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [w387345] at h2 ⊢
    rw [w006831 X hx _ _ h1 h2, w125860 v w573381 hm, w049717 v hm,
      Real.mul_rpow (pow_nonneg (w573381 a) _) (w789033 v w573381 _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (w573381 a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ w648733 v X b w φ c ρ ∧ w648733 v X b w (a • φ) c ρ = v a * w648733 v X b w φ c ρ := by
    intro c ρ hρ
    unfold w648733
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (w573381 _)).1, ?_⟩
  unfold w482155
  rw [Real.mul_iSup_of_nonneg (w573381 a)]
  congr 1
  ext π
  exact (hgs _ _ (w573381 _)).2

end w439130.w893729.Val
