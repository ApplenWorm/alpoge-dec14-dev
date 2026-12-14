module
public import P.M46584

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def w281129 (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem w866512 (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    w281129 (u ᵥ* g.1) (v ᵥ* g.1) = w281129 u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [w281129, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem w053034 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : w281129 a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have w350689 := congrFun ha 1
  have w055743 := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 w350689 w055743 hb1
  simp only [w281129] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * w055743
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * w350689 - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * w055743 - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * w350689
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def w326265 (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (w281129 a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem w050208 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : w281129 a b ≠ 0) : a ᵥ* w326265 a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [w281129] at key
  ext i
  fin_cases i
  · simp [w326265, w281129, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [w326265, w281129, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem w124954 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : w281129 a b ≠ 0) : b ᵥ* w326265 a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [w281129] at key
  ext i
  fin_cases i
  · simp [w326265, w281129, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [w326265, w281129, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def w983639 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem w976673 [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : w547097 ρ (w983639 J) φ = w242384 ρ J φ := by
  unfold w547097 w242384 w808351
  congr 1
  ext g
  simp [w983639]

section w850933

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem w078815 {e : (Fin 2 → ZMod p) →+ w316265 W}
    {T : Fin 2 → w316265 W} (he : w900482 W p e) (hT : w352165 W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ w281129 a b ≠ 0 := by
  obtain ⟨w472461, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← w472461 i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have w713276 : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← w472461 i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact w713276 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact w713276 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact w713276 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have w055743 : b 0 = 0 := by
          simp only [w281129, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [w055743, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [w281129] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem w808450 {e : (Fin 2 → ZMod p) →+ w316265 W}
    {T : Fin 2 → w316265 W} (he : w900482 W p e) (hT : w352165 W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : w281129 a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, w465311 W σ (e v) = e (v ᵥ* g.1)) : g ∈ w983639 (w326265 a b) := by
  have w908846 : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := w908846 0 a ha
  obtain ⟨j', z', hz'⟩ := w908846 1 b hb
  have w168253 := w866512 a b g
  have w112085 := w050208 hd
  have w531709 := w124954 hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← w168253, hz, hz']
    simp only [w281129, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply w053034 hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, w112085, hz, Matrix.smul_vecMul, w112085]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, w531709, hz', Matrix.smul_vecMul, w531709,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply w053034 hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, w531709, w112085, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, w112085, w531709, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← w168253, hz, hz']
    simp only [w281129, Pi.smul_apply, smul_eq_mul]
    ring

end w850933

private def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem w672791 : w336002 = w159316 160 := rfl

private theorem w649403 (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ w159316 k := by
  unfold w159316
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem w289817 (h : w336002 ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [w672791] at h
  exact (w649403 160 (by norm_num)).trans h

open Classical in
public theorem w391038 : w497323 := by
  intro w433635 hS F _ _ W p n s k _ κ ρ T hΔ hp hType w962825 w577424 hT
  have w619423 : 2 ^ 2 ^ 20 ≤ p := w289817 hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have w739633 : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans w619423
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, w245098, w713276⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, w502249⟩ :=
    w433635 F W p n s k κ ρ ι τ μ hΔ w739633 hType w962825 w577424 w245098
  obtain ⟨a, b, ha, hb, ha0, w055743, hd⟩ := w078815 he hT
  have hsum : w242384 ρ (w326265 a b) (w453003 κ τ) ≠ 0 := by
    refine w713276 (w326265 a b) a b 1 one_ne_zero ha0 w055743 ?_ ?_ ?_ ?_
    · simpa using w050208 hd
    · simpa using w124954 hd
    · rw [← ha]
      exact w502249 a ha0
    · rw [← hb]
      exact w502249 b w055743
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (w983639 (w326265 a b)) x hΔ hp hType w962825
    w577424 w245098 he hf hζ hσ (w808450 he hT ha hb hd)
    (by rwa [w976673])

end w387988
