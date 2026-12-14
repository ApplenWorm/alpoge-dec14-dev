import P.M30414

noncomputable section

namespace w439130.w893729.Val.w747473

open Module w902588 IntermediateField Polynomial
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w506731 (hP : w787180) (X : Frame k K) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Valuation K ℝ≥0) (hν : v930162 β X.x c ρ ν) (p : k[X]) :
    ρ * (ν (X.D (aeval X.x p)) : ℝ) ≤ ν (aeval X.x p) := by
  have h1 : X.D (aeval X.x p) = aeval X.x (derivative p) := by
    rw [Derivation.map_aeval, X.hD, smul_eq_mul, mul_one]
  rw [h1, hν (derivative p), hν p]
  have := (hP k β c ρ hρ).w107538 p
  linarith

theorem w750255 (hP : w787180) (X : Frame k K) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Valuation K ℝ≥0) (hν : v930162 β X.x c ρ ν) (a : K) (ha : a ∈ k⟮X.x⟯) :
    ρ * (ν (X.D a) : ℝ) ≤ ν a := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  set P := aeval X.x r
  set Q := aeval X.x s
  by_cases hQ : Q = 0
  · simp [hQ]
  have w129428 : (0 : ℝ) < ν Q := by
    have : ν Q ≠ 0 := (Valuation.ne_zero_iff ν).2 hQ
    exact_mod_cast pos_iff_ne_zero.2 this
  have hD : X.D (P / Q) * Q = X.D P - P / Q * X.D Q := by
    have h := X.D.leibniz (P / Q) Q
    rw [div_mul_cancel₀ P hQ] at h
    rw [h, smul_eq_mul, smul_eq_mul]
    ring
  have hPQ := w506731 hP X β c hρ ν hν r
  have w038899 := w506731 hP X β c hρ ν hν s
  have key : (ν (X.D (P / Q)) : ℝ) * ν Q ≤ max (ν (X.D P) : ℝ) ((ν (P / Q) : ℝ) * ν (X.D Q)) := by
    have := ν.map_sub (X.D P) (P / Q * X.D Q)
    rw [← hD, ν.map_mul, ν.map_mul] at this
    exact_mod_cast this
  have w403388 : (ν P : ℝ) = ν (P / Q) * ν Q := by
    rw [← NNReal.coe_mul, ← ν.map_mul, div_mul_cancel₀ P hQ]
  have h2 : ρ * (ν (X.D (P / Q)) : ℝ) * ν Q ≤ ν (P / Q) * ν Q := by
    calc ρ * (ν (X.D (P / Q)) : ℝ) * ν Q = ρ * ((ν (X.D (P / Q)) : ℝ) * ν Q) := by ring
      _ ≤ ρ * max (ν (X.D P) : ℝ) ((ν (P / Q) : ℝ) * ν (X.D Q)) :=
          mul_le_mul_of_nonneg_left key hρ.le
      _ = max (ρ * ν (X.D P)) ((ν (P / Q) : ℝ) * (ρ * ν (X.D Q))) := by
          rw [mul_max_of_nonneg _ _ hρ.le]
          congr 1
          ring
      _ ≤ ν (P / Q) * ν Q := by
          apply max_le
          · rw [← w403388]
            exact hPQ
          · exact mul_le_mul_of_nonneg_left w038899 (by positivity)
  exact le_of_mul_le_mul_right h2 w129428

end w439130.w893729.Val.w747473

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal

theorem w037216 : w001925 := by
  intro hC hE hP hO hW k K _ _ _ w459568 X s b hb β N hN c ρ hρ ν hν u
  obtain ⟨_, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := w459568.w734117
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨w, hw⟩ := hE K (AlgebraicClosure K) ν
  obtain ⟨A, hA, -⟩ := hC.w890302 K (AlgebraicClosure K) (X.D.restrictScalars ℤ)
  let f : k⟮X.x⟯ →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap k⟮X.x⟯ K)
  have hf : ∀ y : k⟮X.x⟯, f y = algebraMap K (AlgebraicClosure K) (y : K) := fun _ => rfl
  have hu : IsIntegral k⟮X.x⟯ u := IsIntegral.of_finite k⟮X.x⟯ u
  let q : f.fieldRange[X] := (minpoly k⟮X.x⟯ u).map f.rangeRestrictField
  have hqm : q.Monic := (minpoly.monic hu).map _
  have hq : aeval (algebraMap K (AlgebraicClosure K) u) q = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap f.fieldRange (AlgebraicClosure K)).comp f.rangeRestrictField = f := rfl
    rw [this, show f = (algebraMap K (AlgebraicClosure K)).comp (algebraMap k⟮X.x⟯ K) from rfl,
      ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hint : IsIntegral f.fieldRange (algebraMap K (AlgebraicClosure K) u) := ⟨q, hqm, hq⟩
  have w795580 : (minpoly f.fieldRange (algebraMap K (AlgebraicClosure K) u)).natDegree ≤ N := by
    calc _ ≤ q.natDegree := natDegree_le_natDegree (minpoly.min _ _ hqm hq)
      _ = (minpoly k⟮X.x⟯ u).natDegree := natDegree_map _
      _ ≤ finrank k⟮X.x⟯ K := minpoly.natDegree_le u
      _ ≤ N := hN
  have w700477 : ∀ a ∈ f.fieldRange, ρ.toNNReal * w (A a) ≤ w a := by
    intro a ha
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 ha
    rw [hf, hA, hw, hw, ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hρ.le]
    exact w747473.w750255 hP X β c hρ ν hν y y.2
  have key := hW (AlgebraicClosure K) w A f.fieldRange ρ.toNNReal N w700477 _ hint w795580
  have hβ : w (N.factorial : AlgebraicClosure K) = β (N.factorial : k) := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)), hw, ← map_natCast (algebraMap k K)]
    have h1 := hν (C (N.factorial : k))
    rw [aeval_C, (hP k β c ρ hρ).const] at h1
    exact_mod_cast h1
  rw [hA, hw, hw, hβ, ← NNReal.coe_le_coe] at key
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hρ.le,
    Derivation.restrictScalars_apply] at key
  linarith

end w439130.w893729.Val
