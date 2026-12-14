import Mathlib
import P.M36557

set_option autoImplicit false

namespace w581521.w632733

open Matrix

section
variable {e r : ℕ}

def w535593 (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def w840196 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m) k') / z (w535593 j m) j
    else m i k

theorem w385221 (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem w998297 (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem w354888 (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    w535593 j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [w535593]

theorem w320580 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (w004750 : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    w840196 z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [w840196, w354888]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [w385221, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, w998297 (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self w004750, mul_one]
  · simp [hk]

theorem w656675 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    w840196 z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m + t • ξ) k') /
        z (w535593 j m + t • ξ) j else m i k := by
  have hcol : w535593 j (m + t • fun i k => if k = j then ξ i else 0) = w535593 j m + t • ξ := by
    funext i; simp [w535593]
  funext i k
  simp only [w840196, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem w331322 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (w976298 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (w573381 : w535593 j m ∈ Ω)
    (w004750 : z (w535593 j m) j ≠ 0) : DifferentiableAt ℂ (w840196 z j) m := by
  have hcol : DifferentiableAt ℂ (w535593 (e := e) j) m := by
    unfold w535593; fun_prop
  have w100591 : DifferentiableAt ℂ (fun m => z (w535593 j m)) m :=
    (hz.differentiableAt (w976298.mem_nhds w573381)).comp m hcol
  have w579332 : ∀ k', DifferentiableAt ℂ (fun m => z (w535593 j m) k') m :=
    fun k' => differentiableAt_pi.mp w100591 k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [w840196, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (w579332 k')
    exact hs.neg.mul ((w579332 j).inv w004750)
  · simp only [w840196, hk, if_false]
    fun_prop

theorem w112273 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (w976298 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (w573381 : w535593 j m ∈ Ω) (w004750 : z (w535593 j m) j ≠ 0)
    (w441061 : Matrix.of (w840196 z j m) *ᵥ fderiv ℂ z (w535593 j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => w840196 z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have w775185 : HasFDerivAt z (fderiv ℂ z (w535593 j m)) (w535593 j m) :=
    (hz.differentiableAt (w976298.mem_nhds w573381)).hasFDerivAt
  have w706694 : HasDerivAt (fun t : ℂ => w535593 j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (w535593 j m)
  have w512847 : HasDerivAt (fun t : ℂ => z (w535593 j m + t • ξ)) (fderiv ℂ z (w535593 j m) ξ) 0 :=
    w775185.comp_hasDerivAt_of_eq 0 w706694 (by simp)
  have w806963 : ∀ k', HasDerivAt (fun t : ℂ => z (w535593 j m + t • ξ) k') (fderiv ℂ z (w535593 j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp w512847 k'
  rw [funext (w656675 z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (w535593 j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (w806963 k').const_mul _)
    have w333658 : z (w535593 j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using w004750
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m + t • ξ) k')
      (d := fun t : ℂ => z (w535593 j m + t • ξ) j) hN.neg (w806963 j) w333658
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun w441061 i
    rw [w385221, Pi.zero_apply] at h1
    have h2 : ∀ k', w840196 z j m i k' * fderiv ℂ z (w535593 j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (w535593 j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m) k') /
          z (w535593 j m) j * fderiv ℂ z (w535593 j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [w840196]
      · simp [w840196, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m) k') / z (w535593 j m) j *
        fderiv ℂ z (w535593 j m) ξ j * z (w535593 j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (w535593 j m) k') * fderiv ℂ z (w535593 j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ w004750]
    linear_combination (-z (w535593 j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem w613422 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (w976298 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (w573381 : w535593 j m ∈ Ω) (w004750 : z (w535593 j m) j ≠ 0)
    (w441061 : Matrix.of (w840196 z j m) *ᵥ fderiv ℂ z (w535593 j m) ξ = 0) :
    fderiv ℂ (w840196 z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => w840196 z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (w840196 z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (w331322 z Ω w976298 hz j m w573381 w004750).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (w112273 z Ω w976298 hz j m ξ w573381 w004750 w441061)

end

theorem w104932 : w129353 := by
  intro e r Ω z w976298 hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | w535593 j m ∈ Ω ∧ z (w535593 j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (w840196 z j m) *ᵥ fderiv ℂ z (w535593 j m) ξ = 0}
  have w532567 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (w840196 z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (w840196 z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((w331322 z Ω w976298 hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨w573381, w004750, ξ, hξ, w441061⟩ := hm
      show LinearMap.det ((fderiv ℂ (w840196 z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact w613422 z Ω w976298 hz j m ξ w573381 w004750 w441061
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, w840196 z j '' S j) = 0 := MeasureTheory.measure_iUnion_null w532567
  have hD : Dense (⋃ j, w840196 z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v w573381 w525928 hcz ξ hξ
  by_contra w713276
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact w525928 (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, w713276, ?_⟩,
    w320580 z j c v hj hcz⟩)
  · rw [w354888]; exact w573381
  · rw [w354888]; exact hj
  · rw [w320580 z j c v hj hcz, w354888]; exact hξ

end w581521.w632733
