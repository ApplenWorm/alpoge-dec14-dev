import P.M96061

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580

namespace w439130.w733592.w965082

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem w306198 {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← w795580, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def w305145 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem w913768 (P : MvPolynomial (Fin (M + 1)) k) :
    (w305145 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem w064310 {v : Fin (M + 1) → F} (w573381 : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (w305145 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [w305145, w573381, map_sum]

theorem w494027 (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (w305145 P) := by
  rw [← w064310 (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    w306198 (w913768 P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def w868847 (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem w484030 {a b : K} {PQ w043633 : MvPolynomial σ k × MvPolynomial σ k} (ha : w868847 x v a PQ)
    (hb : w868847 x v b w043633) :
    w868847 x v (a + b) (PQ.1 * w043633.2 + w043633.1 * PQ.2, PQ.2 * w043633.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x w043633.2 * ha.2 + aeval x PQ.2 * hb.2

theorem w927491 {a b : K} {PQ w043633 : MvPolynomial σ k × MvPolynomial σ k} (ha : w868847 x v a PQ)
    (hb : w868847 x v b w043633) : w868847 x v (a * b) (PQ.1 * w043633.1, PQ.2 * w043633.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x w043633.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem w105825 {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : w868847 x v a PQ) :
    w868847 x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem w805846 (c : k) : w868847 x v (algebraMap k K c) (C c, 1) := by
  simp [w868847]

theorem w552215 (i : σ) : w868847 x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [w868847]

variable (k x v) in
def w216235 : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem w205335 (w573381 : w216235 k x v) {a : K} {PQ w043633 : MvPolynomial σ k × MvPolynomial σ k}
    (h : w868847 x v a PQ) (h' : w868847 x v a w043633) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v w043633.1 / aeval v w043633.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := w573381 (PQ.1 * w043633.2 - w043633.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def w766594 : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, w868847 x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, w927491 ha hb⟩
  one_mem' := ⟨(1, 1), by simp [w868847]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, w484030 ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [w868847]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, w105825 ha⟩

theorem w155970 {a : K} :
    a ∈ w766594 k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, w868847 x v a PQ :=
  Iff.rfl

variable (k x v) in
def v022325 (a : w766594 k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (w155970.mp a.2).choose

theorem w431679 (a : w766594 k x v) : w868847 x v a (v022325 k x v a) :=
  (w155970.mp a.2).choose_spec

variable (k x v) in
def w506649 (a : w766594 k x v) : F := aeval v (v022325 k x v a).1 / aeval v (v022325 k x v a).2

theorem w306750 (w573381 : w216235 k x v) {a : w766594 k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : w868847 x v a PQ) :
    w506649 k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  w205335 w573381 (w431679 a) h

def w818028 (w573381 : w216235 k x v) : v294081 K F where
  A := w766594 k x v
  φ :=
    { toFun := w506649 k x v
      map_one' := by
        rw [w306750 w573381 (a := 1) (PQ := (1, 1)) (by simp [w868847])]
        simp
      map_mul' := fun a b => by
        rw [w306750 w573381 (w927491 (w431679 a) (w431679 b)), w506649,
          w506649, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [w306750 w573381 (a := 0) (PQ := (0, 1)) (by simp [w868847])]
        simp
      map_add' := fun a b => by
        rw [w306750 w573381 (w484030 (w431679 a) (w431679 b)), w506649,
          w506649, div_add_div _ _ (w431679 a).1 (w431679 b).1]
        simp only [map_mul, map_add]
        ring }

theorem w660731 (w573381 : w216235 k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : w868847 x v a PQ) : (w818028 w573381).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (w818028 w573381).A := ⟨PQ, h⟩
  simp only [v294081.val, ha, ↓reduceDIte]
  exact w306750 w573381 (a := ⟨a, ha⟩) h

end Fractions

end w439130.w733592.w965082

namespace w439130.w733592

open w965082

theorem w325104 : w170853 := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.w501751 ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, w305145 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => w913768 _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, w064310 Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have w404670 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have w573381 : w216235 k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [w494027 y h0, hy.2 _ _ (w913768 P)
        (by rw [w064310 Y.x_zero]; exact hP), mul_zero]
    refine ⟨w818028 w573381, fun t ht => w155970.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨w155970.mpr ⟨_, w552215 i⟩, ?_⟩⟩
    · rw [w494027 y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (w404670 t ht)
    · rw [w660731 w573381 (w805846 c)]
      simp
    · rw [w660731 w573381 (w552215 i)]
      simp [h0]

end w439130.w733592
