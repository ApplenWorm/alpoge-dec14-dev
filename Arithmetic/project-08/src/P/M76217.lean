module
public import P.M72369

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w374404
open w351061 NumberField MvPolynomial Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750

section Val
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w557432 {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [w439130.V.v294081.val, hf]

theorem w008794 {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [w439130.V.v294081.val, hf]

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem v854966 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [w557432 z (z.A.add_mem hf hg), w557432 z hf, w557432 z hg, ← map_add]; rfl

theorem v939105 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [w557432 z (z.A.mul_mem hf hg), w557432 z hf, w557432 z hg, ← map_mul]; rfl

theorem v286949 {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [w557432 z (z.A.neg_mem hf), w557432 z hf, ← map_neg]; rfl

theorem v701206 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [w557432 z (z.A.sub_mem hf hg), w557432 z hf, w557432 z hg, ← map_sub]; rfl

theorem v245946 (n : ℤ) : z.val (n : K) = n := by
  rw [w557432 z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem v855644 {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [w557432 z (z.A.pow_mem hf n), w557432 z hf, ← map_pow]; rfl

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v767216]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      v854966 z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w427006 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v511997]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      v939105 z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w835024 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem w722807 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [w557432 z (w835024 z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, w835024 z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w439130.V.v294081.val, dif_pos (hM i j)]; rfl

theorem v122144 (hz : v547350 z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have w029106 : f ≠ 0 := by rintro rfl; exact h0 (v767216 z)
  rw [← v939105 z hi hf, inv_mul_cancel₀ w029106, v511997]

theorem v834441 (hz : v547350 z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, w573381⟩ := v122144 z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [v939105 z hf hi, w573381]⟩

end Val
end w439130.v262029.w374723.w374404
