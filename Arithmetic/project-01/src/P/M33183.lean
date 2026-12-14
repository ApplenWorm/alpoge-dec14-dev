import P.M37608

noncomputable section

open Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w025780.w306805

variable {N n : ℕ}

lemma w124187 (c : ℂ) (y : v506607 N) : w142498 (c • y) = ‖c‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma v160709 (c : ℂ) (y : v506607 N) (V : Fin n → v506607 N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → v506607 N) = c • (Fin.cons y V : Fin (n + 1) → v506607 N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma w025137 (hG : w915377) {k : ℕ} (c : ℂ) (B : Fin k → v506607 N) :
    v376252 (c • B) = ‖c‖ ^ (2 * k) * v376252 B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma w465583 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × v506607 k => w098123 (Matrix.of p.1) p.2 := by
  simp only [w098123, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma w086785 : Continuous fun v : v506607 N => w142498 v := by
  unfold w142498
  fun_prop

lemma w135473 {k : ℕ} : Continuous fun B : Fin k → v506607 N => v376252 B := by
  unfold v376252
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma w891607 {y V : v506607 N} (hy : y ≠ 0) :
    ContinuousAt (fun q : v506607 N × v506607 N => w189011 q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : v506607 N × v506607 N => w142498 q.1 * w142498 q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold w142498
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : v506607 N × v506607 N => w142498 q.1 ^ 2 :=
    (w086785.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (w584023 hy).ne')

lemma w065260 {C : Cone N n} {y V : v506607 N} (h : C.v864413 y V) (c : ℂ) :
    C.v864413 y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma w071434 (hG : w915377) {k : ℕ} {B : Fin k → v506607 N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      v376252 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * v376252 B := by
  have h := (hG N k).1 B
  have hg : v376252 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * v376252 B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end w439130.w772194.w438592.w025780.w306805
