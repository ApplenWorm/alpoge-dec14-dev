import P.M61363
import P.M04318

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w439130.w772194.w438592.w265599.w655506

namespace w439130.w772194.w438592.w265599.w093113

open w439130.w772194

variable {N R n : ℕ}

private theorem w347016 (v : v506607 N) : star v ⬝ᵥ v = (w142498 v : ℂ) := by
  simp only [dotProduct, w142498, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem w674387 (s : Fin R → v506607 N) (c : Matrix (Fin R) (Fin R) ℂ) (η : v506607 N) :
    star η ⬝ᵥ w237570 s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [w237570, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem w201680 (w : v506607 n) : w142498 w = (star w ⬝ᵥ w).re := by
  rw [w347016, Complex.ofReal_re]

private theorem w222724 (w : v506607 n) : w098123 (1 : Matrix (Fin n) (Fin n) ℂ) w = w142498 w := by
  rw [w098123, one_mulVec, w201680]

private theorem w233448 (s : Fin R → v506607 N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (w237570 s c).IsHermitian := by
  unfold w237570 IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem w913174 (y : v506607 N) : (w080445 y).IsHermitian := by
  unfold w080445 IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem w643519 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : v506607 N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem w278861 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : v506607 N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have w795422 : ∀ u v : v506607 N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [w643519 hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have w264725 : ∀ u v : v506607 N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := w795422 u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (w795422 u v) ?_
    simpa using h2
  ext i j
  have h3 := w264725 (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem w763224 {y : v506607 N} (hy : w142498 y = 1) (v : v506607 N) :
    star y ⬝ᵥ w080445 y *ᵥ v = 0 := by
  rw [w080445, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    w347016, hy]
  simp

private theorem w135381 (y : v506607 N) (D : Matrix (Fin N) (Fin N) ℂ) (v : v506607 N) :
    star v ⬝ᵥ (w080445 y * D * w080445 y) *ᵥ v = star (w080445 y *ᵥ v) ⬝ᵥ D *ᵥ (w080445 y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (w913174 y).eq]

private theorem w358706 {c : Matrix (Fin R) (Fin R) ℂ} {y : v506607 N} {s : Fin R → v506607 N}
    {b : Fin n → v506607 N} (hy : w142498 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : v506607 N, ξ ⬝ᵥ y = 0 → w142498 (fun j => ξ ⬝ᵥ b j) = w098123 c fun i => ξ ⬝ᵥ s i) :
    w080445 y * (w237570 b 1 - w237570 s c) * w080445 y = 0 := by
  refine w278861 ?_ fun v => ?_
  · have hD : (w237570 b 1 - w237570 s c).IsHermitian :=
      (w233448 b isHermitian_one).sub (w233448 s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (w913174 y).eq, hD.eq, Matrix.mul_assoc]
  · rw [w135381]
    set η := w080445 y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, w763224 hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, w674387, w674387]
    rw [w201680] at h
    simp only [w098123, one_mulVec] at h ⊢
    linarith

private theorem w416694 (b : Fin n → v506607 N) :
    w237570 b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [w237570, one_apply, ite_smul]

private theorem w286762 {H : Matrix (Fin N) (Fin N) ℂ} {y : v506607 N} (w471291 : H *ᵥ y = 0) :
    H * w080445 y = H := by
  rw [w080445, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, w471291]
  simp

private theorem w346908 {H : Matrix (Fin N) (Fin N) ℂ} {y : v506607 N} (hH : H.IsHermitian)
    (w471291 : H *ᵥ y = 0) : w080445 y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, w471291, star_zero]
  rw [w080445, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem w885086 (y v : v506607 N) : w080445 y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [w080445, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem w504595 {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : v506607 N} {s : Fin R → v506607 N} {b : Fin n → v506607 N} (hy : w142498 y = 1) (hH : H.IsHermitian)
    (w471291 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : v506607 N, ξ ⬝ᵥ y = 0 → w142498 (fun j => ξ ⬝ᵥ b j) = w098123 c fun i => ξ ⬝ᵥ s i) :
    ∑ j, w098123 H (b j) = (H * w237570 s c).trace.re := by
  have hsum : ∑ j, w098123 H (b j) = (H * w237570 b 1).trace.re := by
    rw [w416694, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w098123, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have w579418 := w358706 hy hc hb
  have w592256 : (H * (w237570 b 1 - w237570 s c)).trace = 0 := by
    calc (H * (w237570 b 1 - w237570 s c)).trace
        = (w080445 y * (H * w080445 y * (w237570 b 1 - w237570 s c))).trace := by
          rw [w286762 w471291, ← Matrix.mul_assoc, w346908 hH w471291]
      _ = (H * (w080445 y * (w237570 b 1 - w237570 s c) * w080445 y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [w579418, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at w592256
  rw [w592256]

private theorem w922102 (hG : w915377) {y : v506607 N} (hy : w142498 y = 1) (b : Fin n → v506607 N) :
    v376252 (Fin.cons y b : Fin (n + 1) → v506607 N) = v376252 (N := N) fun j => w080445 y *ᵥ b j := by
  have w315725 : star y ⬝ᵥ y = 1 := by rw [w347016, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have w908846 : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → v506607 N) k) =
      Fin.cons y fun j => w080445 y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, w885086, Fin.succ_inj, sub_eq_neg_add]
  have w557112 : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have w269974 := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [w908846, w557112, norm_one, one_pow, one_mul] at w269974
  rw [← w269974, v376252, v376252, det_succ_row_zero, Fin.sum_univ_succ]
  have w576170 : ∀ j, star y ⬝ᵥ w080445 y *ᵥ b j = 0 := fun j => w763224 hy _
  simp [w315725, w576170]
  rfl

private theorem w197022 (hG : w915377) (B : Fin n → v506607 N) :
    w455640 n (w237570 B 1) = v376252 B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : w237570 B 1 = A * Aᴴ := by
    rw [w416694]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have w346771 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖v015178 B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : v015178 B α = (A.submatrix α id).det := by
      rw [v015178, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have w618006 := ((hG N n).1 B).1
  rw [w455640, hA]
  simp only [w346771]
  have w654061 : (∑ α, ‖v015178 B α‖ ^ 2) = w142498 (v015178 B) := rfl
  rw [w654061, ← w618006]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem w084883 {N R n : ℕ} (hG : w915377) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : v506607 N} {s : Fin R → v506607 N} {b : Fin n → v506607 N} (hy : w142498 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : v506607 N, ξ ⬝ᵥ y = 0 → w142498 (fun j => ξ ⬝ᵥ b j) = w098123 c fun i => ξ ⬝ᵥ s i) :
    v376252 (Fin.cons y b : Fin (n + 1) → v506607 N) = w455640 n (w080445 y * w237570 s c * w080445 y) := by
  have w579418 := w358706 hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at w579418
  have hP : w080445 y * w237570 b 1 * w080445 y = w237570 (fun j => w080445 y *ᵥ b j) 1 := by
    rw [w416694, w416694, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have w573381 : star (b j) ᵥ* w080445 y = star (w080445 y *ᵥ b j) := by
      rw [star_mulVec, (w913174 y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, w573381]
  rw [← w579418, hP, w197022 hG, w922102 hG hy]

end w439130.w772194.w438592.w265599.w093113
