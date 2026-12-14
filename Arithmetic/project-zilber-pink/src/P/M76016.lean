import P.M91580
import P.M05261
import P.M06319
import P.M88500

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v568754
open Matrix Complex Set Filter Topology w174642.B w174642.w370419
open w581521.w964983 (v930430 w488775)
open w174642.w942788 (v780494 w871141 w950665 w051792 w363392 w561160 w313531 w778835 w072770 w783438)
open w174642.w484517 (w964983 v469795 w231635 w463943)
variable {D : w063846} {y : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}

theorem v749107 (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem v929462 (D : w063846) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem w307075 (y : w295602 D.n ℝ) : w871141 (ad D.L ℝ y) = D.w046811 y := w085627 y
theorem w577540 (y : w295602 D.n ℝ) : D.v132842 y = v780494 (D.w046811 y) := by
  rw [w063846.v132842, v780494, sq]
  module
theorem w609983 (y b : w295602 D.n ℝ) : D.w046811 y *ᵥ v337716 b = v337716 (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← w307075]
  simp [v337716, mulVec, dotProduct]
theorem w852472 {k : ℕ} (hk : k = w293545 D.L y) (h : y ∈ w715738 D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : w871141 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.v132842 y = B * ((Bᴴ * w825663 D.L ℂ * B)⁻¹ * (Bᴴ * w825663 D.L ℂ)) := by
  subst hk
  rw [w577540, ← w307075]
  exact w561160 (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem w865828 (hc : Lie.w725101) (h : y ∈ D.X) : w293545 D.L D.y₀ = w293545 D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [w293545, w293545, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem w633165 {b : w295602 D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.w046811 y *ᵥ Lie.w596062 D.L y b = -I • Lie.w596062 D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.w596062, Lie.w059037, mulVec_add, mulVec_smul, w609983, w609983, e, show v337716 (-b) = -v337716 b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem w661425 (x v : w295602 D.n ℂ) : v ᵥ* w825663 D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* w825663 D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (w650301 x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem w447193 (ξ : w295602 D.n ℂ) : (D.e2 ξ)ᴴ * w825663 D.L ℂ = w825663 D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * w825663 D.L ℂ = w825663 D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (w650301 _)
  simp only [w063846.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem w559466 (ξ : w295602 D.n ℂ) : w964983 D.e2 ξ := by
  have a : w964983 (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold w063846.e2
  simpa only [← sq] using ((w964983.const 1).add a).add (w964983.smul 2⁻¹ (a.mul a))
theorem v673867 {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.w046811 y *ᵥ ξ = -I • ξ) (e : D.w046811 y * B = I • B) :
    D.v132842 y * (D.e2 ξ * B) = B ∧ v337716 y ᵥ* w825663 D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* w825663 D.L ℂ ᵥ* B := by
  have c : D.w046811 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.w046811 y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', w063846.w046811, ← w343292, ← w063846.w046811, w, w945512, map_smul, w945512]
  have c1 : D.w046811 y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.w046811 y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : v337716 y ᵥ* w825663 D.L ℂ ᵥ* D.w046811 y = 0 := by
    rw [w063846.w046811, w661425, show ad D.L ℂ (v337716 y) *ᵥ v337716 y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (w605519 (v337716 y) (v337716 y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.w046811 y * Z = s • Z → v337716 y ᵥ* w825663 D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [w063846.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [w063846.v132842, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, w661425, w605519, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← w063846.w046811, w,
      smul_vecMul, smul_vecMul]

theorem w405855 : w832856 := fun hc co D => by
  obtain ⟨B, C₀, w246440, hB⟩ := v469795 D.mem
  have e0 : D.w046811 D.y₀ * B = I • B := w231635 fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have w085608 : w012146 D.L D.y₀ D.y₀ B := ⟨v929462 D, (congrArg (· * B) (w307075 _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [w246440, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have w586492 : (Bᴴ * w825663 D.L ℂ * B).det ≠ 0 := w174642.w942788.v376252 w085608
  have s0 := w852472 rfl D.mem (B := B) w085608.2.1 w085608.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * w825663 D.L ℂ) w586492.isUnit
  have w674330 := nonsing_inv_mul _ w586492.isUnit
  have s1 : D.v132842 D.y₀ = B * ((Bᴴ * w825663 D.L ℂ * B)⁻¹ * Bᴴ) * w825663 D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at w674330
  generalize (Bᴴ * w825663 D.L ℂ * B)⁻¹ * (Bᴴ * w825663 D.L ℂ) = C at s0 i0 w674330
  generalize (Bᴴ * w825663 D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have w621253 : ∀ y, v795964 D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have w825404 : ∀ (g : w427199 D.n ℂ) y, (C * (g * v795964 D B y)).det = D.w825404 g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * v795964 D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, w674330, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, w063846.w825404, s0, w621253]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • v337716 D.y₀ ᵥ* w825663 D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 w586492, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (w964983.const C).mul (w964983.v011996 F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (v337716 D.y₀ ᵥ* w825663 D.L ℂ) k)).mul ((((w964983.v011996 F).mul (a.v308409 d)).mul (w964983.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (v929462 D)).2.2 b hb).1
  have w := w633165 hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B w085608
  rw [← c1] at w f1
  generalize Lie.w389865 D.L D.y₀ b = y at hy w f1
  clear hb c1 hB w246440
  replace f1 : w012146 D.L D.y₀ y (v795964 D B y) := f1
  obtain ⟨w247127, w187560⟩ := v673867 w e0
  have c2 : C * v795964 D B y = 1 := by
    have := congrArg (C * ·) w247127
    simp only [s0, ← Matrix.mul_assoc C, w674330, Matrix.one_mul] at this
    rw [w621253, ← Matrix.mul_assoc]
    exact this
  have g1 : ((v795964 D B y)ᴴ * w825663 D.L ℂ * v795964 D B y).det ≠ 0 := w174642.w942788.v376252 f1
  have s2 := w852472 (w865828 hc hy) (v749107 hy) (B := v795964 D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (w293545 D.L D.y₀)) ℂ, D.v132842 y * F = v795964 D B y * (C * (D.v132842 y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.v132842 y * F = v795964 D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((v795964 D B y)ᴴ * w825663 D.L ℂ * v795964 D B y).det = (Bᴴ * w825663 D.L ℂ * B).det * D.w825404 (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← w825404, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← w447193, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have w731638 : ((v795964 D B y)ᴴ * w825663 D.L ℂ * v795964 D B y).det * (C * (D.v132842 y * B)).det = star (Bᴴ * w825663 D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, w577540, ← w307075, w363392 (B := v795964 D B y) (w313531 y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, w072770, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (w012146 D.L D.y₀ y) (k B)).mpr (w120596 f1 (right_ne_zero_of_mul
    (w731638.trans_ne (star_ne_zero.2 w586492)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => w825404 g y, fun F f => ?_⟩
  · have := congrArg norm w731638
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 w586492), mul_comm] at this
    exact this
  have w456038 := k (of F)
  rw [w577540, ← w307075, w051792 (D := w871141 _) f.2.1] at w456038
  clear k g1 g2 w731638 s2 c2 w247127 w825404 i0 w674330 s0 w586492 w085608 e0 f1
  have d : (C * of F).det ≠ 0 := w783438 (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank w456038)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, w456038, rfl⟩
  have w475049 : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) w456038).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have w303567 : D.co D.y₀ y ᵥ* w825663 D.L ℂ ᵥ* D.w046811 D.y₀ = I • D.co D.y₀ y ᵥ* w825663 D.L ℂ := by
    rw [w063846.w046811, w661425, ← w063846.w046811, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (w084195 (R := ℂ) D.mem).isUnit) ?_
  simp only [w475049]
  rw [← vecMul_vecMul _ _ H, w187560, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, w063846.v132842, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.w046811 _), w303567, smul_vecMul, w303567]
  match_scalars
  linear_combination -I_mul_I

theorem w036984 (h : y ∈ w715738 D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.w046811 y *ᵥ ξ = -I • ξ) ∧
    (D.w046811 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.w046811 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [w063846.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := w778835 h
  rw [w307075, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [w063846.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem w619257 (w : D.w046811 y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.w596062 D.L y (fun i => (ξ i).re) = ξ := by
  rw [← w307075] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.w596062, Lie.w059037, a]
  exact Complex.ext (by simp [v337716]) (by simp [v337716])
theorem w235929 (y b : w295602 D.n ℝ) : (fun i => (Lie.w596062 D.L y b i).re) = b := funext fun i => by simp [Lie.w596062, v337716]
theorem w754513 (h : y ∈ w715738 D.L) {b : w295602 D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.w814766 D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := w343292 (L := D.L) y b
  have c2 := w343292 (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have w915672 := h.1
  have w905775 := w650301 (L := D.L) b
  have q : (Lie.w814766 D.L y)ᵀ = Lie.w814766 D.L y := h.2.1.eq
  rw [e, w945512 (-b), map_neg, ← w945512, c1] at c2
  have t : Lie.w814766 D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.w814766 D.L y := by
    rw [Lie.w814766, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at w905775
    generalize ad D.L ℝ b = N at c2 w905775
    generalize ad D.L ℝ y = A at c2 w915672
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + w915672 * N * A + A * N * w915672
    have w617143 : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - w915672 * N * (A * A * A + A * A * A) + A * N * w915672 + A * N * w915672
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) w617143 + w617143 - z0)
    have w020316 : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) w905775 * (1 + (A ^ 2 + A ^ 2)) - w825663 D.L ℝ * (w020316 + w020316)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem w370994 {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem w660095 : Continuous D.v132842 := by
  have a : Continuous D.w046811 := w370994.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem w589918 : w774911 := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, w464246, -, h⟩ := fr D
  obtain ⟨w723868, -, w236842, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (v929462 D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.w596062 D.L D.y₀ '' Lie.v142819 D.L D.y₀ := by
    rw [w063846.X, ← w723868.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : w295602 D.n ℂ) i => (ξ i).re := by fun_prop
  have w032096 := (w370994 (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.v132842 y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : w295602 D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.w814766 D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.w389865 D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.v132842 y * of B : Matrix _ _ ℂ)) ((w464246 _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (w660095.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (w236842.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.w596062 Lie.w059037 v337716 mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.w814766 D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((w032096.comp (continuous_fst (Y := w295602 D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v w573381 => (this.tendsto (ξ, v)).eventually_const_lt (u v w573381)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v w573381 => ?_, (w036984 D.mem).1.2 (w633165 hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [w235929]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, w573381⟩)
    obtain ⟨a, e⟩ := w619257 ((w036984 D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (w754513 D.mem a) fun v w573381 => ?_⟩, e⟩
    have n := norm_pos_iff.2 w573381
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : w427199 D.n ℝ))).sub w032096
    simp only [Lie.w389865, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add w032096)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (w235929 _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := w723868.surjOn hy
    simp only [c1 b hb, w235929]

theorem w257646 : w002741 := fun fr ch D => by
  obtain ⟨B, T, d, _, -, w464246, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, w915672⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (w036984 D.mem).2 ((w036984 D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((w964983.const (D.v132842 D.y₀ * g)).mul (w559466 ξ)).mul (w964983.const (D.v132842 D.y₀))).add
    (w964983.const (1 - D.v132842 D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => w174642.w247140.w464246 (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (w677642 a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (w656176 ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (w656176 ℂ γ * (D.e2 ξ * of B)) i j) ((w464246 _).2 (u1.trans_ne u0))
      ((w964983.const _).mul ((w559466 _).mul (w964983.const _))).v361912).differentiableAt.differentiableWithinAt
  · choose φ f1 w207706 using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (w207706 i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, w247127, w187560⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (w174642.w247140.w575620 (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) w247127 ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((w207706 i y hy).trans (congrArg _ v)).symm).trans_le (w187560 i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((w915672 y hy).symm.trans (congrArg ψ v))).trans_le b

end w581521.v568754
