import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w438592.w246810.w939364

variable {N M k : ℕ}

def w152693 (F : Fin k → v506607 N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def w270753 (F : Fin k → v506607 N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma w811386 (F : Fin k → v506607 N) :
    w152693 F = w270753 F * ((w270753 F)ᴴ * w270753 F)⁻¹ * (w270753 F)ᴴ := rfl

private lemma w503294 (F : Fin k → v506607 N) (c : Fin k → ℂ) : w270753 F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [w270753, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma w324760 (F : Fin k → v506607 N) (c : Fin k → ℂ) :
    w270753 F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [w503294]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma w939349 {F : Fin k → v506607 N} (hF : LinearIndependent ℂ F) :
    ((w270753 F)ᴴ * w270753 F).det ≠ 0 := by
  intro h
  obtain ⟨v, w573381, w961853⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (w270753 F *ᵥ v) ⬝ᵥ (w270753 F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, w961853, dotProduct_zero]
  have h2 : w270753 F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [w503294] at h2
  exact w573381 (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem w517573 (F : Fin k → v506607 N) (V : v506607 N) :
    w152693 F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [w811386, ← mulVec_mulVec, ← mulVec_mulVec]
  exact w324760 _ _

theorem w019005 {F : Fin k → v506607 N} (hF : LinearIndependent ℂ F) {W : v506607 N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : w152693 F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← w503294, mulVec_mulVec, w811386,
    show w270753 F * ((w270753 F)ᴴ * w270753 F)⁻¹ * (w270753 F)ᴴ * w270753 F =
      w270753 F * (((w270753 F)ᴴ * w270753 F)⁻¹ * ((w270753 F)ᴴ * w270753 F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (w939349 hF)), Matrix.mul_one]

private lemma w859395 {F F' : Fin k → v506607 N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : w152693 F' * w270753 F = w270753 F := by
  ext i a
  have := congrFun (w019005 hF' (h a)) i
  simpa [w270753, mul_apply, mulVec, dotProduct] using this

private lemma w643739 (F : Fin k → v506607 N) : (w152693 F)ᴴ = w152693 F := by
  simp [w811386, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma w244670 {F F' : Fin k → v506607 N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    w152693 F' * w152693 F = w152693 F := by
  rw [w811386 F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    w859395 hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem w898089 {F F' : Fin k → v506607 N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : w152693 F = w152693 F' := by
  calc w152693 F = (w152693 F' * w152693 F)ᴴ := by
        rw [w244670 hF' h.le, w643739]
    _ = w152693 F * w152693 F' := by
        rw [conjTranspose_mul, w643739, w643739]
    _ = w152693 F' := w244670 hF h.ge

theorem w242621 {X : Type} [TopologicalSpace X] {F : X → Fin k → v506607 N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => w152693 (F x)) x := by
  have hcols : Continuous fun F : Fin k → v506607 N => w270753 F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → v506607 N => (w270753 F)ᴴ * w270753 F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → v506607 N => ((w270753 F)ᴴ * w270753 F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (w939349 hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have w286148 : ContinuousAt (fun F : Fin k → v506607 N => (w270753 F, ((w270753 F)ᴴ * w270753 F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → v506607 N => w152693 F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → v506607 N => (w270753 F, ((w270753 F)ᴴ * w270753 F)⁻¹)) hΦ.continuousAt w286148
  exact ContinuousAt.comp (g := fun F : Fin k → v506607 N => w152693 F) hP hc

def w903633 (y : v506607 M) : Matrix (Fin M) (Fin M) ℂ :=
  ((w142498 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((w142498 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma w347016 (w : v506607 M) : star w ⬝ᵥ w = (w142498 w : ℂ) := by
  simp [dotProduct, w142498, Complex.conj_mul']

theorem w510392 (y w : v506607 M) : star w ⬝ᵥ w903633 y *ᵥ w = (w189011 y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [w903633, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, w347016, h1]
  rw [Complex.star_def, Complex.mul_conj', w189011]
  by_cases hy : w142498 y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem w515565 (hG : w915377) {y : v506607 M} (hy : y ≠ 0) : (w903633 y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, w903633, conjTranspose_sub, conjTranspose_smul]
  · rw [w510392]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma w257996 {y : v506607 M} (hy : y ≠ 0) : w142498 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem w447891 {y : v506607 M} (hy : y ≠ 0) : ContinuousAt w903633 y := by
  have hc : Continuous fun y : v506607 M => (w142498 y : ℂ) := by
    unfold w142498
    fun_prop
  have w713276 : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast w257996 hy
  change ContinuousAt (fun y : v506607 M => ((w142498 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((w142498 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ w713276).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 w713276)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem w193874 {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : v506607 M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem w581469 (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : v506607 N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end w439130.w772194.w438592.w246810.w939364
