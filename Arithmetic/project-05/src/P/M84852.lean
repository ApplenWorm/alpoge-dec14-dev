module
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w607049.w726380
open MvPolynomial w439130.V.w618655

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def v686540 (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, v992012 b A ∧ f * aeval w J ^ N = aeval w A

theorem v686540.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : v686540 w J N b f) (hb : b ≤ b') :
    v686540 w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, v992012.mono hb hA, he⟩

theorem w606884 {b : ℕ} {P : MvPolynomial ι ℤ} (hP : v992012 b P) :
    v686540 w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem v686540.v121055 {N b : ℕ} {f f' : MvPowerSeries T F} (h : v686540 w J N b f)
    (h' : v686540 w J N b f') : v686540 w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', w681963⟩ := h'
  exact ⟨A - A', v992012.v121055 hA hA', by rw [sub_mul, he, w681963, map_sub]⟩

theorem v686540.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : v686540 w J N b f)
    (h' : v686540 w J N' b' f') : v686540 w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', w681963⟩ := h'
  refine ⟨A * A', v992012.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← w681963, pow_add]
  ring

theorem v686540.v078602 {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, v686540 w J N b (f i)) : v686540 w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, v992012.v078602 s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem v686540.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, v686540 w J N b (M i j)) :
    v686540 w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, v992012.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end w387988.w607049.w726380
