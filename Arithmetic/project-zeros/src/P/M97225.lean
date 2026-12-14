module

public import P.M00675
public import P.M66627

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix

variable {A : v746865} (d : v622112 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w948305 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ v747052.Sub.v663963 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have w573381 := d.w912273 hS t' t
  have hc : v747052.Sub.v663963 (t' * t) (⊥ : A.M.Sub μ) = v747052.Sub.v663963 t (v747052.Sub.v663963 t' ⊥) :=
    (v747052.Sub.v915491 t' t ⊥).symm
  have hle : v747052.Sub.v663963 t (⊥ : A.M.Sub κ) ≤ v747052.Sub.v663963 (t' * t) ⊥ := by
    rw [hc]; exact v747052.Sub.v698166 t bot_le
  have w441061 : S ⊓ v747052.Sub.v663963 (t' * t) ⊥ ⊓ v747052.Sub.v663963 t ⊥ = S ⊓ v747052.Sub.v663963 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have w428092 : (S ⊓ v747052.Sub.v663963 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ v747052.Sub.v663963 t' ⊥ := by
    rw [hc, v747052.Sub.w394889]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (v747052.Sub.v708928 t' t S).symm
  simp only [tor, w441061, w428092, hmm]
  linarith

theorem w835527 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    tor d S (w837720 ℚ t) = A.v918804 t S := by
  simp only [tor, d.w830389 hS, v622112.w907786, v746865.v569334, v746865.w373349]
  ring

theorem v413650.w827549 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.v918804 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem w967334 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (w837720 ℚ t) := by
  rw [w835527 d hS]
  exact v413650.w827549 t S

theorem v413650.w737063 (s t : Matrix κ ι ℤ) : w837720 ℚ (s - t) = w837720 ℚ s - w837720 ℚ t := by
  ext i j
  simp [w837720]

theorem v413650.w672750 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem v413650.w073068 (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 ℚ (u * t) = w837720 ℚ u * w837720 ℚ t := by
  ext i j
  simp [w837720, Matrix.mul_apply]

theorem v413650.w128418 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ v747052.Sub.v663963 (w837720 ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    w357961.v089970 A.M.W (w837720 ℚ u) (w357961.v089970 A.M.W (w837720 ℚ t) x) = x := by
  have h2 := v747052.Sub.v205885.mp ((v747052.Sub.v186788.mp h) hx)
  rw [v413650.w737063, v413650.w672750, w357961.w234840, w357961.v834731, v413650.w073068, w357961.w963817] at h2
  simp only [v747052.Sub.v254729, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem v413650.w933673 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ v747052.Sub.v663963 (w837720 ℚ (u * t - 1)) ⊥) :
    v746865.v569334 (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v105341, Submodule.mem_inf] at hx
  have h1 := v747052.Sub.v205885.mp hx.2
  rw [v413650.w073068, w357961.w963817, v413650.w128418 t u h hx.1] at h1
  simpa only [v747052.Sub.v254729] using h1

theorem v413650.w801369 [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ v747052.Sub.v663963 (w837720 ℚ (u * t - 1)) ⊥) :
    v746865.v569334 u (v746865.w373349 t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [v747052.Sub.v186788]
  intro y hy
  rw [v747052.Sub.v105341, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy.1
  have h1 := v747052.Sub.v205885.mp hy.2
  rw [v413650.w128418 t u h hx] at h1
  simp only [v747052.Sub.v254729, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem w774111 [DecidableEq ι] {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ v747052.Sub.v663963 (w837720 ℚ (u * t - 1)) ⊥) :
    A.v918804 t S = 0 ∧ A.v918804 u (v746865.w373349 t S) = 0 := by
  have hl : ∀ ℓ, A.w546686 ℓ u (v746865.w373349 t S) = 0 ∧ A.w546686 ℓ t S = 0 := by
    intro ℓ
    have hm := v746865.w084943 ℓ u t S
    rw [w748890.w643202 ℓ (t' := 1) (by rw [← v413650.w737063]; exact h),
      v746865.w299091 ℓ (mul_one (1 : Matrix ι ι ℤ)) S, v413650.w933673 t u h,
      v413650.w801369 t u h, v746865.w422231,
      (A.pl ℓ).T.w644840 bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨w748890.w037773 fun ℓ => (hl ℓ).2, w748890.w037773 fun ℓ => (hl ℓ).1⟩

theorem w469767 [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.v968609 S)
    (hS' : A.v968609 S') (t' : Matrix ι κ ℤ) (h : v746865.w373349 t' S' ≤ S) :
    A.v918804 (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (w550236 S S') = 0 := by
  classical
  have w102701 : v746865.w373349 (1 : Matrix ι ι ℤ) S = S := by
    simp only [v746865.w373349, v413650.w672750, v747052.Sub.v117787]
  apply w748890.w037773
  intro ℓ
  have hp := w748890.w995423 ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [w102701]; exact h)
  rw [v746865.w299091 ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end w920300.w403676
