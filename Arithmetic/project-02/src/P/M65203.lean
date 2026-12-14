module
public import P.M56140
public import P.M40411

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private def w790823 {ι : Type} (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (w528699 i)

private def w626152 {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (w790823 T w528699).det else 0)
  else ∑ i, (w790823 T w528699).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (w528699 i)

private theorem w810171 {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, v992012 g (M i j)) (i j : n) :
    v992012 (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply v992012.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using w191211 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact w231464 g
  · exact h a b

theorem w859712 {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w991101 T w528699 x) (m : ℕ)
    (hm : ∀ i ∉ T, v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) :
    ∃ (w407988 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), v992012 (4 * (m + 1) ^ 2) w407988 ∧
      (∀ t j, v992012 (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x w407988 ≠ 0 ∧
      ∀ t j, aeval w w407988 * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have w513829 : ∀ i j, v992012 (2 * m) (w790823 T w528699 i j) :=
    fun i j => v992012.v282541 _ (hm i i.2)
  have w557112 : v992012 (k * (2 * m + k)) (w790823 T w528699).det := v992012.det _ w513829
  refine ⟨(w790823 T w528699).det, w626152 T w528699, v992012.mono (by omega) w557112, ?_, ?_, ?_⟩
  · intro t j
    unfold w626152
    split_ifs with hj w268762
    · exact v992012.mono (by omega) w557112
    · exact w231464 _
    · have := v992012.v078602 (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (w790823 T w528699).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (w528699 i))
        (fun i _ => v992012.mul (w810171 _ w513829 _ _)
          (v992012.v480196 (v992012.v282541 _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact v992012.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply w961853
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have w731994 := congrFun w573381 ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        w790823, Pi.zero_apply] at w731994
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← w731994]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (w790823 T w528699) with hJ'
    have w958299 : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [w738511 l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold w626152
    split_ifs with hj w268762
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, w958299]
      simp [w268762]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, w958299]
      simp [Subtype.ext_iff, w268762]
    have w317217 : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (w528699 i)) := by
      funext i
      have hc := w266774 (w528699 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [w958299, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have w652731 := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) w317217) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at w652731
    rw [AlgHom.map_det, ← hJ', w652731, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end w387988.w607049.w782690
