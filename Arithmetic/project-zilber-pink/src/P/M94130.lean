module
public import P.M25131
public import P.M83406
public import P.M80787
public import P.M49581
public import P.M20613
public import P.M54693
public import P.M68111

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w096423
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w422518 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem w863662 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : w223589 L σ * w223589 L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, w223589, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem w036713 (e : ℕ) :
    w223589 L (w422518 e).symm * (w788089 Unit (Fin e)).map (Int.castRingHom L) = w904492.w271316 (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, w223589, w788089, Matrix.map_apply, w904492.w271316, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [w422518]
    exact (ite_self _).symm
  | succ i =>
    simp [w422518]
    by_cases hij : j = i
    · subst hij; simp
    · have w713276 : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, w713276]

omit [NumberField L] [IsGalois ℚ L] in
theorem w426700 (e : ℕ) :
    (w179921 Unit (Fin e)).map (Int.castRingHom L) * w223589 L (w422518 e) = w904492.w781849 ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, w223589, w179921, Matrix.map_apply, w904492.w781849, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [w422518]
  | succ i => simp [w422518]

theorem w797744 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w598447 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k), E.w932892 (0, 1) → ∀ e : ℕ,
    h.w445346 (E.w915440 (e + 1)) ≤ h.w445346 (E.w915440 e) + h.w445346 ((E.w915440 (e + 1)).map (w904492.w781849 ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := w797744 h E (e + 1)
  set S := E.w915440 (e + 1) with hS
  set σ := w422518 e
  have w106157 : h.W.v968609 (S.map (w223589 L σ)) := v747052.v968609.map _ hw
  have w469651 := h.toExt.w759444 (κ := Unit) (κ' := Fin e) (S.map (w223589 L σ)) w106157
  have w795422 : h.w445346 (S.map (w223589 L σ)) = h.w445346 S := h.toExt.w756016 σ S hw
  have w479898 : E.w932892 (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [w904492.v999155.v957874, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (w223589 L σ)).v663963 ((w788089 Unit (Fin e)).map (Int.castRingHom L)) = E.w915440 e := by
    rw [v747052.Sub.w922803 (w863662 σ)
      (by simpa using w863662 (L := L) σ.symm), v747052.Sub.v915491,
      w036713, hS]
    exact E.tov999155.w933833 w479898 e
  have w428092 : (S.map (w223589 L σ)).map ((w179921 Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (w904492.w781849 ((0 : L), (1 : L)) (e + 1)) := by
    rw [v747052.Sub.v708928, w426700]
  rw [hcomap, w428092, w795422] at w469651
  have w240723 : 0 ≤ h.A.v918804 (v675756 h.ω (tov129527 (w179921 Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (w223589 L σ))) /
      Fintype.card h.D :=
    div_nonneg (w773256.w827549 _ (h.w918207 _ w106157)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at w469651
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have w463900 : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left w463900 he
  nlinarith

end w096423
end w883580.Field
