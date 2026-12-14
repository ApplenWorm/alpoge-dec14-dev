import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val NumberField
open scoped Classical NNReal

theorem w363551 {E : Type} [Field E] [Algebra E w687479] {r : ℕ} (A : Matrix (Fin r) (Fin r) w687479)
    (h : ∀ i j, w231743 E (A i j)) : w231743 E A.det := by
  choose c hc using h
  refine ⟨(Matrix.of c).det, ?_⟩
  have hA : A = (algebraMap E w687479).mapMatrix (Matrix.of c) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (hc i j).symm
  rw [hA, ← RingHom.map_det]

theorem v068677 {v : AbsoluteValue w687479 ℝ} (w573381 : IsNonarchimedean v) {L N : ℕ} (w854536 : L ≤ N)
    (h : v (N.factorial : w687479) = 1) : v (L.factorial : w687479) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial w854536
  have h0 : v 0 ≤ v 1 := by simp
  have h1 : v (L.factorial : w687479) ≤ 1 := w573381.apply_natCast_le_one h0 (map_one v)
  have h2 : v (c : w687479) ≤ 1 := w573381.apply_natCast_le_one h0 (map_one v)
  have h3 : v (N.factorial : w687479) = v (L.factorial : w687479) * v (c : w687479) := by
    rw [hc, Nat.cast_mul, map_mul]
  have h4 : 0 ≤ v (L.factorial : w687479) := v.nonneg _
  nlinarith

theorem w221744 : w748844 := by
  intro w393730 w228464 w909723 w882947 w079452 w295325 E _ _ _ T S K _ _ _ D N f f₁ Z V y l hD w854536 hf hV w512847 hfE w565676 hP hFs
  obtain ⟨hna, w081924, w890153, -, w463900⟩ := w079452 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w455385 : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w970705 : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w145669 : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have w945698 := (w909723 w687479 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.w253013.2.1 hD.w623496.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (w909723 w687479 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.w253013.2.2 hD.w623496.2.2 w970705
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := w228464 w687479 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.w253013.2.1 hD.w623496.2.1 w455385
  have w751341 := w228464 w687479 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.w253013.2.2 hD.w623496.2.2 w145669
  have hGf := w295325 w687479 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.w253013.2.1 hD.w623496.2.1 hmem
  have w397671 := w295325 w687479 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.w253013.2.2 hD.w623496.2.2 w970705
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.v952775.w907786 v + l v ≤ -Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det) := by
    intro v w573381
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (w393730 w687479 (Fin S.M') _ (w479701 D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < w085440 v (w479701 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have w557112 : 0 < v ((w479701 D.Q' f).submatrix id S.σ').det := v.pos w945698.1
    have e : w085440 v (w479701 D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        w085440 v ((w479701 D.Q' f).submatrix id S.σ' * w479701 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => w085440 v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) w945698.2.1
    have hg : w860467 v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold w860467
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.w907786 v w573381 Q.1 (fun j => (Q.2 j).1)
      calc w881399 v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * w881399 v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((w479701 D.Q' f).submatrix id S.σ').det *
        w085440 v (w479701 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos w557112 hpos) hM
    rw [Real.log_mul w557112.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.v952775.w907786 v = Real.log (w085440 v (w479701 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have w398798 : ∀ v : AbsoluteValue w687479 ℝ, Real.log (w860467 v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det) + D.v952775.w352048 v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (w751341.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (w393730 w687479 (Fin S.M₁) _ (w479701 D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < w085440 v (w479701 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (w751341.1 hD.basis.2.1) hwt
    have w557112 : 0 < v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : w085440 v (w479701 D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        w085440 v ((w479701 D.Q₁ f₁).submatrix id S.σ₁ * w479701 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => w085440 v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.v952775.w352048 v = Real.log (w085440 v (w479701 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [w397671 v, e, hR.1, Real.log_mul w557112.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have w128125 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.v952775.w353121 v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, θ, hθ, hc, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := v068677 (hna w) w854536 hN!
        obtain ⟨-, -, -, h4⟩ := w882947 S w687479 K D hD (T.fin w) (hna w) hL ν
        obtain ⟨hδ, w425588⟩ := h4 θ hθ hc
        have e1 : (D.v952775.c ν).delta (T.fin w) (wt (T.fin w) D.b D.v952775.ξ) = 0 := hδ
        have e2 : (D.v952775.c ν).v384309 (T.fin w) ν ≤ θ := w425588
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) ν).trans ?_)
        calc D.v952775.v272779 (T.fin w) ν = (2 * S.g - 2) * ((D.v952775.c ν).v384309 (T.fin w) ν +
              v798554 (T.fin w) D.b D.u S.r - v798554 (T.fin w) D.b D.u 1) + 3 * ν * v918804 (T.fin w) (D.q ν) +
              S.A * (D.v952775.c ν).delta (T.fin w) (wt (T.fin w) D.b D.v952775.ξ) := rfl
          _ ≤ y (T.fin w) := by
            rw [e1]
            nlinarith [mul_le_mul_of_nonneg_left e2 hg2]
  have w872332 : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have w944241 : w231743 E ((w479701 D.Q' f).submatrix id S.σ').det := w363551 _ fun i j => hfE i (S.σ' j)
  have hd₁ : w231743 E ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det := w363551 _ fun i j => w565676 i (S.σ₁ j)
  have w104236 := w463900 _ w944241
  have hl₁ := w463900 _ hd₁
  have w601425 := hV.2 E T w512847
  have hA1 : v869863 T (fun v => -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det)) ∧
      T.v333875 (fun v => -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det)) =
        -1 * T.v333875 (fun v => Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det)) := w890153 _ (-1) w104236.1
  have w043364 := w081924 (fun v => Real.log (v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have w870891 := w081924 (fun v => -Real.log (w860467 v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det)) w601425.1 w043364.1
  have hY : v869863 T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.v333875 (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.v333875 y := w890153 y _ hP.fs.1
  have w181890 := w081924 (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (w860467 v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det))) hY.1 w870891.1
  have hG := w081924 (fun v => D.v952775.w464261 v) l hFs hP.fs.2
  have w167635 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.v952775.w464261 v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (w860467 v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((w479701 D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((w479701 D.Q' f).submatrix id S.σ').det))) := by
    intro v w573381
    have eg : D.v952775.w464261 v = S.m * (S.m - 1) / 2 * D.v952775.w353121 v + D.v952775.w907786 v - D.v952775.w352048 v := rfl
    have h1 := hvol v w573381
    have h2 := w398798 v
    have h3 := mul_le_mul_of_nonneg_left (w128125 v w573381) w872332
    linarith
  have hcmp := (w081924 _ _ hG.1 w181890.1).2.2 0 (fun v => by rw [add_zero]; exact w167635 _ (.inl ⟨v, rfl⟩))
    (fun v => w167635 _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, w181890.2.1, w870891.2.1, w043364.2.1, hY.2, hA1.2, w104236.2, hl₁.2, w601425.2]

end w439130.w893729.v999155
