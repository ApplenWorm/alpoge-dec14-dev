module

public import P.M91504
public import P.M69489
public import P.M42036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w289568 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h1 := w903466.w909958 x y
  have h2 := (abs_le.mp (w903466.w248048 x y)).2
  have hx := w903466.w603083 x
  have hy := w903466.w603083 y
  have hxy := w903466.w603083 (x ⊞₂ y)
  nlinarith

theorem w870740 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ν : Type} [Fintype ν]
    (u : ν → X) : w225675 (w381257 Finset.univ u) ≤ ∑ i, w225675 (u i) := by
  classical
  have key : ∀ l : List ν, w225675 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => w225675 (u i)).sum := by
    intro l
    induction l with
    | nil => simp [w903466.w986523]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (w289568 _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold w381257
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem w798295 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      w225675 (E.v153280 a q X) ^ 2 ≤ w979548 m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hF.1, hF.2.1, E.g, E.w654594, E.w989337, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.w229224 := hE.1
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) (by omega) w630299 w630299 hF.2.2.2.2 hX
  rw [w903466.w206583] at h1
  have w860464 := (abs_le.mp h1).2
  have w418967 : w225675 (E.v153280 a q X) = w225675 (E.ℛ.w293067 a q X) := by
    show w225675 (E.S.res.w420401 _) = _
    unfold w883580.Field.w507421.w420401
    exact (w560912.w023146 _ _ _ _ 0).2
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w735590 : 0 < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have w166399 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right w166399 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have w404670 : E.sc.T ≠ 0 := w735590.ne'
          field_simp
  rw [w418967]
  linarith

theorem w621385 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (w220291 : ∀ i, w131897 → w778835 E.w.D (q i)), (∀ i, E.w323743 m (b i) (q i)) → E.w295295 w220291 →
      w225675 (E.S.v040221 (E.w158919 b q w220291)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := w920300.w541013.w776504 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ w220291 hF hX
  have hU : ∀ i, w369767 (w220291 i) := (w357961.w080701.w834876.mp hX).1
  have w019127 : 0 ≤ E.Z := by linarith [E.w472339]
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right w019127 w857782
  have hi : ∀ i, w225675 (E.ℛ.w293067 (b i) (q i) (w220291 i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (w903466.w603083 _) w019127 two_ne_zero).mp
      (hc E hE m (q i) (b i) (w220291 i) (hF i) (hU i))) hZT
  have w418967 : w225675 (E.S.v040221 (E.w158919 b q w220291)) = w225675 (E.w158919 b q w220291) := by
    show w225675 (E.S.res.w420401 _) = _
    unfold w883580.Field.w507421.w420401
    exact (w560912.w023146 _ _ _ _ 0).2
  rw [w418967]
  calc w225675 (E.w158919 b q w220291) ≤ ∑ i, w225675 (E.ℛ.w293067 (b i) (q i) (w220291 i)) := w870740 _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w920300.w541013.w184827

end
