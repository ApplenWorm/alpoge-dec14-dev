module
public import P.M21911
public import P.M09036
public import P.M00621
public import P.M42036
public import P.M36043
public import P.M43038

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903.w331343
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w914467 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r F → ∀ w823501 : ℕ, cF ≤ w823501 → ∀ (K : w901491 E m r F w823501) (j : Fin 2),
      w979548 m (E.v500975 (F r)) (E.v500975 (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ w530770 (E.S.v040221 (w854494 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm w677183 hmn hr w449104 hF w823501 _ K j
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hcR : k + 8 ≤ E.w229224 := hE.1
  have hc1 : 1 ≤ E.w229224 := by omega
  have w009678 : 2 ≤ E.w229224 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have w511746 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ w081952 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hE.1))
  have hn : K.G.n = r := K.n_eq
  have w143865 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have w054073 : K.C.w740982 (K.G.n - 0) = E.v500975 (F r) := by
    rw [Nat.sub_zero, K.w954104 K.G.n le_rfl, hn]
  have w630299 : w733139 E.w E.sc E.w229224 E.B m (E.v500975 (F r)) := by
    rw [← K.w954104 r hrn]; exact K.w050328 r hrn
  have w780477 : w668408 E.w E.sc m (K.G.M 0) := (K.adm 0 w143865).2
  have w416294 : w369767 (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) :=
    w883580.Field.w865716.w792467 K.G (Nat.zero_le _)
  set w253539 := E.ℛ.w293067 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.M i)
    (fun o => w909024 (E.w.v072991 1) (K.G.M i) (K.G.w641148 i o)) with hf
  have w418967 : w530770 (w854494 E.ℛ K.G K.C.w740982) w253539 ≤
      w530770 (E.S.v040221 (w854494 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) (K.G.M 0)
        (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω))) := by
    simp only [w541013.v153280]
    exact w920300.w541013.w964170.w917336 E.S _ _
  have w046396 : ∑ i ∈ Finset.range K.G.n, w530770 (f i) w253539 ≤ w530770 (w854494 E.ℛ K.G K.C.w740982) w253539 :=
    w920300.w541013.w387129.w872657 _ _ _
  have w029106 : w979548 m (E.v500975 (F r)) (E.v500975 (F r)) - E.sc.e * E.sc.T ^ 2 ≤ w530770 (f 0) w253539 := by
    have h := w920300.v476373.w169249 E.ℛ hc1 w009678 w630299 w630299 w780477 w416294
    have w260546 : f 0 = w253539 := by simp only [hf, hy0, w054073]
    rw [w260546]
    linarith [(abs_le.1 h).1]
  have w715245 : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (f (i + 1)) w253539 := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact w920300.v476373.w389633 E.ℛ hc1 (K.w050328 _ (Nat.sub_le _ _)) w630299 (K.adm (i + 1) hi').2 w780477
      (w883580.Field.w865716.w792467 K.G hi'.le) w416294
  have hsum : w979548 m (E.v500975 (F r)) (E.v500975 (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, w530770 (f i) w253539 := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have w198279 := w715245
    rw [hn'] at w198279 ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at w198279
    have hs := Finset.sum_le_sum w198279
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [w029106]
  set t := E.sc.T with ht
  have w347094 : (r : ℝ) ≤ t ^ 3 := w449104.trans (pow_le_pow_left₀ (by linarith) w511746 3)
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have w351366 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have w806963 : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) w511746 k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.w487912 (le_self_pow₀ w857782 (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul w347094 (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact w806963
  linarith [w418967, w046396, hsum, w351366]

end w920300.w185903.w331343

end
