module
public import P.M85044
public import P.M83406
public import P.M01379
public import P.M86677
public import P.M49581
public import P.M20613
public import P.M54693

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

namespace w756146

variable {L : Type} [Field L] [NumberField L]

theorem w879285 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem w449151 (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have w152520 : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have w539633 : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) w152520)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) w152520)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem w738043 (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := w449151 (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem w937884 {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have w795422 : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [w795422]
    have := w738043 (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def w181125 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, w904492.w881701 (w858857 v) 0 ^ (2 * R v)

theorem w271289 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((w181125 w858857 R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [w879285]
  have := w937884 (fun v => w858857 v 0 0) (fun v => w858857 v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [w181125, w904492.w881701] using this

theorem w313159 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((w904492.w165934 (w181125 w858857 R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [w904492.w165934, coeff_mul_X_pow']
  split_ifs
  · exact w271289 w858857 R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [w879285] using this

end w756146

namespace w756146

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w719816 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w160988 {k : ℕ} (E : h.w555175 k) (e e' : ℕ) : h.W.v968609 (E.w643321 e e') := by
  unfold w904492.v999155.w643321
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (v747052.v968609.bot _) (fun _ h1 _ h2 => v747052.v968609.sup h1 h2) ?_
  intro i _
  exact v747052.v968609.map _ (w719816 h E e)

theorem w468322 {k : ℕ} (E : h.w555175 k) (e e' : ℕ) :
    w904492.w165934 E.w524508 e e' = toF (w904492.w165934 (w181125 E.w858857 E.R) e e') := by
  show _ = (w904492.w165934 (w181125 E.w858857 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [w904492.w095231]
  congr 1
  simp only [w904492.v999155.w524508, w181125, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [w904492.w881701, toF, Matrix.map_apply]

end w756146

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

open w756146 in
theorem w149857 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.w492462 →
    -h.w445346 (E.w977455 e e) ≤ -h.w445346 (E.w643321 e (e + 2 * E.w492462)) + w877549 h c E 1 := by
  obtain ⟨w809109, w916902, hreg⟩ := w233020.w067184 h
  have w432820 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  have w970660 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 w441559
  have hF : E.w977455 e e =
      (E.w643321 e (e + 2 * E.w492462)).v663963 (toF (w904492.w165934 (w181125 E.w858857 E.R) e (e + 2 * E.w492462))) := by
    rw [← w468322 h E]
    simp only [w904492.v999155.w977455, min_eq_left (by omega : e ≤ 2 * E.w492462 + 1)]
  have w119855 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w759509 : E.w492462 = ∑ v, E.R v := rfl
  have w115161 : ∀ i j, NumberField.house
      (((w904492.w165934 (w181125 E.w858857 E.R) e (e + 2 * E.w492462)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.w492462) := by
    intro i j
    have := w313159 E.w858857 E.R w119855 (fun v a b => E.bound v a b) e _ i j
    rwa [← w759509] at this
  have w194551 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.w492462) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462) := by nlinarith
  have key := h.toExt.w102114 (E.w643321 e (e + 2 * E.w492462)) (w160988 h E e _)
    (w904492.w165934 (w181125 E.w858857 E.R) e (e + 2 * E.w492462)) hN (hreg _ _ w115161)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.w492462 : ℝ)) * Real.log (w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462)) +
      3 * w894435 (e + 2 * (e + 2 * E.w492462)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.w492462 : ℝ))) * Real.log (Fintype.card h.D) ≤
      w877549 h (4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have w819175 : 0 ≤ 4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast (by omega : 1 ≤ E.w492462)
    have w689903 : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have w855628 : (e : ℝ) ≤ 2 * E.w492462 := by exact_mod_cast w441559
    set x : ℝ := (E.w492462 : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have w993951 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have w848464 : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) w993951
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have w682681 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have w570154 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have w587115 : Real.log (w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462)) =
        Real.log w809109 + 2 * (E.w492462 : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.w492462) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.w492462) ≤ 10 * x := by linarith
    have w575453 : w894435 (e + 2 * (e + 2 * E.w492462)) ≤ 10 * x * (5 * ℓ) := by
      unfold w894435
      push_cast
      have w463900 : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.w492462))) ≤ 5 * ℓ := by
        have w901760 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [w901760]
        apply Real.log_le_log (by linarith)
        have w360717 : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) w993951 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right w360717 (by linarith)
        nlinarith
      have w823810 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.w492462))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 w463900 w823810 (by linarith)
    have w542131 : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left w542131 (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have w169846 : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.w492462 : ℝ) ≤ 4 * x := by linarith
    have w671926 : 0 ≤ (e : ℝ) + 2 * (E.w492462 : ℝ) := by linarith
    have w931437 : ((e : ℝ) + 2 * (E.w492462 : ℝ)) * Real.log w809109 ≤ 4 * Real.log w809109 * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA w432820
      have := mul_le_mul_of_nonneg_left hP1 w432820
      linarith
    have w898067 : ((e : ℝ) + 2 * (E.w492462 : ℝ)) * (2 * (E.w492462 : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.w492462 : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) w570154 w682681 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) w682681) (by linarith)
      linarith
    have w823203 : 3 * w894435 (e + 2 * (e + 2 * E.w492462)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have w748634 : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.w492462 : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 w970660
      have := mul_le_mul_of_nonneg_left hP1 w970660
      linarith
    have hS := w293266 h E
    have w482615 : w877549 h (4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.v319926 (E.z v)) +
          (4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [w877549, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log w809109 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.v319926 (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [w587115, mul_add, w482615]
    linarith
  linarith

end w883580.Field.w696189.w098341
