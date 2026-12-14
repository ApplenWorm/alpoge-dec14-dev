module
public import P.M85044
public import P.M08997
public import P.M83406
public import P.M80787
public import P.M86677
public import P.M49581
public import P.M20613
public import P.M54693
public import P.M69642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w007628

theorem w797744 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w827549 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.v918804 t S := by
  unfold v746865.v918804 v746865.w884184
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem w962417 (i e e' : ℕ) :
    (toF (w904492.w165934 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      w904492.w165934 ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, w904492.w095231]
  simp

theorem w854216 (i e e' : ℕ) :
    w027489 (v675756 h.b (toF (w904492.w165934 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [w962417]
  intro p q
  simp only [v675756, w904492.w165934, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem w514386 {k : ℕ} (E : h.w555175 k) (e e' i : ℕ) :
    h.W.v968609 ((E.w915440 e).map (w904492.w165934 ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.w445346 ((E.w915440 e).map (w904492.w165934 ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.w445346 (E.w915440 e) + (2 * w894435 (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := w797744 h E e
  refine ⟨v747052.v968609.map _ hG, ?_⟩
  have w573381 := h.toExt.w101234 (E.w915440 e) hG (w904492.w165934 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (w854216 h i e e')
  rw [w962417] at w573381
  have hk := h.toExt.w587097
    (E.w915440 e ⊓ (⊥ : h.W.M.Sub (Fin e')).v663963 (w904492.w165934 ((Polynomial.X : Polynomial L) ^ i) e e'))
    (v747052.v968609.inf hG (v747052.v968609.comap _ (v747052.v968609.bot _)))
  have ht : 0 ≤ h.A.v918804 (v675756 h.ω (w904492.w165934 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.w915440 e)) / Fintype.card h.D :=
    div_nonneg (w827549 h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at w573381
  linarith

theorem v281426 {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.v968609 (T i)) {B : ℝ} (hB : ∀ i, -h.w445346 (T i) ≤ B) (s : Finset ι) :
    h.W.v968609 (s.sup T) ∧ -h.w445346 (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨v747052.v968609.bot _, by rw [h.toExt.w896942]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨v747052.v968609.sup (hT a) hw, ?_⟩
    have h1 := h.w015841 (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.w587097 _ (v747052.v968609.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem w549371 (m : ℕ) : w894435 m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold w894435
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem w716618 {x e ld S w435135 G J w538682 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (w441559 : e ≤ 2 * x) (w760782 : 0 ≤ ld)
    (hS : 0 ≤ S) (w859586 : 1 / 2 ≤ w435135) (w575453 : w538682 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * w538682 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * w435135) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have w829658 : m ≤ 6 * n := by linarith
  have w969662 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have w005244 : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right w829658 w760782
  have hA : 2 * w538682 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have w109544 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have w951793 : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * w538682 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA w951793
  have w347809 : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) w109544
  have w282191 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have w881595 : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right w282191 w760782
  have w789047 : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * w435135) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * w435135 := mul_le_mul_of_nonneg_left w859586 (by positivity)
    linarith
  have w043364 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have w354342 : (2 * x + 1) * (G + (2 * w538682 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * w538682 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end w007628

open w007628 in
theorem w302306 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.w492462 →
    -h.w445346 (E.w643321 e (e + 2 * E.w492462)) ≤ (2 * (E.w492462 : ℝ) + 1) * -h.w445346 (E.w915440 e) + w877549 h c E 1 := by
  have w760782 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 w441559 => ?_⟩
  have w513829 : E.w643321 e (e + 2 * E.w492462) = Finset.univ.sup (fun i : Fin (e + 2 * E.w492462 - e + 1) =>
      (E.w915440 e).map (w904492.w165934 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.w492462))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (v281426 h (fun i : Fin (e + 2 * E.w492462 - e + 1) =>
      (E.w915440 e).map (w904492.w165934 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.w492462)))
    (fun i => (w514386 h E e _ i).1) (fun i => (w514386 h E e _ i).2) Finset.univ).2
  rw [← w513829] at key
  have hc : e + 2 * E.w492462 - e + 1 = 2 * E.w492462 + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.w492462 := by omega
  have hx : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hR
  have w689903 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have w855628 : (e : ℝ) ≤ 2 * E.w492462 := by exact_mod_cast w441559
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.w492462 : ℝ) + 1) := by nlinarith
  have w859586 : 1 / 2 ≤ Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have w575453 := w549371 (e + (e + 2 * E.w492462))
  push_cast at w575453
  unfold w877549
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact w716618 hx w689903 w855628 w760782 (w293266 h E) w859586 w575453 key

end w883580.Field.w696189.w098341
