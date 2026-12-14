import P.M12331
import P.M27561

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace w089809

theorem w548009 {K : Type} [Field K] [NumberField K] {de : ℕ} (g : w247009 K de) (T : Finset (Option K)) (J : ℝ)
    (hT : 2 * de < T.card) (w513829 : 0 ≤ J)
    (h : ∀ x ∈ T, logHeight (w752720 x) ≤ J ∧ logHeight (w752720 (w373349 g x)) ≤ J) :
    w458449 de ![g.F, g.G] ≤ (2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hact, -, ne, -⟩ := M.w776136 K de g
  let row : T → Fin 2 × Fin (de + 1) → K := fun x p =>
    ![w752720 (w373349 g x) 1, -w752720 (w373349 g x) 0] p.1 * M.w282051 de (w752720 x.1) p.2
  have w333840 : ∀ (x : T) c, row x ⬝ᵥ c = 0 ↔ M.w897359 de c (w752720 x.1) (w752720 (w373349 g x)) := fun x c => by
    refine Iff.trans (Eq.congr_left ?_) sub_eq_zero
    rw [sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_) <;>
      simp only [row, M.w282051, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have own : ∀ x ∈ T, M.w897359 de (w029893 de ![g.F, g.G]) (w752720 x) (w752720 (w373349 g x)) := fun x _ => by
    rw [M.w897359, ← hact, ← hact]; exact M.w897277 _ _ rfl
  have w694462 : ∀ y : Option K, logHeight ![w752720 y 1, -w752720 y 0] = logHeight (w752720 y) := fun y => by
    rw [logHeight_swap]
    cases y with
    | none => rw [← logHeight_neg]; congr 1; funext i; fin_cases i <;> simp [w752720]
    | some s => simp [w752720, ← Height.logHeight₁_eq_logHeight]
  obtain ⟨c, c0, hc, hh⟩ := C.w063494 K T _ row ((de + 1) * J) (w029893 de ![g.F, g.G]) (by positivity)
    (fun x => by
      have a := logHeight_mul_le (fun p : Fin 2 × Fin (de + 1) => ![w752720 (w373349 g x) 1, -w752720 (w373349 g x) 0] p.1)
        fun p => M.w282051 de (w752720 x.1) p.2
      have a₁ := (logHeight_comp_le (Prod.fst : Fin 2 × Fin (de + 1) → Fin 2) _).trans ((w694462 _).le.trans (h x x.2).2)
      have a₂ := (logHeight_comp_le (Prod.snd : Fin 2 × Fin (de + 1) → _) _).trans ((M.v319936 de (w300491.w937067 x.1)).trans
        (mul_le_mul_of_nonneg_left (h x x.2).1 (Nat.cast_nonneg _)))
      exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring))))
    (fun h0 => ne _ (w300491.w937067 none) (funext fun i => by rw [hact, h0]; simp))
    fun x => (w333840 x _).2 (own x x.2)
  obtain ⟨μ, rfl⟩ := M.w468716 M.w776136 g T id Function.injective_id (fun x => w752720 (w373349 g x))
    (fun x _ => w300491.w937067 _) hT own c fun x hx => (w333840 ⟨x, hx⟩ c).1 (hc _)
  rw [logHeight_smul_eq_logHeight _ (left_ne_zero_of_smul c0)] at hh
  refine hh.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem high (w258653 : w882884) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : w247009 K de) {p q r : K}
    (w837989 : p ≠ q) (pr : p ≠ r) (w343542 : q ≠ r) (T : Finset (Option K)) (J : ℝ) (w513829 : 0 ≤ J)
    (hs : finrank ℚ K + ((2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2) < size f) :
    T.card ≤ 2 * de +
      (((T ∪ T.image (w373349 f)).eraseNone.filter fun z => J ≤ logHeight₁ (v054026 p q r z)).card + 1) * (de + 1) := by
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 w343542) (sub_ne_zero.2 w837989.symm)) (sub_ne_zero.2 pr)
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) K, ∀ x, logHeight (w752720 (w300491.v481252 u (some x))) = logHeight₁ (v054026 p q r x) := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x => ?_⟩
    have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [w300491.v481252, show w752720 (some x) = ![x, 1] from rfl, w231031, v0, v1, v054026, Height.logHeight₁_eq_logHeight]
    split_ifs with h0
    · rw [h0, div_zero, logHeight_swap]; rfl
    · rfl
  obtain ⟨g, g₁, -, g₃⟩ := w258653 de hde K f u
  have comm : ∀ x, w373349 g (w300491.v481252 u x) = w300491.v481252 u (w373349 f x) := fun x => by
    obtain ⟨c, hc, h⟩ := w300491.w317189 (w300491.w469265 u (w300491.w937067 x))
    rw [w373349, w373349, w300491.w246961 u ((M.w776136 K de f).2.2.2.2.2.2.2.1 _ (w300491.w937067 x)), w300491.v481252, h,
      (M.w776136 K de g).2.2.2.2.2.2.2.2, w300491.w194553 (pow_ne_zero _ hc), (g₃ _).1]
  set H := (T ∪ T.image (w373349 f)).eraseNone.filter fun z => J ≤ logHeight₁ (v054026 p q r z) with hH
  set w488775 := insert none (H.image some) with w259668
  have low : ∀ y ∈ T ∪ T.image (w373349 f), y ∉ w488775 → logHeight (w752720 (w300491.v481252 u y)) ≤ J := fun y hy hn => by
    cases y with
    | none => exact absurd (mem_insert_self _ _) hn
    | some z =>
      rw [hu]
      exact (not_le.1 fun h => hn (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_eraseNone.2 hy, h⟩)))).le
  have a₀ : (T.filter fun x => x ∉ w488775 ∧ w373349 f x ∉ w488775).card ≤ 2 * de := by
    by_contra hc
    have := w548009 g ((T.filter fun x => x ∉ w488775 ∧ w373349 f x ∉ w488775).image (w300491.v481252 u)) J
      (by rw [card_image_of_injective _ (w300491.w333156 u)]; omega) w513829 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hx
        rw [comm]
        exact ⟨low _ (mem_union_left _ h₁) h₂, low _ (mem_union_right _ (mem_image_of_mem _ h₁)) h₃⟩
    have k := ciInf_le (f := fun u : GL (Fin 2) K => w458449 de (w623709 u f.F f.G))
      ⟨0, by rintro _ ⟨u, rfl⟩; exact logHeight_nonneg _⟩ u
    rw [v115716] at g₁
    rw [size] at hs
    linarith
  have a₁ : T ⊆ (T.filter fun x => x ∉ w488775 ∧ w373349 f x ∉ w488775) ∪
      (w488775 ∪ w488775.biUnion fun y => T.filter fun x => w373349 f x = y) := fun x hx => by
    by_cases h₁ : x ∈ w488775
    · exact mem_union_right _ (mem_union_left _ h₁)
    · by_cases h₂ : w373349 f x ∈ w488775
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, h₂, mem_filter.2 ⟨hx, rfl⟩⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
  have w010438 : w488775.card ≤ H.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have a₂ := (card_biUnion_le_card_mul w488775 _ de fun y _ => M.w064545 K de f y (T.filter fun x => w373349 f x = y) (by omega)
    fun x hx => (mem_filter.1 hx).2).trans (Nat.mul_le_mul_right _ w010438)
  have a₃ := (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add a₀ (card_union_le _ _)))
  rw [mul_add, mul_one]
  omega

private theorem v578396 {e q κ C s d R E m h : ℝ} (he : 4 ≤ e) (hq : e ^ 2 ≤ 4 * q) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hd : 1 ≤ d) (w681963 : 832 * κ * C ≤ e) (h₁ : q * (s / (2 * κ)) ≤ m)
    (h₂ : h ≤ 2 * e ^ 2 * (2 * e * (2 * C * s)) + R * d) (h₃ : m / d ≤ 13 / (2 * e ^ 2) * (h / d) + E) :
    s ≤ |R| * d + E * d := by
  have d0 : 0 < d := by linarith
  have a : m ≤ 13 / (2 * e ^ 2) * h + E * d := by
    have := mul_le_mul_of_nonneg_right h₃ d0.le
    rwa [div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ d0.ne'] at this
  have b : 13 / (2 * e ^ 2) * h ≤ 52 * e * C * s + |R| * d :=
    calc _ ≤ 13 / (2 * e ^ 2) * (2 * e ^ 2 * (2 * e * (2 * C * s)) + |R| * d) := by
          gcongr; exact h₂.trans (by gcongr; exact le_abs_self R)
      _ = 52 * e * C * s + 13 / (2 * e ^ 2) * (|R| * d) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))) _
  have c : 104 * e * C * s ≤ q * (s / (2 * κ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq hs, mul_le_mul_of_nonneg_right w681963 (by positivity : 0 ≤ e * s)]
  have : s ≤ 52 * e * C * s := le_mul_of_one_le_left hs (by nlinarith)
  linarith

theorem choice {r : ℕ} (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (hΘ : Θ ≠ 0) : ∃ t : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (X : Finset K) (J : ℝ),
      (∀ a b c : K, a ≠ b → a ≠ c → b ≠ c → t < (X.filter fun z => J ≤ logHeight₁ (v054026 a b c z)).card) →
      ∃ y : Fin r ⊕ Fin r → K, Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 ∧ (∀ a, y a ∈ X) ∧
        (r / 2 : ℕ) * J ≤ logHeight (w293616 y) := by
  obtain ⟨w223361, e'⟩ : ∃ w223361, w223361 = Θ * ∏ p ∈ univ.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := ⟨_, rfl⟩
  have w755122 : w223361 ≠ 0 := e' ▸ mul_ne_zero hΘ (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (mem_offDiag.1 hp).2.2 (MvPolynomial.X_injective h))
  obtain ⟨ε⟩ : Nonempty ((Fin (r / 2) × Fin 2) ⊕ Fin (r % 2) ≃ Fin r) :=
    ⟨Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)⟩
  refine ⟨w223361.totalDegree, fun K _ _ X J hH => ?_⟩
  let P := w223361.map (algebraMap ℤ K)
  have w237790 : P.totalDegree ≤ w223361.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have good : ∀ y, MvPolynomial.eval y P ≠ 0 → Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 := fun y hy => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, e', map_mul, map_prod] at hy
    refine ⟨fun a b h => ?_, left_ne_zero_of_mul hy⟩
    by_contra hn
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hy) (a, b) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hn⟩) (by simp [h])
  obtain ⟨y₀, h₀⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    exact w755122 (MvPolynomial.map_injective _ (algebraMap ℤ K).injective_int
      ((MvPolynomial.funext fun y => by rw [map_zero]; exact hn y).trans (map_zero _).symm))
  obtain ⟨y₁, h₁, -, k₁⟩ := move P (fun _ => X) univ (fun _ _ => w237790.trans_lt
    ((hH 0 1 2 (by norm_num) (by norm_num) (by norm_num)).trans_le (card_filter_le _ _))) y₀ h₀
  have inj := (good y₁ h₁).1
  let k : Fin (r / 2) → Fin r ⊕ Fin r := fun j => .inl (ε (.inl (j, 0)))
  have w492569 : Function.Injective k := fun a b h => by simpa [k] using h
  let H : Fin (r / 2) → Finset K := fun j => X.filter fun z => J ≤
    logHeight₁ (v054026 (y₁ (.inr (ε (.inl (j, 0))))) (y₁ (.inl (ε (.inl (j, 1))))) (y₁ (.inr (ε (.inl (j, 1))))) z)
  obtain ⟨y, h₂, k₂, k₃⟩ := move P (Function.extend k H fun _ => ∅) (univ.image k) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    rw [w492569.extend_apply]
    exact w237790.trans_lt (hH _ _ _ (inj.ne (by simp)) (inj.ne (by simp)) (inj.ne (by simp)))) y₁ h₁
  have k₄ : ∀ j, y (k j) ∈ H j := fun j => by
    have := k₃ _ (mem_image_of_mem k (mem_univ j))
    rwa [w492569.extend_apply] at this
  refine ⟨y, (good y h₂).1, (good y h₂).2, fun a => ?_, le_trans ?_ (w569536 ε y (good y h₂).1)⟩
  · by_cases h : a ∈ univ.image k
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (k₄ j)).1
    · rw [k₂ a h]; exact k₁ a (mem_univ _)
  · refine le_trans (le_of_eq (by simp)) (sum_le_sum (f := fun _ => J) fun j _ => ?_)
    rw [k₂ (.inr _) (by simp [k]), k₂ (.inr _) (by simp [k]), k₂ (.inl (ε (.inl (j, 1)))) (by simp [k])]
    exact (mem_filter.1 (k₄ j)).2

theorem small (w894543 : w654583) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : w247009 K de)
    (T : Finset (Option K)) {a : ℝ} (h : ∀ x ∈ T, de * w633609 f x ≤ a) :
    ∀ z ∈ (T ∪ T.image (w373349 f)).eraseNone, w573381 f ![z, 1] ≤ a := by
  obtain ⟨C, -, w894543⟩ := w894543 de hde
  intro z hz
  rw [show ![z, 1] = w752720 (some z) from rfl]
  rcases mem_union.1 (mem_eraseNone.1 hz) with h' | h'
  · exact (le_mul_of_one_le_left (w894543 K f _ (w300491.w937067 (some z))).2.1 (by exact_mod_cast (by omega : 1 ≤ de))).trans
      (h (some z) h')
  · obtain ⟨x, hx, h'⟩ := mem_image.1 h'
    rw [← h', w373349, (w894543 K f _ ((M.w776136 K de f).2.2.2.2.2.2.2.1 _ (w300491.w937067 x))).2.2.2.2.2,
      (w894543 K f _ (w300491.w937067 x)).2.2.2.1]
    exact h x hx

private theorem v038025 {s A R C d L : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : s ≤ A * d ∨ s ≤ R * d + C * (1 + L) * d) : s ≤ (A + R + C) * d * (1 + L) := by
  have a := mul_nonneg hA hd
  have b := mul_nonneg hR hd
  have c := mul_nonneg hC hd
  rcases h with h | h <;> nlinarith [mul_nonneg a hL, mul_nonneg b hL, mul_nonneg c hL]

theorem w641148 (de : ℕ) : w085153 de := by
  intro hde hT
  have t := w913308
  have w894543 := t.w894543 t.m0 (t.w066881 w137436.w905775 t.m0)
  have w258653 := t.w258653 t.m0 w894543
  obtain ⟨C, hC, sup⟩ := t.w844132 t.m0 w894543 t.w743280 (t.w399601 t.m0) t.w617312 (t.w708603 t.m0 t.m1 w894543) de hde
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * de + 2) * (de + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * de + 2) ^ 2 := ⟨_, rfl⟩
  have w269957 : 0 < κ := by rw [hκ]; positivity
  have w160042 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (832 * κ * C + 4) (show (1 : ℝ) < de by linarith)
  have w525533 : 0 < 832 * κ * C := by positivity
  rw [← Nat.cast_pow] at hi
  have w033666 : 4 ≤ de ^ i := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (de ^ i : ℕ))
  have w674330 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at w033666; omega
  have w581994 := fun (K : Type) [Field K] [NumberField K] (f : w247009 K de) U h => (sup K f U h).1 i w674330
  generalize de ^ i = e at hi w033666 w581994
  have w256766 : 16 ≤ e ^ 2 := Nat.pow_le_pow_left w033666 2
  have w773159 : e ^ 2 ≤ 4 * (e ^ 2 / 2) := by omega
  have e0 : (0 : ℝ) < e := by linarith
  have e1 : 832 * κ * C ≤ e := by linarith
  obtain ⟨Θ, C₀, B, hΘ, hT⟩ := hT _ w256766
  obtain ⟨R, hR⟩ := w467409 t.m1 (e ^ 2)
  obtain ⟨C', C0, hC'⟩ := w266498 C₀ B
  obtain ⟨n, hn⟩ := choice Θ hΘ
  refine ⟨(2 * de + (n + 1) * (de + 1) : ℕ), 2 * (1 + A) + |R| + C', 1 / (de * e),
    by positivity, by positivity, by positivity, fun K _ _ f₀ ⟨T₀, hB, hT₀⟩ => ?_⟩
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := t.w493812 w894543 w258653 de hde K f₀ T₀
  rw [← e₁] at hs hT₀ ⊢
  rw [← e₃, Nat.cast_lt] at hB
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have s0 : 0 ≤ size f := (zero_le_one.trans d1).trans hs
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith only [hC])
  refine v038025 (by positivity) (abs_nonneg R) C0 (Nat.cast_nonneg _) (hC' K).1 (or_iff_not_imp_left.2 fun hb => ?_)
  have w094317 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith only [d1])
  obtain ⟨g, hg, w510753⟩ := w581994 K f (2 * C * size f / finrank ℚ K) (by
    rw [w094317]; exact (mul_le_mul_of_nonneg_left e₂ (by linarith only [hC])).trans (le_of_eq (by ring)))
  rw [w094317] at w510753
  have w942729 := small w894543 hde f T (a := size f / e) fun x hx => by
    obtain ⟨y, hy, h⟩ := e₄ x hx
    have := hT₀ y hy
    rw [← h, one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at this
    rw [le_div_iff₀ e0]
    linarith only [this]
  obtain ⟨y, y₁, y₂, y₃, lo⟩ := hn K (T ∪ T.image (w373349 f)).eraseNone (size f / (2 * κ)) fun a b c w085426 ac w910061 => by
    have := high w258653 hde f w085426 ac w910061 T (size f / (2 * κ)) (div_nonneg s0 (by linarith only [w269957])) (by
      rw [← hκ, ← hA, ← mul_div_assoc, mul_comm 2 κ, mul_div_mul_left _ _ w269957.ne']
      linarith only [not_le.1 hb])
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hB.trans_le this)))
  have up := hR K g y _ hg fun a => w510753 _ (((le_div_iff₀' e0).1 (w942729 _ (y₃ a))).trans s1)
  have main := (hT K y y₁ y₂).trans (add_le_add_right (hC' K).2 _)
  rw [Nat.cast_pow] at up main
  exact v578396 (by exact_mod_cast w033666) (by exact_mod_cast w773159) w269957 hC s0 d1 e1 lo up main

end w089809

end w018216.v568754

theorem w018216.w074207 (de : ℕ) : w018216.w085153 de := w018216.v568754.w089809.w641148 de
