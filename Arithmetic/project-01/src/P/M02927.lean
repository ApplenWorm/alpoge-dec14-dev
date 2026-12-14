import Mathlib
import P.M90262
import P.M66196
import P.M11292
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w649289

open MvPolynomial Finset Metric

noncomputable section





def w744351 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem w307088 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (w744351 B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold w744351
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem w804711 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    w744351 B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := w307088 B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem w657353 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (w744351 (w118272 J D) w).IsHomogeneous D := by
  unfold w744351
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [w118272, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem w629014 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    w744351 (w118272 J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold w744351
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [w118272, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra w513829
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j w513829)

theorem w735688 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (w744351 B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold w744351
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem w484044 (ε : ℝ) (hε : 0 < ε) : 1 ≤ w779918 ε := by
  unfold w779918
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem w937375 (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    w826518 δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * w779918 ε := by
  unfold w826518
  have h1 := w484044 ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * w779918 ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem v708517 (w984677 : w323488) (h1b : w158717) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (w714430 : z ≤ 8) (J : Finset (Fin 8)) (w513829 : J.card = z) :
    8 * (w779918 ε * (w826518 δ' ε + 1)) * (v035323 (z - 2) δ' (w607093 δ' ε)).card ≤
      (w118272 J (w607093 δ' ε)).card := by
  have he := w937375 δ' ε hδ hε
  have hB := h1b J (w826518 δ' ε) (by rw [← Finset.card_pos, w513829]; omega)
  have hG := w984677 (z - 2) δ' (w607093 δ' ε) (by omega) (by omega) hδ
  have hD : w607093 δ' ε + 1 ≤ 8 * (w826518 δ' ε + 1) := by unfold w607093; omega
  rw [w513829] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have w376869 : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := w826518 δ' ε
  set h := w779918 ε
  calc 8 * (h * (E + 1)) * (v035323 (k + 3 - 2) δ' (w607093 δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (w607093 δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold w607093; exact hB





theorem w913018 {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (w442132 : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ w442132) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * w442132)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * w442132)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v w091031 => ⌊(X : ℝ) * part w091031.2 (S v w091031.1)⌋
  have w978978 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * w442132 := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * w442132 := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * w442132 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * w442132 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have w998640 : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro w091031
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((w998640 w091031.2 (S v w091031.1)).trans (hS v w091031.1)))
    have hc1 : (X : ℝ) * (B.card * X * w442132) ≤ ⌈(X : ℝ) * (B.card * X * w442132)⌉₊ := Nat.le_ceil _
    have w966046 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part w091031.2 (S v w091031.1))
      have h3 : (X : ℝ) * (-(B.card * X * w442132)) ≤ X * part w091031.2 (S v w091031.1) :=
        mul_le_mul_of_nonneg_left hp.1 w966046
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part w091031.2 (S v w091031.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part w091031.2 (S v w091031.1) ≤ X * (B.card * X * w442132) :=
        mul_le_mul_of_nonneg_left hp.2 w966046
      have h5 : (⌊(X : ℝ) * part w091031.2 (S v w091031.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part w091031.2 (S v w091031.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, w713276, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp w713276
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have w966046 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos w966046] at this
      rw [lt_div_iff₀ w966046]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem v537254 {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp w491099 w950874 : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e w727999 Y X w442132 ε0 : ℝ)
    (he : ∀ β ∈ B, ‖w950874 β - ∑ γ ∈ Γ, φv β γ * w491099 γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ w727999)
    (hY : ∀ γ ∈ Γ, ‖w491099 γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (w159769 : ∀ β ∈ B, ‖lp β‖ ≤ w442132)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ w442132) (w597482 : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * w950874 β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * w442132 * (e + Γ.card * (w727999 * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    w491099 γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with w880091
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖w491099 γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ := by
    have hG : ∀ β γ l, w491099 γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * w491099 γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * w491099 γ) := by
          rw [w880091]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * w491099 γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * w491099 γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * w950874 β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((w950874 β - ∑ γ ∈ Γ, φv β γ * w491099 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have w220495 : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((w950874 β - ∑ γ ∈ Γ, φv β γ * w491099 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ)‖ ≤
        X * w442132 * (e + Γ.card * (w727999 * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ‖ ≤
        Γ.card * (w727999 * Y) := by
      have w376869 : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ‖ ≤
          ∑ w472892 ∈ Γ, w727999 * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at w376869
      exact (norm_sum_le _ _).trans w376869
    have h3 := norm_add_le (w950874 β - ∑ γ ∈ Γ, φv β γ * w491099 γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ)
    have h4 : ‖(w950874 β - ∑ γ ∈ Γ, φv β γ * w491099 γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * w491099 γ‖ ≤
          e + Γ.card * (w727999 * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have w911673 := w159769 β hβ
    have w966046 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * w442132 :=
      mul_le_mul h5 w911673 (norm_nonneg _) w966046
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg w966046 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * w950874 β - Q‖ ≤
      B.card * (X * w442132 * (e + Γ.card * (w727999 * Y))) := by
    rw [hdiff]
    have w004267 := Finset.sum_le_sum w220495
    rw [Finset.sum_const, nsmul_eq_mul] at w004267
    exact (norm_sum_le _ _).trans w004267
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * w950874 β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * w950874 β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * w950874 β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem w029235 (X w490702 e : ℕ) (w442132 : ℝ) (hΛ : 0 ≤ w442132) (hX1 : 1 ≤ X)
    (hX : 2 * (w490702 : ℝ) * w442132 + 6 ≤ X) (hB : 4 * e ≤ w490702) (hB1 : 1 ≤ w490702) :
    (2 * (⌈(X : ℝ) * (w490702 * X * w442132)⌉₊ + 1) + 1) ^ e < (X + 1) ^ w490702 := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have w978978 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (w490702 * X * w442132)⌉₊ : ℝ) < (X : ℝ) * (w490702 * X * w442132) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * w490702 * w442132 + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ w978978
    have hlt : ((2 * (⌈(X : ℝ) * (w490702 * X * w442132)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (w490702 * X * w442132)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (w490702 * X * w442132)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ w490702 := Nat.pow_le_pow_right (by omega) hB

theorem w743808 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (w605702 : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : w595827 (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * w708358 x lam u β := by
  unfold w595827 w708358
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [w605702 j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem w058253 (lam : Fin 8 → ℝ) (Λ : ℝ) (w605702 : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(w605702 j).1])]
  exact pow_le_pow_left₀ (by linarith [(w605702 j).1]) (w605702 j).2 _

theorem w881819 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (w605702 : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖w708358 x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold w708358
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [w605702 j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [w605702 j])) ?_ _
  exact (div_le_self (abs_nonneg _) (w605702 j)).trans (hx j)

theorem w785066 (w062698 w806123 w214664 η w442132 g b nn A mm : ℝ) (hT : 0 < w062698) (hY : w214664 * (2 / w806123) = 2 / w062698)
    (w512847 : w806123 * (w214664 * η) = 1 / w062698) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (w143865 : 0 ≤ nn) (hΛ : 0 ≤ w442132) (hm : 0 ≤ mm) (w671926 : 0 ≤ A)
    (hC : 2 * nn * A + A * w442132 * (1 + 4 * mm) + 2 * A * A * w442132 + 2 * A * w442132 + 6 < w062698) :
    g * nn * (w214664 * (2 / w806123)) + b * (w806123 * w442132 * ((1 + 4 * mm) * η * w214664 + g * (2 * η * w214664))) < 1 := by
  have h0 : g * nn * (w214664 * (2 / w806123)) + b * (w806123 * w442132 * ((1 + 4 * mm) * η * w214664 + g * (2 * η * w214664))) =
      g * nn * (2 / w062698) + b * (w442132 * ((1 + 4 * mm) + 2 * g) * (w806123 * (w214664 * η))) := by
    rw [hY]; ring
  rw [h0, w512847]
  have h1 : g * nn * (2 / w062698) + b * (w442132 * ((1 + 4 * mm) + 2 * g) * (1 / w062698)) =
      (2 * g * nn + b * w442132 * (1 + 4 * mm) + 2 * b * g * w442132) / w062698 := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * w442132 * (1 + 4 * mm) ≤ A * w442132 * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * w442132 ≤ 2 * A * A * w442132 := by gcongr
  have h5 : 0 ≤ 2 * A * w442132 := by positivity
  nlinarith


theorem w116402 : w009958 := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, w009500, hΛ, w566759, H⟩ := w916115 δ' m hδ
  set D := w607093 δ' ε with w134855
  set n := w779918 ε * (w826518 δ' ε + 1) with w955801
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with w948971
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with w819175
  have w939718 : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨w009500 / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 w714430 hm w404670 w254762 hrel w005232
  have w807069 : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast w404670
    push_cast at h2; linarith
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w892309 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have w312752 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [w819175]; linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w552901 : 1 ≤ T := by exact_mod_cast w857782
  set R : ℝ := w009500 / 2 with w726349
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by linarith)
  have w968923 : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with w978582
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [w978582, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have w735590 : (0 : ℝ) < T := by linarith
  have w458178 : 0 ≤ η := by rw [hη]; positivity
  have w599816 : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have w372878 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le w968923
  obtain ⟨lam, w605702, w589763⟩ := H z x T U c (w009500 / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 w714430 hm w254762 hrel
    w005232 (by rw [← w726349]; linarith)
  have w585435 : ∀ j, 1 ≤ lam j := fun j => (w605702 j).1
  intro J w513829
  have w276914 : J.card = z := by omega
  set B := w118272 J D with w332491
  set Γ := v035323 (z - 2) δ' D with w233997
  have w541748 : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have w066232 : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card w541748
  have w716933 : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card w066232
  set n' := (2 * D + 2) * T with hn'
  have w706470 : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 w009500)) ∧
        (∀ w ∈ ball (0 : ℂ) w009500, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖w708358 x lam u β - ∑ γ ∈ Γ, φ γ (t u) * w708358 x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := w589763 D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using w706470
  have w639332 : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖w099071.w046811 l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (w541748 hβ)
    refine w099071.A.w010748 (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [w726349]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) w009500 :=
        closedBall_subset_ball (by rw [w726349]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with w644527
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * w099071.w046811 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with w801675
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [w801675]
    show ‖lp β * w099071.w046811 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := w058253 lam Λ w605702 D β (w541748 hβ)
    have h2 := w639332 β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖w099071.w046811 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖w099071.w046811 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) w939718
      _ = Λ ^ D := mul_one _
  have w725415 := v708517 w610913 w521775 δ' ε hδ hε z hz3 w714430 J w276914
  have hB1 : 1 ≤ B.card := by
    have := w056943 J (by rw [← Finset.card_pos, w276914]; omega) (w826518 δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with w836095
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have w978978 : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [w836095]; push_cast; rfl
  have w029736 : (T : ℝ) ≤ X := by rw [w978978]; exact le_self_pow₀ w857782 (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine w029235 X B.card _ (Λ ^ D) w939718 hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have w479934 := w807069
      rw [w819175] at w479934
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := w725415
  obtain ⟨w, hw0, w167091, w188908⟩ := w913018 B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨w744351 B w, w804711 B w hw0, w657353 J D w, w629014 J D w, ?_⟩
  intro u hu
  rw [w735688]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with w799076
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * w708358 x lam u β := by
    rw [w799076]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← w743808 x lam w585435 u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := w005232.1 u hu
  have w733085 : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have w277446 : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ w779918 ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * w779918 ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [w955801, w134855]
    unfold w607093
    push_cast
    have h3 : (0 : ℝ) ≤ w826518 δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((w826518 δ' ε : ℝ) + 1) ≤ ε * w779918 ε * ((w826518 δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((w779918 ε : ℝ) * ((w826518 δ' ε : ℝ) + 1)) = ε * w779918 ε * ((w826518 δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) w733085 _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [w978582]
          exact Real.rpow_le_rpow_of_exponent_le w857782 (by linarith)
  have w117673 : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have w137697 := v537254 B Γ n w lp (fun γ => w708358 x lam u γ) (fun β => w708358 x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => w099071.w046811 l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (w541748 hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have w428469 : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [w428469]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (w541748 hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [w726349]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) w009500 :=
          closedBall_subset_ball (by rw [w726349]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have w342257 : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := w099071.A.w531384 (φ β γ) 0 R 1 hR hdc hb n (t u) w342257
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => w881819 x lam w585435 u T (w254762 u hu) D γ (w066232 hγ))
    (fun β _ => by
      have := w167091 β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => w058253 lam Λ w605702 D β (w541748 hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') w939718 (by positivity)
    (fun γ hγ l hl => by
      have := w188908 (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [w801675] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt w137697 ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [w978978, pow_succ]; field_simp
    have w512847 : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [w978978, hη]; field_simp; ring
    rw [w819175] at w807069
    exact w785066 T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m w735590 hY w512847 w716933 hBA
      (Nat.cast_nonneg _) w143865 w939718 hm0 w671926 w807069
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end w099071.H.w649289

namespace w099071.H

theorem w010676 : w099071.H.w009958 := w649289.w116402

end w099071.H
