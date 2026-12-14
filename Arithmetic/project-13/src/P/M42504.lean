import P.M09725
import P.M99866
import P.M01568

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888
open w357961.w560388.w574028 (ex)

def w422681 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * w640820 F)

def w717789 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + w836812 F

def w784471 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : w966525 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (w051846 j G)

def w495716 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ w836812 F ∧ 2 ≤
    w640820 F ∧
  w422681 F ≤ 2 * w717789 F ∧ 1 ≤ w717789 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def w226634 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ w370835 x ∧ w370835 x ≤ w168457 x ∧ w370835 (x * y) = w370835 x + w370835 y ∧
  (∀ k : ℕ, w370835 (x ^ k) = k * w370835 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * w370835 x

def w299028 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ w202772 q r F H

def w668278 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, w640820 F * Real.exp (w351061.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * w640820 F * Real.exp (w351061.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * w422681 F

def w825341 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ w168457 s₀ ≤ 2 * w422681 F ∧
    r * w168457 β ≤ w168457 y - w370835 y + r * w422681 F ∧ w168457 (y * ζ ^ r) ≤ w370835 y + 2 * r * w422681 F

def w334696 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    w168457 n₀ ≤ (r ^ 4 + 1) * w422681 F ∧ w168457 y' ≤ w168457 y + (r ^ 4 + 1) * w422681 F ∧
    (∀ j, w168457 (u j) ≤ w370835 y + w422681 F) ∧ w168457 (∏ j, u j ^ (ex r j - 1)) ≤
        w370835 y + r ^ 4 * w422681 F ∧
    (1 - 2 / (r : ℝ)) * w370835 y - w439130.F.w538677 (Ideal.span {y}) / finrank ℚ F ≤
      w370835 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def w062039 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    w168457 ζ' ≤ w168457 φ + w422681 F ∧ w168457 ρ' ≤ w168457 β + w168457 s₀ + w422681 F

def w654760 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * w422681 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ w168457 M ≤ 2 * w422681 F ∧ w168457 t' ≤ w168457 x + w422681 F ∧
    w168457 s' ≤ w168457 y + 3 * w422681 F

def w613604 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ w351061.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (w051846 j G) ≠ 0 ∧ eval ![x, y] (w051846 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      w351061.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    w168457 x ≤ w351061.ht ((a : F) / b) + w422681 F + Real.log (finrank ℚ F + q + 1) ∧
    w168457 y ≤ w351061.ht ((a : F) / b) + w422681 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * w422681 F ∧
    w168457 (eval ![x, y] (w051846 j G)) ≤ H + Real.log (q + 1) + q *
             (w351061.ht ((a : F) / b) + w422681 F) ∧
    w439130.F.w538677 (Ideal.span {eval ![x, y] (w051846 j G)}) / finrank ℚ F ≤
        w426654 q G a b + w422681 F ∧
    ∀ i, w168457 ((w051846 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure w842366 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (w597723 r K (w051846 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (w051846 j G) ≠ 0
  w582849 : w784471 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, w168457 ((w051846 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : w168457 s₀ ≤ 2 * w422681 F ∧ w168457 n₀ ≤ (r ^ 4 + 1) * w422681 F ∧ w168457 M ≤ 2 * w422681 F
  value : w168457 (w784471 j G z) ≤ H + Real.log (q + 1) + q * (h + w422681 F)
  point : w168457 (z (.inl 0)) ≤ h + w422681 F + Real.log (finrank ℚ F + q + 1) ∧ w168457 (z (.inl 1)) ≤
      h + w422681 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ w370835 (z (.inl 0))
  unit : r * w168457 (z (.inl 2)) ≤ w168457 (w784471 j G z) - w370835 (w784471 j G z) + r * w422681 F ∧
    w168457 (z (.inl 3)) ≤ w370835 (w784471 j G z) + 2 * r * w422681 F
  w464261 : K * w370835 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * w370835
      (w784471 j G z) - N - w422681 F) ≤
    w370835 (z (.inl 7))
  w898368 : w168457 (z (.inl 7)) ≤ K * w168457 (z (.inl 0)) + w370835
      (w784471 j G z) + r ^ 4 * w422681 F
  sizes : w168457 (z (.inl 4)) ≤ w168457 (z (.inl 7)) + w422681 F ∧ w168457 (z (.inl 5)) ≤
      w168457 (z (.inl 2)) + 3 * w422681 F ∧
    w168457 (z (.inl 6)) ≤ w168457 (w784471 j G z) + (r ^ 4 + 1) * w422681 F ∧
    w168457 (z (.inl 8)) ≤ w168457 (z (.inl 1)) + 3 * w422681 F ∧ w168457 (z (.inl 9)) ≤
             w168457 (z (.inl 0)) + w422681 F ∧
    ∀ i, w168457 (z (.inr i)) ≤ w370835 (w784471 j G z) + w422681 F

def w944542 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ w351061.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    w842366 q r K G H (w351061.ht ((a : F) / b)) (w426654 q G a b) j z s₀ n₀ M

def w564528 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      w202772 q r F H ≤ h →
  w842366 q r K G H h N j z s₀ n₀ M →
  w817248 q r K (w051846 j G) h N (w370835 (w784471 j G z)) (w202772 q r F H) z s₀ n₀ M

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open w439130.w906888

theorem w728226 (hE : w299028) (hR : w944542) (hF : w564528) :
    w072961 := by
  intro F _ _ q r K G H a b hr hG hH hc hb w573381 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb w573381 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.w906888

private lemma w065163 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma w607120 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr w065163

private lemma w536035 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [w065163])

private lemma w342775 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma w904142 (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F := by
  unfold w836812
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma w200211 (F : Type) [Field F] [NumberField F] :
    w422681 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + w836812 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [w342775 F]
  unfold w422681 w640820
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem w570291 : w495716 := by
  intro F _ _
  have hd := w342775 F
  have hL := w904142 F
  have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have w728137 : 0 ≤ Real.log (finrank ℚ F) * w836812 F := mul_nonneg w714531 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold w640820
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp hL
    nlinarith
  · rw [w200211]
    unfold w717789
    nlinarith [w607120]
  · unfold w717789
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have w094685 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) w094685.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [w536035, mul_nonneg w714531 hlq]

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

namespace w226634

variable {F : Type} [Field F] [NumberField F]

theorem w500956 (x : 𝓞 F) (hx : x ≠ 0) :
    w439130.v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := w439130.F.w315140.w630491 x hx
  unfold w439130.v023688
  rw [max_eq_right h1]

theorem v934052 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * w370835 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835
  rw [w500956 x hx, mul_div_cancel₀ _ hd.ne']

theorem w262823 (x : 𝓞 F) (hx : x ≠ 0) :
    w370835 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold w370835
  rw [w500956 x hx]

end w226634

open w226634 in
theorem w091134 : w226634 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (w439130.F.w220073 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, v934052 x hx⟩
  · rw [w262823 x hx]
    exact div_nonneg hlo hd.le
  · rw [w262823 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [w262823 x hx, w262823 y hy, w262823 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [w262823 x hx, w262823 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.w906888

namespace w299028

private lemma w625653 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w463900 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end w299028

theorem w307716 (hC : w495716) : w299028 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, w463900⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w760782 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := w299028.w625653 q r hr
  have w586911 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      w717789 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold w717789
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have w651658 : w717789 F * (2 + Real.log ((q : ℝ) + 1)) ≤
      w717789 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : w717789 F * (100 * ((q : ℝ) + r) ^ 5) ≤ w202772 q r F H := by
    unfold w202772
    rw [show (1 + Real.log (finrank ℚ F) + w836812 F) = w717789 F from rfl]
    nlinarith
  exact (w463900 q).trans (w586911.trans (w651658.trans step3))

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

namespace w062039
variable {F : Type} [Field F] [NumberField F]

theorem w881864 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem w220405 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem w987430 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : w168457 x ≤ Real.log C + Real.log K := by
  unfold w168457
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (w220405 _ (by positivity) h))

theorem w248211 (hμ : 2 ≤ w640820 F) : Real.log (w640820 F) ≤ w422681 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem w173307 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem w489629 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end w062039

open w062039 in
theorem w038023 (hR : w407550) (hC : w495716) : w062039 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ w640820 F := (hC F).2.1
  have w463900 := w248211 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := w987430 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((w881864 _ w).trans (le_max_right _ _))
          (by linarith))
    have e : w168457 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * w640820 F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (w881864 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (w881864 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have w728137 := w173307 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at w728137
      have hsub := w489629 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [w173307] at hsub
      have hr := hc w
      have w814361 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have w401770 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have w018247 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + w640820 F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr w814361]
      have w362322 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + w640820 F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have w066881 : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have w894543 : w640820 F * w (β : F) ≤
          w640820 F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans w066881) (by linarith)
      have w258653 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := w987430 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : w168457 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : w168457 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have w694113 : w422681 F = Real.log (3 * w640820 F) := rfl
    linarith

end w439130.w906888.w042895.v999155

end
