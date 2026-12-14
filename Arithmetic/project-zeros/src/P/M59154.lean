module

public import P.M36208
public import P.M05796
public import P.M74969
public import P.M50535
public import P.M41560
public import P.M48618
public import P.M69840

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w857510

open w920300 w920300.v493898

theorem w536597 {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ w334975 A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := w279984.w869782 hA hx1
  have h1 : (2 : ℝ) ^ w334975 A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem v708517 {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (w736210 : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have w082701 : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG w736210
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right w082701 hu

theorem w579106 {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (w226739 N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (w226739 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold w226739; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (w226739 N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have w702062 : 0 < (w226739 N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (w226739 N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (w226739 N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (w226739 N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ w702062.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ w702062]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (w226739 N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (w226739 N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end w920300.v493898.w857510

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w089674.mono {w : w178017 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : w816080} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w464112 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : w089674 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    w089674 w J R' D' ε' := fun X hX =>
  w883580.Field.v690086.w178017.v090508.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def w926911 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C w496545 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, w189047.wt (w189047.w225257 fun k => f α.1 k - α.2.1) η n 0 (w519940 β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + w496545 * Real.log x)

def w494843 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    w189047.wt (w189047.w225257 (w920300.w154273 L (w606557 f g) (w747806 f g η x) τ ν τ')) η n 0 (w519940 β₀ η)

def v079129 (w₀ : w178017 L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C w496545 x S ν w673289 : ℝ) : ℝ :=
  w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M) (w926911 (n := n) (M := M) f h η β₀ q₃ C w496545 x) S h ν (w915061 w₀ ϖ)
    (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n w673289 S)

theorem w736569 (w₀ : w178017 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (w183792 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ w496545 : ℝ, 0 < w496545 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ w437575 : ℝ, ∀ c₀ : ℝ,
    w437575 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, w699599 β₀ η n (f t)) → c₁ * n ≤ w428658 β₀ η f →
    (1 ≤ w924283 N n M (w334975 A x) ∧ (w178955 N n M (w334975 A x) : ℝ) ≤ C' * w924283 N n M (w334975 A x) ∧
      ((w924283 N n M (w334975 A x) + w178955 N n M (w334975 A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, w699599 β₀ η n (w606557 (n := n) (M := M) f (w334975 A x) t)) ∧ (∀ t b, w699599 β₀ η n (w747806 (n := n) (M := M) f (w334975 A x) η x t b)) ∧
      c₁' * n ≤ w428658 β₀ η (w606557 (n := n) (M := M) f (w334975 A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + v888293 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ w926911 (n := n) (M := M) f h η β₀ q₃ C w496545 x ∧
        w926911 (n := n) (M := M) f h η β₀ q₃ C w496545 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ w334975 A x * (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * w334975 A x / x ^ c₀) ≤ 1 ∧
        v079129 w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C w496545 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + w334975 A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ w334975 A x / (64 * n) * (v079129 w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C w496545 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          w334975 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / w226739 N n M ≤ x ^ a' ∧
      w106401 (w334975 A x) (64 * n) (w226739 N n M) (v079129 w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C w496545 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * w494843 (n := n) (M := M) f (w334975 A x) η x β₀ τ * Real.log q + w924283 N n M (w334975 A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      w715665 (w334975 A x) (64 * n) (w226739 N n M) (w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (v153280 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (w924283 N n M (w334975 A x) + w178955 N n M (w334975 A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have w672386 : 0 ≤ v888293 w₀ ϖ := by
    unfold v888293
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (w494630 w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + v888293 w₀ ϖ + |w915061 w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (w915061 w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + v888293 w₀ ϖ + |w915061 w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + v888293 w₀ ϖ + |w915061 w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ w370961 δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have w654677 : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := w279984.w481695 w₀ ϖ hβ₀ w183792 C w370961 hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := w279984.w580392 w₀ ϖ hβ₀ w183792 hc₁ C hδ hA hc₀
  obtain ⟨x₄, w198760⟩ := w279984.w498829 hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η w358774 w355243 n hn w655724 hnx N M f hN hM w589469 w054873 w749115
  have hm1 := le_max_left x₁ x₃
  have w304552 := le_max_right x₁ x₃
  have w078760 := le_max_left x₄ ((2 : ℝ) ^ 11)
  have w220255 := le_max_right x₄ ((2 : ℝ) ^ 11)
  have w390114 := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have w829658 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have w681869 : x₁ ≤ x := by linarith
  have w488650 : x₃ ≤ x := by linarith
  have w016719 : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ w334975 A x := w279984.w616313 A x
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w358774
  have w282593 : η ≤ 1 / (2 : ℝ) ^ w334975 A x := w857510.w536597 hA hx2 w355243
  have w492019 : η ≤ 1 / 100 := by
    have w754179 : (2 : ℝ) ^ 10 ≤ 2 ^ w334975 A x := pow_le_pow_right₀ (by norm_num) hg
    have w206190 := one_div_le_one_div_of_le (by norm_num) w754179
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have w719159 : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have w733795 := w279984.w332585 N n M (w334975 A x)
  have hB := w279984.w393927 N n M hn hg
  have hK := w279984.w578409 hN hn hM hg
  have w885552 : (w178955 N n M (w334975 A x) : ℝ) ≤ 60 * w924283 N n M (w334975 A x) := by exact_mod_cast hB
  have w212454 : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, w189047.wt (w189047.w225257 fun k => f α.1 k - α.2.1) η n 0 (w519940 β₀ η) := by
    refine le_trans (w279984.w632695 f w054873 hβ₀ w458178 hN hn hM hc₁.le w749115) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      w279984.w091452 w458178 fun k => le_trans (Nat.sub_le _ _) ((w054873 α.1).1 k)
  have w823456 : (∑ α : Fin N × Fin n × Fin M, w189047.wt (w189047.w225257 fun k => f α.1 k - α.2.1) η n 0
      (w519940 β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => w279984.w972429 _ hβ₀ w183792 w458178 w492019 n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have w547309 : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      w189047.wt (w189047.w225257 fun k => f α.1 k - α.2.1) η n 0 (w519940 β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) w212454
  have w725415 : ((w924283 N n M (w334975 A x) + w178955 N n M (w334975 A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [w733795]
    have w227885 : ((v153280 n : ℕ) : ℝ) = 50 * n := by unfold v153280; push_cast; ring
    have e : ((N * n * M * ((v153280 n + 1) * 2 ^ w334975 A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((v153280 n : ℝ) + 1) * (2 : ℝ) ^ w334975 A x := by push_cast; ring
    rw [e]
    exact w857510.v708517 hxt w654677 w589469 (by positivity) (by rw [w227885]; linarith)
      (by positivity) (w279984.w869782 hA hx1)
  refine ⟨⟨hK, le_trans w885552 (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), w725415,
    fun t => w279984.w293350 f _ w054873 t,
    fun t b => w279984.w863963 f _ w054873 w183792 w458178 w282593 hn w719159 t b, ?_⟩, ?_⟩
  · have := w279984.w310431 (M := M) f w054873 hβ₀ w458178 hN hn hM hg hc₁.le w749115
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h w420040 w082166 q q₃ w094685 w423175 w769461 w572603 ν w221587 hν τ
  have w966802 : Real.log q₃ ≤ 2 * x ^ 2 + v888293 w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨w027846, w324863, w265019⟩ := w198760 x w016719 n hn hnx N M hN hM w589469
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have w467043 : w194418 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ w334975 A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (w334975 A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg w027846 h3) h2g) w324863)
  obtain ⟨w018003, w049608, w017120, w183398⟩ := hx₃ x w488650 n hn hnx N M hN hM w589469 _ w212454 w823456 h w420040 w082166
    (Real.log q₃) w769461 w966802 ν w221587 hν _ w027846 w467043
  have w806519 : ((N * n * M * ((v153280 n + 1) * 2 ^ w334975 A x) : ℕ) : ℝ) ≤ 61 * (w924283 N n M (w334975 A x) : ℝ) := by
    rw [← w733795]; push_cast; linarith
  have w292249 := w279984.w587758 (M := M) f (w334975 A x) w054873 hβ₀ w183792 w458178 w282593 hn w719159 τ
  have hex := hx₁ x w681869 n hn w655724 hnx N M hN hM w589469 _ _ _ w547309 w823456 w806519 w292249 h w420040 w082166
    (Real.log q) (Real.log q₃) w094685 w423175 w769461 w572603 ν w221587 hν _ w027846 w467043
  have w076847 : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨w076847, w018003, w049608, w324863, w017120, w183398⟩, w857510.w579106 hx1 hA hN hn hM w589469, hex, ?_⟩
  rw [← Nat.cast_add, w733795]
  exact w265019

end w920300.v493898

