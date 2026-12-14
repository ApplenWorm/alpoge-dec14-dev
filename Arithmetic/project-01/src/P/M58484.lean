import Mathlib
import P.M21610
import P.M63649
import P.M11101
import P.M31547
import P.M98298
import P.M57080
import P.M71076
import P.M96409
import P.M93552
import P.M32180
import P.M11106

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex
variable {g : ℕ}

private lemma w231131 (a b : v460876 g ℤ) : v886128 (a * b) = v886128 a * v886128 b := by
  simp only [v886128]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma w545080 : v886128 (1 : v460876 g ℤ) = 1 := by
  simp [v886128]

private lemma w963817 (a b : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (a * b).1 τ = v089970 a.1 (v089970 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [h1, h1, h1, Submonoid.coe_mul, w231131]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma w893910 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma v834731 {τ : w300491 g} : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := w465531 g
  rw [h1, OneMemClass.coe_one, w545080]
  exact (h3 τ).1

private lemma w674475 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a⁻¹.1 (v089970 a.1 τ) = τ := by
  rw [← w963817 _ _ hτ, inv_mul_cancel, v834731]

private lemma w009097 (a : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 a.1 (v089970 a⁻¹.1 τ) = τ := by
  rw [← w963817 _ _ hτ, mul_inv_cancel, v834731]

private lemma w991208 (a : w467740 g) : ContinuousOn (v089970 a.1) (w499241 g) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [show v089970 a.1 = w913766 (v886128 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma w866943 (σ : w300491 g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    w893002 (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = w893002 σ + z.im * S.trace := by
  simp [w893002, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma w605387 {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have w094685 : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have w350689 : 1 ≤ a := one_le_pow₀ w094685
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have w463900 : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have w354342 : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have w462571 : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ w094685 (by nlinarith)
  rw [hC₁, mul_pow]
  have w227763 : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) w227763.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma w329930 {D X Y w434347 w403459 w854751 : ℝ} (m k : ℕ) (hD : 0 < D) (w255646 : 0 ≤ w434347)
    (hN : w403459 ^ 2 = D * Y ^ 2) (hU : w434347 ≤ w854751 * w403459 ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * w434347 ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * w854751 ^ 2 * (Y ^ 2) ^ k := by
  have w315701 : w434347 ^ 2 ≤ w854751 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc w434347 ^ 2 ≤ (w854751 * w403459 ^ k) ^ 2 := pow_le_pow_left₀ w255646 hU 2
      _ = w854751 ^ 2 * (w403459 ^ 2) ^ k := by ring
      _ = w854751 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * w434347 ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (w854751 ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left w315701 (by positivity)
    _ = (X ^ 2) ^ (k + 1) * w854751 ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma w437039 {D Y w443598 w403459 s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ w443598)
    (hN : w403459 ^ 2 = D * Y ^ 2) (w172889 : w443598 ≤ s * w403459 ^ n) : w443598 ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc w443598 ^ 2 ≤ (s * w403459 ^ n) ^ 2 := pow_le_pow_left₀ hF w172889 2
    _ = s ^ 2 * (w403459 ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma w140954 {D Y w443598 w403459 s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : w403459 ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ w443598) (w606045 : 0 ≤ w403459)
    (h : w443598 ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : w443598 ≤ s / 2 * w403459 ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : w443598 ^ 2 ≤ (s / 2 * w403459 ^ n) ^ 2 := by
    calc w443598 ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (w403459 ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * w403459 ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem w724979 {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : w467740 g, ∀ τ ∈ w499241 g,
      ‖w814753 M (v089970 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖w814753 M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : w467740 g) (σ : w300491 g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ w893002 σ →
      η * w893002 σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        v354052 c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : w300491 g → ℂ) (s : ℝ), w429824 M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖w344779 M T (v089970 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (v089970 γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖w814753 M (v089970 γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖w344779 M T (v089970 γ.1 σ) ^ (k + 1) * u (v089970 γ.1 σ)‖ ≤
        s / 2 * ‖w814753 M (v089970 γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, w554030⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS w815496 k u s hu hs w700477
  set C₁ := max C δ with hC₁
  have w215285 : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨w288212, w618460, -, w674703⟩ := w465531 g
  have hact : ∀ τ ∈ w499241 g, v089970 γ.1 τ ∈ w499241 g := by
    intro τ hτ; rw [w288212]; exact ((w674703 _ (w618460 γ).1).2 τ hτ).1
  obtain ⟨w854751, w792005⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with w605702
  have w297726 : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ w499241 g := fun z hz => by
    obtain ⟨B, hBs, w816854⟩ := w815496 z hz
    exact (w289012.w897536 _ hBs).1 w816854.1
  have w579870 : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((w618460 γ).2 _ (w297726 z hz)).1
  obtain ⟨T', hT', w613870⟩ := w289012.w735316 hB hT γ
  have w868546 : ∀ z : ℂ, -η ≤ z.im → ‖w814753 M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, w816854⟩ := w815496 z hz
    obtain ⟨_, _, hn'⟩ := w289012.v414582 w542662 hB h7 hBs hT'
    rw [(hn' _ (w297726 z hz)).2]
    exact (pi_norm_le_iff_of_nonneg w215285.le).2 fun i => ((w554030 _ w816854).2.1 i).trans (le_max_left _ _)
  have w434931 : ∀ z : ℂ, -η ≤ z.im → ‖w344779 M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (w893002 σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, w816854⟩ := w815496 z hz
    obtain ⟨T'', hT'', hn'⟩ := w289012.v414582 w542662 hB h7 hBs hT'
    rw [(hn' _ (w297726 z hz)).1, ← w866943 σ S z B]
    exact ((w554030 _ w816854).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have w458178 : -η ≤ (0 : ℂ).im := by simp; linarith
  have w800715 : δ ≤ ‖w814753 M σ‖ := by
    obtain ⟨B, hBs, w816854⟩ := w815496 0 w458178
    obtain ⟨_, _, hn'⟩ := w289012.v414582 w542662 hB h7 hBs hT'
    rw [h0] at w816854
    have hs0 := w297726 0 w458178
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (w554030 _ w816854).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : w131941 (fun τ => w344779 M T τ ^ (k + 1) * u τ) :=
    w528001.w612209 (w528001.w472833 (w528001.w274206 hB T) (k + 1))
      hu.w499379
  set Φ : ℂ → ℂ := fun z => (w344779 M T (v089970 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (v089970 γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have w000881 : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ w499241 g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => w297726 w (le_of_lt hw)
    have h1 := w528001.w846131 w465531 γ σ (S.map ofReal) hf w000881
    have h2 := w528001.w075173 γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (w579870 z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖w344779 M T (v089970 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (v089970 γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖w344779 M T (v089970 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (v089970 γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖w344779 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max w854751 0 ^ 2 *
        (‖w814753 M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (w579870 z hz)
    have hU : ‖u (v089970 γ.1 (σ + z • S.map ofReal))‖ ≤
        max w854751 0 * ‖w814753 M (v089970 γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (w792005 _ (hact _ (w297726 z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left w854751 0) (pow_nonneg (norm_nonneg _) _))
    have := w329930 (X := ‖w344779 M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (w297726 z hz)) hU
    rw [← w613870 _ (w297726 z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * w893002 σ)) * max w854751 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (w893002 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * w893002 σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [w605702]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖w344779 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max w854751 0 ^ 2 *
          (‖w814753 M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (w893002 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max w854751 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖w344779 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (w893002 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (w434931 z hz') 2) _
          have hY : (‖w814753 M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (w868546 z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (w893002 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max w854751 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * w893002 σ)) * max w854751 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have w107963 : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (w579870 z hz')
    have he := w437039 n hD (norm_nonneg _) (h7 γ _ (w297726 z hz')) (w700477 z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (w868546 z hz') 2) n) (sq_nonneg s)
  have hPL := w910419.w122722 (F := Φ) (by positivity) hdiff hA w107963
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have w169087 := w605387 (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := w579870 0 w458178; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := w297726 0 w458178
  rw [h0] at hs0
  refine w140954 n hD0 (h7 γ σ hs0) hδ.le w800715 hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [w605702]; exact w169087) (sq_nonneg s)

theorem w948246 : w771673 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, w418967, w383172, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := w146316 g M 𝒯 hL
  set W := v460018 𝔩 τ₀ with hW
  have hWs : W ⊆ w499241 g := fun τ hτ => hτ.1
  have w637173 : (w537560 W {τ | v354052 c τ}).Finite := w690154 g c 𝔩 τ₀ hc hN
  have w512847 : ∀ Z ∈ w537560 W {τ | v354052 c τ}, ∃ (w431854 : Lie g) (τ' : w300491 g), w496948 w431854 τ' ∧ Z = v460018 w431854 τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨w288212, w618460, -, -⟩ := w465531 g
    obtain ⟨w736717, -, w859965⟩ := w802910 g (v886128 γ.1) (w618460 γ).1
    obtain ⟨w431854, w520905⟩ := w736717 𝔩
    obtain ⟨w504272, -, -, w102701, -⟩ := (w859965 𝔩 w431854 w520905).2.2 τ₀ hN.1
    refine ⟨w431854, _, w504272 hN, ?_⟩
    rw [show v089970 γ.1 = w913766 (v886128 γ.1) from funext (w288212 γ.1), w102701]
  choose! w321386 w002717 w449987 w025614 using w512847
  choose w358701 w897961 using fun Z : Set (w300491 g) => w383172 (w398963 (w321386 Z)) (w040329 (w002717 Z))
  obtain ⟨R₁, hR₁⟩ := (w637173.image w358701).bddAbove
  obtain ⟨R₀, hR₀⟩ := w724979 hB h7 hη hT
  set R := max R₀ R₁
  set w176945 := {τ : w300491 g | v354052 c τ ∧ w893002 τ ≤ R}
  have hKc : IsCompact w176945 := (w542662 g).2.2.1 c R hc
  have w485425 : ∀ Z ∈ w537560 W {τ | v354052 c τ}, IsCompact (Z ∩ w176945) := by
    intro Z w512847
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ w176945 := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [w025614 Z w512847] at hx' ⊢
    exact (w504161 g _ _ (w449987 Z w512847)).2.2.1 x hxK.1.1 hx'
  have : Finite (w467740 g ⧸ w006465 g M) := Subgroup.finite_quotient_of_finiteIndex
  have w816570 : ∀ (Z : Set (w300491 g)) (q : w467740 g ⧸ w006465 g M), ∃ x : w467740 g,
      (∃ y : w467740 g, v089970 y.1 '' W = Z ∧ (y : w467740 g ⧸ w006465 g M) = q) →
        v089970 x.1 '' W = Z ∧ (x : w467740 g ⧸ w006465 g M) = q := by
    intro Z q
    by_cases h : ∃ y : w467740 g, v089970 y.1 '' W = Z ∧ (y : w467740 g ⧸ w006465 g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick w816570 using w816570
  set Q := fun Z : Set (w300491 g) => {q : w467740 g ⧸ w006465 g M | ∃ y : w467740 g, v089970 y.1 '' W = Z ∧ (y : w467740 g ⧸ w006465 g M) = q}
  refine ⟨⋃ Z ∈ w537560 W {τ | v354052 c τ}, ⋃ q ∈ Q Z, v089970 (pick Z q)⁻¹.1 '' (Z ∩ w176945), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, w512847, q, hq, y, ⟨w687878, -⟩, rfl⟩ := hx
    rw [← (w816570 Z q hq).1] at w687878
    obtain ⟨w, hw, rfl⟩ := w687878
    rw [w674475 _ (hWs hw)]
    exact hw
  · exact w637173.isCompact_biUnion fun Z w512847 => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (w485425 Z w512847).image_of_continuousOn ((w991208 _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := w418967 τ hτ.1
  have w230561 : v089970 γ.1 '' W ∈ w537560 W {τ | v354052 c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ w893002 (v089970 γ.1 τ)
  · right
    set Z := v089970 γ.1 '' W
    have w087715 : v089970 γ.1 τ ∈ v460018 (w321386 Z) (w002717 Z) := w025614 Z w230561 ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, w136572, w815496⟩ := w897961 Z (v089970 γ.1 τ) hγ w087715.2
      ((hR₁ ⟨Z, w230561, rfl⟩).trans ((le_max_right _ _).trans hR))
    have w847376 := (w504161 g _ _ (w449987 Z w230561)).2.1 _ w087715
    have key := hR₀ γ⁻¹ (v089970 γ.1 τ) S ((le_max_left _ _).trans hR) w136572 w815496 k u s hu hs ?_
    · rwa [w674475 _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, w816854⟩ := w815496 z hz
    have hmem : v089970 γ.1 τ + z • S.map ofReal ∈ w499241 g :=
      (w289012.w897536 _ hBs).mp w816854.1
    have hws := w798249 g _ _ S w847376.1 hSU z hmem
    rw [w847376.2.1, ← w025614 Z w230561] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', w674475 _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨w859824, hxq⟩ := w816570 (v089970 γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (v089970 γ.1 '' W) γ)⁻¹ * γ ∈ w006465 g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (v089970 γ.1 '' W) γ, ?_, v089970 (pick (v089970 γ.1 '' W) γ)⁻¹.1 (v089970 γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, w230561, γ, ⟨γ, rfl, rfl⟩, v089970 γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [w963817 _ _ (w893910 _ (w893910 _ hτ.1)), w009097 _ (w893910 _ hτ.1),
        w674475 _ hτ.1]

end w810138
