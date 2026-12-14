module
public import P.M14197
public import P.M40144
public import P.M65194
public import P.M05123
public import P.M96174
public import P.M09622
public import P.M26905
public import P.M12300

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w635530
open w357961 w357961.w080701 w903466

private lemma w541735 {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    w825613.w742702 g om i ≤ S := by
  unfold w825613.w742702
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma w459456 {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (w418518 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (w321511 γ e om i) := by
  unfold w321511 w825613.w321511 w825613.w742702
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (w418518.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma w603168 {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (w136937 e om i) := by
  unfold w136937 w825613.w136937
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem w971438 {ω : v052466} {S : ℝ} {n : ℕ} {V : Fin 2 → w131897 → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : w849085 i₀ om) (w766938 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w733139 ω S n (fun _ => ![om, om]) V) :
    w733139 ω S n (fun _ => ![w321511 γ e om, w136937 e om]) V := by
  obtain ⟨hmeas, -, hanti, w579418⟩ := hom
  have hS1 : 1 ≤ S := by have := w766938 0 0; have := (om 0 0).2; linarith
  have w948457 : ∀ i μ, (w321511 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold w321511 w825613.w321511
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := w541735 (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => w766938 j μ) i
    have h2 := w766938 i μ
    linarith
  have w651264 : ∀ i μ, (w136937 e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold w136937 w825613.w136937
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := w766938 i μ
    have h2 := w766938 (i + 1) μ
    linarith
  have hX : w849085 n (w321511 γ e om) := by
    refine ⟨w459456 w418518 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact w948457 m μ
    · unfold w321511 w825613.w321511
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : w825613.w742702 (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [w825613.w742702]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ w825613.w742702 (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold w825613.w742702
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have w617143 := w579418 m (by omega)
      have w020316 := w579418 (m - 1) (by omega)
      simp [w321511, w825613.w321511, w825613.w742702, hm0, w617143, w020316, he₀]
  have hY : w849085 n (w136937 e om) := by
    refine ⟨w603168 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact w651264 m μ
    · unfold w136937 w825613.w136937
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have w617143 := w579418 m (by omega)
      have w020316 := w579418 (m + 1) (by omega)
      simp [w136937, w825613.w136937, w617143, w020316, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P w572634 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P w572634
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact w948457 m μ
    · exact w651264 m μ



theorem w410547 {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (w817782 : Real.log G ≤ S) (hσ : 1 ≤ σ) (w413779 : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have w732630 : 0 < σ := by linarith
  have w736210 : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul w732630.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos w732630
  have w870095 : 0 ≤ Real.log G := Real.log_nonneg hG
  have w170082 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem w683114 {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (w817782 : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (w413779 : σ ≤ S) (w605702 : 1 ≤ lam) (w223223 : lam ≤ G) (w784983 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have w870095 : 0 ≤ Real.log G := Real.log_nonneg hG
  have w262360 : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) w223223
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have w578794 : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) w817782 w870095 (by positivity)
  have w823203 : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' w262360 (by positivity)
  have w224482 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w946128 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w429335 : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have w687945 : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [w687945, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left w429335 h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have w694113 : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma w165652 {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have w694113 : S ^ 3 = S * S ^ 2 := by ring
  have w033666 : S ^ 4 = S * S ^ 3 := by ring
  have w931234 : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have w383785 : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [w694113]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [w033666]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [w931234]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem w209259 {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (w903318 : S ^ 50 ≤ G)
    (w817782 : Real.log G ≤ S) (hσ : 1 ≤ σ) (w413779 : σ ≤ S) (w691000 : Real.log Hn ≤ S) (hk : 0 ≤ k) (w009056 : k ≤ G)
    (ht₀ : 1 ≤ t₀) (w666504 : k * t₀ = lam) (w223223 : lam ≤ G) (w099464 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, w042049, w182631, w109661⟩ := w165652 hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w639091 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) w903318
  have w729402 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w002381 : G ≤ G ^ 3 := le_self_pow₀ w417284 (by norm_num)
  have w688451 : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) w736210.le
  have w174020 : G ^ 3 = G * G ^ 2 := by ring
  have w870257 : 0 ≤ Real.log G := Real.log_nonneg w417284
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← w666504]; ring
    rw [h1, w174020]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right w223223 (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) w736210.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) w817782 w870257 (by positivity)
    have w574061 : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have w031107 : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [w174020]
    exact mul_le_mul w223223 hB' w031107 w736210.le



theorem w720658 {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (w903318 : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (w486122 : t₀ ≤ lam) (hk : 0 ≤ k) (w009056 : k ≤ G) (w012733 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with w099048
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [w099048, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have w268958 : S * x = 1 := by rw [w099048]; field_simp
  have w646482 : 0 < S ^ 50 := by positivity
  have w736210 : 0 < G := lt_of_lt_of_le w646482 w903318
  have w498175 : G⁻¹ ≤ x ^ 50 := by
    rw [w099048, inv_pow]
    exact inv_anti₀ w646482 w903318
  have w470049 : 0 ≤ G⁻¹ := inv_nonneg.mpr w736210.le
  have w224482 : 0 < S ^ 4 := by positivity
  have w846707 : 0 < t₀ := lt_of_lt_of_le w224482 ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [w099048, inv_pow]
    exact inv_anti₀ w224482 ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ w846707 w486122).trans hti
  have w595055 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (w846707.trans_le w486122).le
  have w115471 : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have w911673 : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, w268958]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have w547303 : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one w736210]; exact w009056
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right w547303 w470049
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have w251914 : 0 < x ^ 9 := by positivity
      have w560937 : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have w405886 : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left w560937 hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs w251914.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ w470049 w498175 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end w883580.w635530
