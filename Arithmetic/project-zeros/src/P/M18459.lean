module

public import P.M17872
public import P.M52190
public import P.M23067
public import P.M91135
public import P.M18055
public import P.M69843
public import P.M06229
public import P.M02530
public import P.M45275
public import P.M52460
public import P.M12678

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

namespace w517093

private theorem w919474 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {d d' : ℝ} (h : w623087 y y' d)
    (h' : w623087 y' y'' d') : w623087 y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem w370131 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {d d' : ℝ} (h : w623087 y y' d)
    (hd : d ≤ d') : w623087 y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem w007799 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R R' o o' : ℝ} (h : w790130 y R o)
    (hR : R ≤ R') (ho : o ≤ o') : w790130 y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem w606764 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} (w462571 : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.w342685 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.w342685 2 q α : ℝ) ∧ (e.w342685 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have w713276 := NeZero.ne (e.w342685 2 q α)
  have w190203 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [w561867.w342685, hs] at w713276 ⊢
    split_ifs at w713276 ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := w462571 α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at w713276
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [w561867.w342685, hs]
    constructor <;> linarith

private theorem w544520 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (w462571 : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.w342685 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.w342685 2 q α) + Real.log 2 ∧
      Real.log (e.w342685 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := w606764 e w462571 α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.w342685 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.w342685 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem w555903 {σ Pl w776805 : Type} [Fintype σ] [Fintype Pl] {sc : w816080} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (w829438 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (w605702 : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold w107891
  have hwt : 0 ≤ ∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold w189047.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have w354342 : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ w354342
    unfold w189047.w225257
    have := w829438 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have w203211 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ -
      (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) w203211
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg w605702 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg w605702 hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem w786620 {sc : w816080} (hT : w648824.w841544 sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w687945 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ w648824.v670591
    rw [← Real.rpow_add w404670]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg w404670.le _
  nlinarith

private theorem w021165 {sc : w816080} (hT : w648824.w841544 sc) {o w480636 M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : w480636 ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * w480636 + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hX := w786620 hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w463283 : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have w313712 : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 w404670.le)
    rw [← Real.rpow_add w404670] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (by norm_num))
  have w846707 : 0 < t := by linarith
  have w132991 : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ w404670 ht) (by norm_num)
  have w966046 : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg w404670.le _
  linarith

end w517093

open w517093

theorem w328923 (hS : w883580.w416668) : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.w342685 2 q α)] {D R o ε S S₁ w480636 : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.w342685 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    v477383.w142918 S S₁ w480636 → w480636 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : v568754 w sc h η (w716736 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), w206157 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : v568754 w sc h η (w352927 e h η lam A f) (e.w342685 2 q)
            (D + w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * w480636 + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.w066707 hH.inj wi t R' hH.w117456 s.y ∧
          ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w716736 A f)) s.y lo U δ →
            w648824.w974681 sc (w858600 h η (w352927 e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * w480636) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := w124386
  obtain ⟨w319233, h₅⟩ := w706686 hS
  obtain ⟨c₆, h₆⟩ := w694170 hS
  refine ⟨c₄ + w319233 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ _ D R o ε S S₁ w480636 k ν Hn J ϖ lam t hH hE ht hSup
    w904699 hqa hqz w922698 w229801 w394628 w906441 w199998 w772260 w181890 hδr w825093 w416657 hD0 w868476 w116903 w939206 hε0 w316566 w062544 w274091 hUT w889387 w582329 hM1
    w862079 h5 w049930 w739633 s
  have w889606 := hE.w350050
  have w240912 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) w889606.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w240912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w053758 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) w240912
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have w565757 : 0 ≤ Real.log sc.T := by linarith
  have w616890 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) w240912)
  have w650868 : 1 ≤ Θ := w053758.trans hE.w943696
  have hc₄ : c₄ ≤ c₄ + w319233 + c₆ + 1 := by omega
  have w462591 : w319233 ≤ c₄ + w319233 + c₆ + 1 := by omega
  have w857313 : c₆ ≤ c₄ + w319233 + c₆ + 1 := by omega
  have w005232 : ∀ c' ≤ c₄ + w319233 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + w319233 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') w565757
  have w236722 : ∀ c' ≤ c₄ + w319233 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ w857782 hc').trans ht
  have w264404 : ∀ c' ≤ c₄ + w319233 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + w319233 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ w650868 hc'
  have w421401 : sc.T ≤ (t : ℝ) := (le_self_pow₀ w857782 (by omega)).trans ht
  have w846707 : (0 : ℝ) < t := by linarith
  have w420040 : 1 ≤ h := w857782.trans (w421401.trans hH.w318159)
  have w767044 : 0 ≤ h := by linarith
  have w740422 : 0 ≤ lam := by linarith [hH.w571296]
  have w845218 := hH.w230822
  have w220145 : 1 ≤ Hn := by
    have hk := hH.w354613
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have w860464 : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have w675788 : 0 ≤ Real.log Hn := Real.log_nonneg w220145
  have w673012 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have w234552 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt w673012
    rwa [Real.sqrt_one] at this
  have w507653 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) w181890.w890057
  have w706862 : 0 ≤ Real.log S₁ := Real.log_nonneg w507653
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) w181890.w414919)
  have w494859 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) w706862
  have w251456 := fun α => w544520 e hH.w365539 α
  have w625586 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w922698) w229801
  have w370587 : 0 ≤ ((c₄ + w319233 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w565757
  have hG : sc.T ≤ sc.G := sc.w935568
  have w739744 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right w767044 w857782
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + w319233 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le w420040 w857782) (by omega)
    exact h1.trans (h2.trans hE.w919198)
  have w417284 : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) w240912) hG
  have w245868 : w107891 sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      w107891 sc h η m k₀ k₁ e f A 2 k (c₄ + w319233 + c₆ + 1) Θ lam ε ϖ t :=
    w254918 w857313 w650868 w740422 hε0 w845218 w767044
  have w462246 : 0 ≤ w107891 sc h η m k₀ k₁ e f A 2 k (c₄ + w319233 + c₆ + 1) Θ lam ε ϖ t :=
    w555903 (fun π j => (hH.w284285 π j).1) hH.w890138 w767044 (by linarith) w740422 hε0 w404670.le
  have w347471 : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w702144
  have w348618 : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have w102230 : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w264404 c₆ w857313) (Nat.cast_nonneg k)) w845218) w862079
  obtain ⟨wi, R', w462405, w461024, w518390, w775088⟩ := h₆ hH (w579524.mono w857313 hE) (w236722 c₆ w857313) hSup w274091 w062544
    (fun α => ⟨by linarith [w904699 α, (w251456 α).1, w005232 c₆ w857313], hqz α, hqa α⟩) w922698 w229801 w394628 w906441 w199998 w772260 w181890 hδr
    w825093 w416657 hD0 (le_trans (by linarith) w868476) w582329 hM1 (fun v v' => by omega) w116903 w939206 hε0 w316566 w102230
    (fun α => ⟨by linarith [(h5 α).1, w005232 c₆ w857313], by linarith [(h5 α).2, w005232 c₆ w857313]⟩) w049930
    (fun α => by linarith [w739633 α, w005232 c₆ w857313]) hUT s
  have hcell : ∀ α, ∃ ζ : w551197 w sc (e.w342685 2 q α) (w858600 h η (w352927 e h η lam A f) α), w648824.w464626 ζ := by
    intro α
    exact (hSup _ (w904072 hH α)).2 (e.w342685 2 q α)
      (by linarith [w904699 α, (w251456 α).1])
      (by linarith [w062544 α, (w251456 α).2])
  choose ζ' hζ' using hcell
  have w262964 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have w809520 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.w318159).trans w739744) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans w417284 (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have w018080 : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine w518390.trans (mul_le_mul_of_nonneg_left ?_ w846707.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [w262964])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ w846707]
    linarith only [w461024, w846707]
  have w833458 : ∀ v, w790130 (e.v049779 (ν v) s.y) (R' / t) (o + 3 * w480636) := fun v =>
    w007799 (w325189 (w841605 e (ν v) w181890 hqz w922698 w416657 hRS w348618 s.rat)) hrange le_rfl
  have w071831 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ w846707]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      w625586.trans ((Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have w688451 : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have w626430 : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have w121071 : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have w630804 : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left w234552 (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have w655081 : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos w404670]
    have w862524 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (w630804.trans hM) w655081 w565757 (by linarith)
    have w176155 : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have w534712 : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have w376869 := mul_le_mul_of_nonneg_left w176155 (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have w004267 : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have w754179 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [w376869, w004267, w688451]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ w846707.le
      have w754179 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [w121071, w534712, w862524, w754179]
    linarith only [h7, w262964]
  have w522544 : 0 ≤ w480636 := (div_nonneg zero_le_one (by linarith)).trans w181890.w458423
  have w663177 : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) w404670.le
  have w178908 : ∀ v, w790130 (e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * w480636 + (Fintype.card σ + 3) / sc.T) := fun v =>
    w007799 (w638687 e s.ζ s.good (ν v) w889606 w625586) w071831 (by linarith)
  have w983098 := w762090 hH.inj hH.w117456 wi (by have := hH.w354613; omega) w462405.2.2 hH.w162176 w018080
    (fun v => w007799 (w833458 v) le_rfl (by linarith)) w178908 s.w305471
  have w633597 := h₅ hH (w579524.mono w462591 hE) (w236722 w319233 w462591) w394628 hSup w462405 w262964 w809520
    (fun α => ⟨by linarith [w904699 α, w005232 w319233 w462591, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [w904699 α, (w251456 α).1, w005232 w319233 w462591], hqz α, hqa α⟩) w229801 w274091 w062544
    (fun α => ⟨by linarith [(h5 α).1, w005232 w319233 w462591], by linarith [(h5 α).2, w005232 w319233 w462591]⟩) w049930
    (fun α => by linarith [w739633 α, w005232 w319233 w462591]) hUT hM1 s.ζ ζ' s.good hζ'
  have w032394 := w021165 w889606 w939206 hδr w625586 w421401
  have w212805 : Θ ^ w319233 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + w319233 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w264404 w319233 w462591)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.w890138.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have w787560 : 0 ≤ o₁ sc := Real.rpow_nonneg w404670.le _
  have hno := mul_le_mul_of_nonneg_left w234552 w787560
  have w456160 : w623087 (e.w066707 hH.inj wi t R' hH.w117456 s.y) (w889322.v361912 fun α => (ζ' α).tow889322)
      ((ε + Θ ^ (c₄ + w319233 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine w370131 (w919474 w983098 w633597) ?_
    linarith only [w212805, w032394, hno]
  refine ⟨wi, R', w462405, w461024, w518390.trans (mul_le_mul_of_nonneg_left (by linarith) w846707.le),
    ⟨ζ', hζ', e.w066707 hH.inj wi t R' hH.w117456 s.y, w975957 w775088 le_rfl (by linarith) le_rfl, w456160⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (w579524.mono hc₄ hE) (w236722 c₄ hc₄) w394628 hSup w462405 hqz w229801 w274091 hUT w062544 s.y w833458 hδ

end w920300.w502244

end
