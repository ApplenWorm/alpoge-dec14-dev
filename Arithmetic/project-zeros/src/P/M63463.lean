module

public import P.M12531
public import P.M06283

@[expose] public section

namespace w920300.w983485

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w934879 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (τ : G) (t : ℝ) :
    ‖w857576 T (target γ ψ u0 T τ) t‖ ≤
      ‖w357306 u0 T t‖ + ‖w357306 u0 T (t + γ)‖ + ‖w357306 u0 T (t - γ)‖ := by
  rw [w743143 γ ψ hu0 hT]
  have h1 : ‖ψ τ / 2 * w357306 u0 T (t + γ)‖ ≤ ‖w357306 u0 T (t + γ)‖ := by
    have e : ‖ψ τ / 2 * w357306 u0 T (t + γ)‖ = ‖ψ τ‖ / 2 * ‖w357306 u0 T (t + γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (w357306 u0 T (t + γ)), norm_nonneg (ψ τ)]
  have h2 : ‖starRingEnd ℂ (ψ τ) / 2 * w357306 u0 T (t - γ)‖ ≤ ‖w357306 u0 T (t - γ)‖ := by
    have e : ‖starRingEnd ℂ (ψ τ) / 2 * w357306 u0 T (t - γ)‖ =
        ‖ψ τ‖ / 2 * ‖w357306 u0 T (t - γ)‖ := by
      simp [norm_mul, norm_div]
    rw [e]
    nlinarith [hψ τ, norm_nonneg (w357306 u0 T (t - γ)), norm_nonneg (ψ τ)]
  have h3 := norm_add_le (w357306 u0 T t + ψ τ / 2 * w357306 u0 T (t + γ))
    (starRingEnd ℂ (ψ τ) / 2 * w357306 u0 T (t - γ))
  have h4 := norm_add_le (w357306 u0 T t) (ψ τ / 2 * w357306 u0 T (t + γ))
  linarith

theorem w260599 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ}
    (hu0 : 0 < u0) (hT : 0 ≤ T) (t : ℝ) :
    ∑ τ : G, ‖w857576 T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 * Fintype.card G *
      (‖w357306 u0 T t‖ ^ 2 + ‖w357306 u0 T (t + γ)‖ ^ 2 + ‖w357306 u0 T (t - γ)‖ ^ 2) := by
  have hτ : ∀ τ : G, ‖w857576 T (target γ ψ u0 T τ) t‖ ^ 2 ≤ 3 *
      (‖w357306 u0 T t‖ ^ 2 + ‖w357306 u0 T (t + γ)‖ ^ 2 + ‖w357306 u0 T (t - γ)‖ ^ 2) := by
    intro τ
    have h := w934879 (γ := γ) hψ hu0 hT τ t
    have h0 := norm_nonneg (w857576 T (target γ ψ u0 T τ) t)
    have hm := mul_self_le_mul_self h0 h
    nlinarith [sq_nonneg (‖w357306 u0 T t‖ - ‖w357306 u0 T (t + γ)‖),
      sq_nonneg (‖w357306 u0 T t‖ - ‖w357306 u0 T (t - γ)‖),
      sq_nonneg (‖w357306 u0 T (t + γ)‖ - ‖w357306 u0 T (t - γ)‖)]
  calc _ ≤ ∑ τ : G, 3 *
        (‖w357306 u0 T t‖ ^ 2 + ‖w357306 u0 T (t + γ)‖ ^ 2 + ‖w357306 u0 T (t - γ)‖ ^ 2) :=
        Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w651915 {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (ξ : ℝ) :
    ‖w357306 u0 T ξ‖ ^ 2 ≤ 2 * (w089582 u0 T ^ 2 + 4) / (1 + ξ ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (w357306 u0 T ξ)
  rcases le_or_gt |ξ| 1 with h | h
  · have h1 := w897723 hu0 hT ξ
    have w887064 : ξ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    have hm := mul_self_le_mul_self hn h1
    nlinarith [mul_nonneg (sq_nonneg ‖w357306 u0 T ξ‖) (sub_nonneg.2 w887064)]
  · have hpos : 0 < |ξ| := by linarith
    have hξ : ξ ≠ 0 := abs_pos.1 hpos
    have h1 := w605649         hu0 hT hξ
    have h2 : ‖w357306 u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
    have h3 : ‖w357306 u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
      rw [← sq_abs ξ]
      nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
    have w512697 : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
    nlinarith [mul_nonneg (sq_nonneg ‖w357306 u0 T ξ‖) (sub_nonneg.2 w512697),
      sq_nonneg (w089582 u0    T)]

theorem w527677 {u0 T r ξ : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : r ≤ |ξ|) : ‖w357306 u0 T ξ‖ ^ 2 ≤ 8 / r ^ 2 / (1 + ξ ^ 2) := by
  rw [div_div, le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (w357306 u0 T ξ)
  have hpos : 0 < |ξ| := lt_of_lt_of_le hr hξ
  have h1 := w605649 hu0 hT (abs_pos.1 hpos)
  have h2 : ‖w357306 u0 T ξ‖ * |ξ| ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
  have h3 : ‖w357306 u0 T ξ‖ ^ 2 * ξ ^ 2 ≤ 4 := by
    rw [← sq_abs ξ]
    nlinarith [mul_self_le_mul_self (mul_nonneg hn hpos.le) h2]
  have w367731 : r ^ 2 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ hr.le hξ 2
  have w347094 : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left w367731 (sq_nonneg ‖w357306 u0 T ξ‖),
    mul_le_mul_of_nonneg_left w347094 (mul_nonneg (sq_nonneg ‖w357306 u0 T ξ‖) (sq_nonneg ξ))]

theorem w101077 (D : v478720 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ‖D.v137121 T k F F t‖ ≤ (∑ σ : G, ‖D.coef σ k‖) * ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2 := by
  unfold v478720.v137121
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨x, hx⟩ : ∃ x : G → ℝ, ∀ τ, x τ = ‖w857576 T (F τ) t‖ := ⟨_, fun _ => rfl⟩
  have w795422 : ∑ τ : G, x (σ * τ) ^ 2 = ∑ τ : G, x τ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  calc ∑ τ : G, ‖w857576 T (F (σ * τ)) t * starRingEnd ℂ (w857576 T (F τ) t)‖ =
        ∑ τ : G, x (σ * τ) * x τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [norm_mul, Complex.norm_conj, hx, hx]
    _ ≤ ∑ τ : G, (x (σ * τ) ^ 2 + x τ ^ 2) / 2 :=
        Finset.sum_le_sum fun τ _ => by nlinarith [sq_nonneg (x (σ * τ) - x τ)]
    _ = ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, w795422]
        simp only [hx]
        ring

theorem w971566 (γ : ℝ) (ψ : G → ℂ) {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T)
    (τ : G) : Continuous (w857576 T (target γ ψ u0 T τ)) := by
  have h := w648894 hu0 hT
  have e : w857576 T (target γ ψ u0 T τ) = fun t => w357306 u0 T t +
      ψ τ / 2 * w357306 u0 T (t + γ) + starRingEnd ℂ (ψ τ) / 2 * w357306 u0 T (t - γ) :=
    funext (w743143 γ ψ hu0 hT τ)
  rw [e]
  exact (h.add (continuous_const.mul (h.comp (continuous_id.add continuous_const)))).add
    (continuous_const.mul (h.comp (continuous_id.sub continuous_const)))

theorem w354417 (D : v478720 sh) (T : ℝ) (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, Continuous (w857576 T (F τ))) : Continuous (fun t => D.v137121 T k F F t) := by
  unfold v478720.v137121
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ => (hF (σ * τ)).mul (Complex.continuous_conj.comp (hF τ)))

theorem w970212 (D : v478720 sh) (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : D.idx) (δ : ℝ),
    0 < δ → δ ≤ 1 → ∫⁻ t : ℝ, ENNReal.ofReal (|D.v668546 k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2))) ≤ ENNReal.ofReal C := by
  obtain ⟨C0, h0⟩ := w443946 D 0
  obtain ⟨C1, h1⟩ := w443946 D (-γ)
  obtain ⟨w171972, h2⟩ := w443946 D γ
  refine ⟨max C0 0 + max C1 0 + max w171972 0, by positivity, fun k δ hδ hδ1 => ?_⟩
  have hw := w858434 D k hδ
  have hm : ∀ c : ℝ, Measurable fun t : ℝ => ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - c) ^ 2)) :=
    fun c => (hw.abs.div (by fun_prop) (fun t => by positivity)).measurable.ennreal_ofReal
  have e : (fun t : ℝ => ENNReal.ofReal (|D.v668546 k δ t| *
      (1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)))) =
      fun t => ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - 0) ^ 2)) +
        ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - -γ) ^ 2)) +
        ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - γ) ^ 2)) := by
    funext t
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [sub_zero, sub_neg_eq_add]
    ring
  rw [e, lintegral_add_left (f := fun t => ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - 0) ^ 2)) +
      ENNReal.ofReal (|D.v668546 k δ t| / (1 + (t - -γ) ^ 2))) ((hm 0).add (hm (-γ))),
    lintegral_add_left (hm 0)]
  calc _ ≤ ENNReal.ofReal (max C0 0) + ENNReal.ofReal (max C1 0) + ENNReal.ofReal (max w171972 0) := by
        gcongr
        · exact (h0 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h1 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · exact (h2 k δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end w920300.w983485
