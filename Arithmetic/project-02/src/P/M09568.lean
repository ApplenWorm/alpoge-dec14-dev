import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem v153612 {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : w345138 Ω l) (m : ℕ) : ∃ z : List F, w345138 Ω z ∧ w709880 K z = (m : ℚ) • w709880 K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [w345138], by simp [w536948], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [w778945, h2]; push_cast; module

theorem w929189 {K σ : Type} [Field K] [Fintype σ] (f : v445937 K →ₗ[ℚ] ℝ) (M : σ → v445937 K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem w430125 : w184368 := by
  intro ⟨hC, hA⟩ w537989 w113497 w922230 w643445 w350212 hTop w252689 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, w222759, hH, -, hd⟩ := w922230 L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := w643445 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, w433773, nR, w980156⟩ := w113497 L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = v510590 K S₀ - w709880 K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := w929189 (B D) fun i => M i + X
  have d1 := v625252 hC hx hy
  refine ⟨2 * w236986 Ω F + |B (v892529 K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, w617143, w020316, w209388⟩ := v153612 (K := K) w222759 m
  have w240417 : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [w810414, (hI α α.2).1, add_assoc]
  have w121947 : (m : ℚ) • X + D + w709880 K (l₀ ++ z) = v510590 K S₀ + (m : ℚ) • (X + w709880 K l) := by
    rw [w778945, w020316, hD]; module
  obtain ⟨ν, U, w456038, -, w303567⟩ := w252689 L Ω K t x ht hx B hB F y hy _ I _ _
    (w350212 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (w433773 u) (w617143 u)) (fun α => by
      rw [w240417]
      refine ⟨(v282432.mono (fun i => ((w673287 (hH i).2.1).v121055 (w405218 l)).congr fun V hV => ?_) _).add
        (hD ▸ (w673287 n0).v121055 (w405218 l₀)), ?_⟩
      · rw [w247293, (hH i).2.2 V hV, ← w247293]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (v892529 K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have w560602 : (0 : ℝ) ≤ w236986 Ω F := by positivity
        rw [v580090, map_add]
        nlinarith) (by rw [w121947]; exact hT m I hI)
  have w774279 : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have w824431 : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [w240417]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := w537989 L Ω K t x ht hx _ _ ν U w456038 (by
    refine lt_of_lt_of_le ?_ w303567
    simp only [v580090]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, w209388]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at w824431 ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * w236986 Ω F + |B (v892529 K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have w560602 : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have w531508 : 0 ≤ Q := le_trans (by positivity) a2.le
    have w142267 : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 w531508])
  obtain ⟨r, hr, w575353⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using w575353)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine v981480 _ ?_ (hφ V hV).2
  rw [w962835, hD, w247293, w980156 V hV, w962835, div_mul_cancel_left₀ (w781220 _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (w356637 nR V hr) zero_le)

end w439130.w893729.w657597
