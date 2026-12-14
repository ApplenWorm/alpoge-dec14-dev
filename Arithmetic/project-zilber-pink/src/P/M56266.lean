import P.M28939
import P.M07759
import P.M32737
import P.M10502
import P.M75150

set_option autoImplicit false
noncomputable section
namespace w228282.w139439
open Matrix w810138 w228282.w642562 NumberField
variable {g M : ℕ}
def w320304 (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def w886645 (r : ℕ) (𝒯 : Finset (Finset (w529675 g M))) (C : ℕ) : Prop := ∀ T ∈ w982834 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖w228282.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, w228282.co M T (none, c)‖ → (∀ o, ‖w228282.co M T‖ ≤ X * ‖fun c => w228282.co M T (o, c)‖) →
    ∀ i j, |(w833695 T i j).im| ≤ C * Real.log X
def w486344 (r : ℕ) (𝒯 : Finset (Finset (w529675 g M))) (C : ℕ) : Prop := ∀ T ∈ w982834 g r,
  ∀ (P : w247873 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖w228282.co M T c'‖ ≤ Real.exp β * ‖w228282.co M T c‖) → ∀ i j, |(w833695 T i j).im| ≤ C * β
def w899773 (g r M e : ℕ) : Prop := ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ N : ℕ, w117227 (w902915 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end w228282.w139439

namespace w228282.B.v479324
open Matrix Complex w810138 Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (X : v479324)
include X
theorem w470784 {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : w300491 g, v354052 c₀ τ → (∃ i, δ ≤ ‖w814753 M τ i‖) ∧
    (∀ i, ‖w814753 M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, w814753 M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : w300491 g, v354052 c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + w893002 τ))) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ w982834 g r, v354052 c₀ (v918804 T) → ∀ Y, 2 ≤ Y → v724991 𝒯 Y (co M T) →
      ∀ i j, |(w833695 T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, w456038⟩, w475049⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have w597482 : 0 ≤ Y := by linarith
  have hL := w380607 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (w521492 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have w570428 : ‖co M T‖ ≤ Y * C₁ := (w475049 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [w521492 hT.1]; exact d2 c) w597482)
  simp only [w521492 hT.1] at w456038
  have t1 : w893002 (v918804 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact w297706 (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (w456038.trans (mul_le_mul_of_nonneg_left (d3 U hU) w597482)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have w042049 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have w182631 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(w914363 (w833695 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (w914363 (w833695 T) o).im)) * ‖v892529 M (v918804 T) (w340883 T *ᵥ w097175 o)‖ :=
      w606702 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, w742262 hT, norm_mul, w023310, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, w079641⟩ := hl _ hr (w340883 T *ᵥ w097175 o)
    generalize (w914363 (w833695 T) o).im = w at hb ⊢
    have u1 := w297706 (t := Real.pi * w) hδ hC₂ hY (n1.trans ((w475049 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right w079641 (Real.exp_pos _).le) w597482)))
    have w780697 := w297706 (t := -(Real.pi * w) + -(C₂ * (1 + w893002 (v918804 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans w570428)))
    rw [← e₂] at u1
    rw [← e₃] at w780697
    have w991243 : C₂ * (1 + w893002 (v918804 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases v969489 ((X.w894543 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (v201174 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (v201174 i))
    have a3 := abs_le.1 (hI (v201174 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem w301793 {b : ℕ} (G : w056784.w209881 g M b) : w139439.w886645 r (w102747 g M) (w139439.w320304 g b) := by
  have w747348 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.w641148)
  have w702372 := Real.log_nonneg w747348
  have l1 := Real.log_le_self (zero_le_one.trans w747348)
  have hG := G.good
  intro T hT U hU Y hY w456038 w475049 i j
  obtain ⟨γ, h, m1, w066881, -⟩ := (X.w894543 g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.w066881 g r).2.2.1 γ h
  have := X.w470784 (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 w066881 Y hY
    (X.w559596 hG h hT ⟨⟨U, hU, w456038⟩, w475049⟩) i j
  rw [(X.w726765 h e hT).2.2, Matrix.add_apply, add_im, v708981, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg w702372, w139439.w320304]
  push_cast
  gcongr
end w228282.B.v479324

namespace w228282.w139439
open Filter Topology Matrix Complex w810138 w228282.w642562 NumberField w810138.w527224.I
open w810138.w468798 (w541248 sym w074208 w177209 w624951 w273579)
open w810138.w250134 (w377109 v436134 val w059768 v827334 w418758)
open w810138.w527224 (w590911 w488775 w022443 w364621 v132272 w965520 v074912)
open w810138.w527224.R (w809892)
variable {g r M m n : ℕ}
theorem w301793 {𝒯 : Finset (Finset (w529675 g M))} {k : ℕ} (H : w886645 r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : w486344 r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => w228282.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem w567205 (w894543 : w907858) (w747348 : w971503) {𝒯 : Finset (Finset (w529675 g M))} {C : ℕ} (H : w486344 r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ w590911 U) :
    ∀ (I : w611616 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ w982834 g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → w228282.co M T c₀ ≠ 0 → F.v343061 (w228282.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (w247873 g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((w833695 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, w780697⟩, w991243⟩, hμ, u4, w801816⟩ := v022429 hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have w419095 := ((w894543 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, w560602, -⟩ := (w894543 g r).2.1 (v918804 T) h.2 (w340883 T) _ w419095
  generalize v749107 _ _ _ = T' at a1 a2 a3 w560602
  have n : ∀ c, ‖w228282.co M T' c‖ = ‖w228282.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.v343061, mul_div_cancel₀ _ h0,
      (((w747348 g r).1 T h).2.2.2 M c).1, (((w747348 g r).1 T' a1).2.2.2 M c).1, a2, a3, w560602, add_mulVec, dotProduct_add,
      add_div, w994896.w958366, ← mul_assoc, norm_mul, w994896.w023310, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (v821038 c.1 j : ℂ)) ⬝ᵥ (fun j => (v821038 c.1 j : ℂ)) = (((v821038 c.1 ⬝ᵥ v821038 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (w247873 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (w247873 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := v585129 (w419095.map im) (t := μ / Real.pi + t') (w560602 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, w780697⟩ w991243
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, w801816 c' h']) (by
      have w087246 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have w105579 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q w105579
      push_cast at ht w105579
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem w461378 (w258653 : w781981) {q : ℕ} (hq : Fintype.card (w613553 g) = q) : ∀ (T : w300491 (g + r)) (c P : ℝ), w869835 c T → 1 ≤ P → w488775 P (w040329 (v918804 T)) →
    (∀ i j, |(w833695 T i j).im| ≤ P) → w488775 ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (w779923 T) := by
  intro T c P h w047994 h1 h2
  have v : w488775 1 (w340883 T) := h.2.2.1
  have w := w267958 h1 v
  have x : w488775 (1 + Fintype.card (w613553 g) * (P * 1)) (I • v708981 (w340883 T) - v708981 (w040329 (v918804 T) * w340883 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [v708981] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := w267958 (A := _ᵀ) (fun i j => x j i) (w863754 ℂ)
  have y := w267958 (w267958 (A := _ᵀ) (fun i j => w j i) (w863754 ℝ)) v
  have y' := w267958 (w267958 (A := _ᵀ) (fun i j => v j i) (w863754 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left w047994 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans w047994)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans w047994)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : w599178 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(w258653 g r T h.1).2.2.1]
  intro i j
  rw [v602622, w683382, reindex_apply, submatrix_apply]
  generalize (w694113 g r).symm i = a, (w694113 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem w242575 (w079641 : v972529) (w969539 : w645496.w172155) (f2 : w230523.w367924) (c1 : w230523.v739701) (w066881 : w867821) (w894543 : w907858)
    (w021248 : w363719) (w747348 : w971503) {c 𝒯} (w113447 : w767388 g M c 𝒯) (b : w521616 g r M 𝒯) {w853032 w171972 K e q : ℕ}
    (H1 : ∀ (τ : w300491 g) k η, v354052 c τ → w645496.w231743 M k τ → w645496.v489348 M k τ η →
      ∀ i j, |w040329 τ i j| ≤ w853032 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : w486344 r 𝒯 w171972)
    (w678707 : ∀ (T : w300491 (g + r)) (c P : ℝ), w869835 c T → 1 ≤ P → w488775 P (w040329 (v918804 T)) → (∀ i j, |(w833695 T i j).im| ≤ P) → w488775 (K * P) (w779923 T))
    (w891873 : w899773 (g + g) (r + r) M e) (hq : Fintype.card (w247873 (g + g) (r + r) M × w247873 (g + g) (r + r) M) = q) :
    ∀ (I : w611616 g r M m) c₀ T T' (s : Fin m → ℂ) (k : w870640) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      w588642 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (w853032 + w171972 + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, w117227 (w902915 ⊥ (w228578 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : w467740 (g + r), w419489 α ∧ w488775 P (w779923 (v089970 α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (w747348 g r).2 g r M
  intro I c₀ T T' s k _ D η P h w109557 hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have w321856 : ∀ j c, w228282.co M (cond j T' T) c = w228282.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (w983263 h j).2.2 c, F.v343061, ← mul_assoc,
        div_mul_cancel₀ _ w109557, mul_div_cancel₀ _ (w983263 h j).2.1]
  have n0 := fun j => div_ne_zero (w983263 h j).2.1 w109557
  have w926895 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have w465394 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : w247873 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := w230523.w281285 c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, w570428⟩ := w891873 (w228578 T T') k (fun i => a i.1 / a i.2) ⟨((w021248 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, w228282.co M (w228578 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (w321856 false _) (w321856 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [w022064, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (v594145 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, w570428.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (w853032 + w171972 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := w983263 h j
    replace w321856 := w321856 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 w321856 n0
    have nu : ∀ c, w814753 M (v918804 T₀) c = _ := fun c => (((w747348 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (w321856 _)
    obtain ⟨α, a1, a2⟩ := (w894543 g r).2.2.2.2.2.2 c w113447.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, w560602⟩ := w672237 w079641 w066881 w894543 a1 t1
    obtain ⟨w674330, w399631⟩ := (w969539 g γ (v918804 T₀)).2 M c 𝒯 k w113447.base w113447.w441847.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : w642562.w882505 M ∈ k), fun c c' => by
      rw [v455516, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have w747348 := H1 _ k η (a3 ▸ a2.2.1) w674330 (w399631 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have w583709 := H2 T₀ t1 (w228282.co M T₀ · ≠ 0) E w465394 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [w321856 c, w321856 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (w321856 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at w747348
    have : 0 ≤ w853032 * E := by positivity
    have : 0 ≤ w171972 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (w678707 _ c ((w853032 + w171972 + 1) * E) a2 (by linarith) (fun i j => (w747348 i j).trans (by linarith))
      (fun i j => w560602 i j ▸ (w583709 i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem w017323 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : w467740 G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → w217070 32 γ.1 1 :=
  ⟨_, _, inferInstance, (w994896.w687699 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => w994896.w545402.2 (h.trans (map_one _).symm)⟩

theorem w561538 (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (c0 : w468798.v458626) (ci : w468798.w218678) (c2 : w468798.w817818) (p1 : w250134.w047994)
    (w541791 : w250134.w745613) (h3 : w250134.w478572) (re : w527224.w731722) (w228561 : w527224.w682842) (op : w527224.w971083) (w969539 : w645496.w172155) (w120277 : w299695.w329725)
    (f2 : w230523.w367924) (c1 : w230523.v739701) (X₀ : B.v479324) (w021248 : w363719) {R₁ : ℕ} (G : w056784.w209881 g M (w299695.E 95 M))
    (hT : ∀ U, U ∈ w102747 g M ↔ w590911 U) (w535350 : w056784.w344132) (lv : w056784.v080436 6 g M) (w785716 : w056784.w863139 g r M R₁)
    (lc : w899773 (g + g) (r + r) M (w299695.E 41 R₁)) : w293906 g r M (w299695.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨w079641, w066881, w894543, w747348⟩ : v972529 ∧ w867821 ∧ w907858 ∧ w971503 := ⟨X₀.w079641, X₀.w066881, X₀.w894543, X₀.w747348⟩
  have w113447 := G.good
  have b := X₀.w841755 g r M _ _ w113447
  have r1 : R₁ ≤ R₀ := (w299695.w633640 _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (w785716.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (w785716.2.trans r1)
  have w140021 : M ≤ R₀ := (w299695.w633640 _ _).trans (w785716.1.trans r1)
  have w617143 : w299695.E 95 M ≤ R₀ := w785716.1.trans r1
  have w020316 : w299695.E 4 (w299695.E 95 M) ≤ R₀ := ((w299695.w689939 4 w785716.1).trans (w299695.w848451 (by norm_num) _)).trans hb
  have w209388 : w299695.E 41 R₁ ≤ R₀ := (w299695.w848451 (by norm_num) _).trans hb
  have w574720 : w299695.E 9 R₁ ≤ R₀ := (w299695.w848451 (by norm_num) _).trans hb
  have w251368 := w056784.R.w286677 hR hg₀ hr₀ w140021
  have w640571 := w056784.R.w246701 hR hg₀
  have w763863 := (w056784.R.w286677 (hR.E 1) (w056784.R.w502888 hR hg₀ hg₀) (w056784.R.w502888 hR hr₀ hr₀) (w299695.w718892 1 w140021)).trans_eq (w299695.w579519 1 1 R₀)
  have w842954 := w301793 (X₀.w301793 (r := r) G) w113447.base.card
  have lo := w567205 (m := m) w894543 w747348 w842954 hT
  obtain ⟨w171972, w731930⟩ := both (m := m) b hT
  have ar := w242575 (m := m) w079641 w969539 f2 c1 w066881 w894543 w021248 w747348 w113447 b (w120277 g M _ G.pure.1.1) w842954 (w461378 X₀.w258653 rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 w465394 E2 using w535350 g M lv r R₁ w785716
  have w926895 := fun c₀ T h h' f hf => (w465394 c₀ f hf).2 T h h'
  replace w465394 := fun c₀ f hf => (w465394 c₀ f hf).1
  have w678004 : w320304 g (w299695.E 95 M) * 4 ^ g ≤ w299695.E 1 R₀ := w299695.v791119 (k := 0) hR (by
    unfold w320304
    generalize w299695.E 95 M = y at w617143
    repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow) | (apply w299695.Le.v458496; decide))
  generalize w320304 g (w299695.E 95 M) * 4 ^ g = y₁, w299695.E 4 (w299695.E 95 M) = y₂, w299695.E 41 R₁ = e, w299695.E 9 R₁ = y₄,
    Fintype.card (w247873 g r M) = y₅, Fintype.card (w613553 g) = y₆, Fintype.card (w247873 (g + g) (r + r) M) = y₇ at lo ar w465394 w020316 w209388 w574720 w251368 w640571 w763863 w678004
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨w534748, w234689⟩ : ∃ w534748, w534748 = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← w234689] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', w681963, he⟩ := w527224.R.w540805 m 0 w534748
  rw [Nat.ceil_natCast] at w681963
  obtain ⟨w229224, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := w228561 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, w418758 (MvPolynomial.X (none : Option (w247873 g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, w418758 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨w299695.w280880 _ (by omega), fun c₀ f hf =>
        w299695.w172116 (w465394 c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, w111335, hf⟩ := w017323 (w354531 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * w229224 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, w299695.up (w299695.v791119 (k := 2) hR (by rw [hC]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow) | (apply w299695.Le.v458496; decide))),
    w299695.up (w299695.v791119 (k := 2) hR (by rw [hν, w111335, e₁, hC', w681963, w234689, w354531]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow) | (apply w299695.Le.v458496; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D w156992 w512847 => ?_⟩
  clear w617143 w020316 w209388 w574720 w251368 w640571 w763863 w678004 hC hC' w234689 w681963 e₁ w111335 b₁ b₂ w465394 w842954 r1 hg₀ hr₀ w140021 hb hm₀ hn₀
  have w838305 := D.two
  have w097175 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := w018520 D.mod
  have w395471 := w156992.2.2.2.2.1
  obtain ⟨w223984, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self w838305).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : w247873 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (w838305.trans xl) xl
    (pow_mul X _ w229224 ▸ (w097175 (by omega)).trans w512847) _ (w100780 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, w087246, w105579, w358612, w862949, w343697, w330112⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le w838305 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      w242273 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have w972207 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) w838305
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have w622047 := fun Y (h : X ^ (c + 1) ≤ Y) => ((w418758.X 0).mul w105579).mono (w972207.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, w962180⟩ := w305471 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, w624511, w886459, w407511, w215507⟩ := v569708 w079641 w367541 w266215 w030712 c0 ci c2 w066881 w894543 w021248 w747348 b hf w358612 w862949 (v072991 w541791 op D.mod
    (fun φ i => w343697 φ i _ (by simp [w250134.v939105 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := w113447.w441847.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ w223984 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w113447.w441847.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, w395471,
          w642562.w882505, w954241.w118667, sub_eq_zero]
        convert w994896.w158689 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, w570428, -⟩ := w962180 p hp.2 h
      choose U u1 w780697 w991243 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← w926895 _ _ (w983263 w156992 j).1 (w983263 w156992 j).2.1 f hf, (w983263 w156992 j).2.2, ← w395471]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [w250134.w921950 φ a1, ← funext h2, w250134.v767216, MvPolynomial.aeval_rename] at this
        rw [← this, ← w395471, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, w490815, -⟩ := v022429 n1 C0 w570428 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (w490815 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (w490815 _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, w780697 _, w780697 _, hp.1.trans w395471, fun c =>
        ⟨(congrFun (w991243 false) c).symm, (congrFun (w991243 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.w362701 i).symm⟩ (fun h => w087246 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (w622047 Z ((w097175 (by omega)).trans w512847)) ((w473073 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) w156992
  clear R w223984 y2 w926895 E2 hk Eq w343697
  replace w962180 := fun p hp => w962180 _ (w407511 p hp).1.2 (s1.mem p hp).1
  have w525304 : ∀ j (v : w541248 (w354531 g r)), cond j (w210497 true v) (w210497 false v) = w210497 j v := fun j v => j.rec rfl rfl
  have w934057 := fun p hp j => w525304 j _ ▸ w983263 (w407511 p hp).2.2 j
  have w468464 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 w838305
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨w087246, ⟨size p1 (w100780 (w622047 _ le_rfl) _) (le_trans ?_ (w097175 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(w407511 p hp).2.1 ▸ ((w021248 g r g r).1 _ _).1.2 ⟨(w934057 p hp _).1, (w934057 p hp _).1⟩, (w407511 p hp).2.1⟩,
    fun γ => ⟨(w886459 γ).1, (w886459 γ).2.1, fun j => ((b.mem _).1 ((w886459 γ).2.2 j).1).1⟩, fun w => (w624511 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self w838305).le).trans
        ((pow_add _ _ _).ge.trans (w097175 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (w934057 p hp j).1
      (w962180 p hp).1 (w962180 p hp).2.1 (one hR) ((w962180 p hp).2.2 R hR hw).1 (w934057 p hp j).2.1 (w934057 p hp j).2.2 ?_,
    ⟨w171972 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (w731930 I C X t _ _ _ j _ _ (w934057 p hp j).1 (w962180 p hp).1 C0
      (w962180 p hp).2.1 (one hR) ((w962180 p hp).2.2 R hR hw).1 (w934057 p hp j).2.1 (w934057 p hp j).2.2
      (((w962180 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (w886459 γ).2.2 j, fun p hp => ⟨(w407511 p hp).2.2, (w407511 p hp).1.2⟩, w330112⟩, w215507⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self w838305).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self w838305).le).trans ((pow_succ _ _).ge.trans
      (w097175 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, w694113, w033666⟩ := w407511 p hp
    obtain ⟨k, d, w456038, w475049, w303567, w824431⟩ := w221882 p1 h3 D.mod φ hW (e1 ▸ h)
    have w106960 := (pow_one X).ge.trans (w097175 (by omega))
    have w352017 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, w080042⟩ := ar I c₀ _ _ _ k d _ _ w033666 w303567 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ w824431 i) (he X _ _ W w838305 w106960 hW w475049).2
    simp only [w525304] at w080042
    refine ⟨⟨N', w694113 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ w352017 (by omega)))⟩, fun j =>
      (w080042 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ w352017 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end w228282.w139439
