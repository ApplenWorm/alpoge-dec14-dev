import Mathlib
set_option autoImplicit false

noncomputable section
namespace w399838.w424436.w333915
open Polynomial Finset
variable {ι : Type}

theorem v918387 (s : Finset ι) (p : ι → ℂ[X]) {d : ℕ} (h : ∀ i ∈ s, p i ≠ 0 ∧ (p i).natDegree ≤ d) :
    ∃ u ≤ s.card * d, ∀ i ∈ s, (p i).eval (u : ℂ) ≠ 0 := by_contra fun c => prod_ne_zero_iff.2 (fun i hi => (h i hi).1)
  (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ i ∈ s, p i) (f := fun u : Fin (s.card * d + 1) => ((u : ℕ) : ℂ))
    (Nat.cast_injective.comp Fin.val_injective)
    (fun u => by_contra fun e => c ⟨u, Nat.lt_succ_iff.1 u.2, by rwa [eval_prod, ← Ne, prod_ne_zero_iff] at e⟩) (by
      rw [Fintype.card_fin, Nat.lt_succ_iff]
      exact (natDegree_prod_le _ _).trans (sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2)))

theorem v207764 {M : Type} [AddCommGroup M] [Module ℚ M] {r : ℕ} {f : Fin r → M} (hf : Submodule.span ℚ (Set.range f) = ⊤)
    (V : Finset ι) (g : ι → M →ₗ[ℚ] ℂ) (hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤) :
    ∃ u ≤ V.card * r, ∀ v ∈ V, g v (∑ k : Fin r, (u : ℚ) ^ k.1 • f k) ≠ 0 := by
  obtain ⟨u, a, b⟩ := v918387 V (fun v => ∑ k : Fin r, monomial k.1 (g v (f k))) (d := r) fun v w573381 => ⟨fun e => hg v w573381 (by
      rw [eq_top_iff, ← hf, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simpa [coeff_monomial, Fin.val_inj] using congrArg (·.coeff k.1) e),
    natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans k.2.le⟩
  refine ⟨u, a, fun v w573381 e => b v w573381 ?_⟩
  rw [eval_finset_sum, ← e, map_sum]
  exact sum_congr rfl fun k _ => by rw [eval_monomial, map_smul, Rat.smul_def, mul_comm]; push_cast; rfl

def w691908 (Λ : Finset ℂ) (φ : Λ → ℤ) : Prop := ∀ a b c : Λ, (c : ℂ) = a + b → φ c = φ a + φ b

theorem w729700 (Λ : Finset ℂ) (B : ℕ) (hΛ : ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ Λ, σ a ∈ Λ)
    (sep : ∀ a a' : Λ, a ≠ a' → ∃ φ, w691908 Λ φ ∧ (∀ b, |φ b| ≤ B) ∧ φ a ≠ φ a') {M : ℕ} (hM : (2 * B + 1) ^ Λ.card * (B * B) ≤ M) :
    ∃ u ≤ Λ.card * Λ.card * (Λ.card * (M + M) + 1), ∃ χ : ℂ → ℂ, (∀ σ : ℂ ≃+* ℂ, ∀ a ∈ Λ, σ (χ a) = χ (σ a)) ∧ Set.InjOn χ Λ ∧
      ∀ a ∈ Λ, (∃ k : Λ → ℤ, (∀ b, |k b| ≤ M) ∧ χ a = ∏ b : Λ, (u + b : ℂ) ^ k b) ∧ χ a ≠ 0 ∧
        ∀ b ∈ Λ, a + b ∈ Λ → χ (a + b) = χ a * χ b := by
  classical
  let Φ := (Fintype.piFinset fun _ : Λ => Icc (-B : ℤ) B).filter (w691908 Λ)
  have hΦ : ∀ φ, φ ∈ Φ ↔ w691908 Λ φ ∧ ∀ b, |φ b| ≤ B := fun φ => by simp [Φ, abs_le, and_comm]
  let m : Λ → Λ → ℤ := fun a b => ∑ φ ∈ Φ, φ a * φ b
  have m1 : ∀ a b, |m a b| ≤ M := fun a b => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((B * B : ℕ) : ℤ) fun φ h => ?_).trans ?_)
    · rw [abs_mul, Nat.cast_mul]
      exact mul_le_mul (((hΦ φ).1 h).2 a) (((hΦ φ).1 h).2 b) (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le]
      refine (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq ?_)).trans hM
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
      congr 1; omega
  have w066881 : ∀ a a', a ≠ a' → ∃ b, m a b - m a' b ≠ 0 := fun a a' h => by_contra fun c => by
    push Not at c
    obtain ⟨φ, p1, p2, w042049⟩ := sep a a' h
    have : ∑ φ ∈ Φ, (φ a - φ a') ^ 2 = (m a a - m a' a) - (m a a' - m a' a') := by
      simp only [m, ← sum_sub_distrib]; exact sum_congr rfl fun φ _ => by ring
    rw [c, c, sub_zero, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at this
    exact w042049 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (this φ ((hΦ φ).2 ⟨p1, p2⟩))))
  have w894543 : ∀ (σ : ℂ ≃+* ℂ) (e : Λ ≃ Λ), (∀ a, (e a : ℂ) = σ a) → ∀ φ ∈ Φ, φ ∘ e ∈ Φ := fun σ e h φ p => (hΦ _).2
    ⟨fun a b c k => ((hΦ φ).1 p).1 _ _ _ (by rw [h, h, h, k, map_add]), fun b => ((hΦ φ).1 p).2 _⟩
  have k : ∀ (e : Λ → ℕ) (x : ℂ), (∏ t : Λ, (X + C (t : ℂ)) ^ e t).eval x = ∏ t : Λ, (x + t) ^ e t := fun e x => by
    simp only [eval_prod, eval_pow, eval_add, eval_X, eval_C]
  have dg : ∀ e : Λ → ℤ, (∀ t, |e t| ≤ (M + M : ℕ)) → (∏ t : Λ, (X + C (t : ℂ)) ^ (e t).toNat).natDegree ≤ Λ.card * (M + M) := fun e h =>
    (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ (M + M) fun t _ => natDegree_pow_le.trans (by
      rw [natDegree_X_add_C, mul_one]; have := (le_abs_self _).trans (h t); omega)).trans_eq (by simp))
  obtain ⟨u, u1, w780697⟩ := v918387 univ (fun p : Λ × Λ => if p.1 = p.2 then X + C (p.1 : ℂ) else
      ∏ t : Λ, (X + C (t : ℂ)) ^ (m p.1 t - m p.2 t).toNat - ∏ t : Λ, (X + C (t : ℂ)) ^ (-(m p.1 t - m p.2 t)).toNat)
    (d := Λ.card * (M + M) + 1) fun p _ => by
    split_ifs with h
    · exact ⟨X_add_C_ne_zero _, by simp⟩
    have b : ∀ t, |m p.1 t - m p.2 t| ≤ (M + M : ℕ) := fun t => (abs_sub _ _).trans (by push_cast; exact add_le_add (m1 _ _) (m1 _ _))
    refine ⟨fun e => ?_, (natDegree_sub_le _ _).trans ((max_le (dg _ b) (dg _ fun t => (abs_neg _).trans_le (b t))).trans le_self_add)⟩
    obtain ⟨τ, h⟩ := w066881 _ _ h
    have z : ∀ e : Λ → ℕ, ∏ t : Λ, (-(τ : ℂ) + t) ^ e t = 0 ↔ e τ ≠ 0 := fun e => by
      simp only [prod_eq_zero_iff, mem_univ, true_and, pow_eq_zero_iff', neg_add_eq_zero, Subtype.val_inj, exists_eq_left']
    have := congrArg (eval (-(τ : ℂ)) · = 0) (sub_eq_zero.1 e)
    simp only [k, z, eq_iff_iff] at this
    omega
  have x0 : ∀ t : Λ, (u : ℂ) + t ≠ 0 := fun t => by simpa using w780697 (t, t) (mem_univ _)
  have c0 : ∀ e : Λ → ℤ, ∏ t : Λ, ((u : ℂ) + t) ^ e t ≠ 0 := fun e => prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (x0 t)
  refine ⟨u, by simpa using u1, fun a => if h : a ∈ Λ then ∏ t : Λ, ((u : ℂ) + t) ^ m ⟨a, h⟩ t else 0, fun σ a h => ?_,
    fun a (h : a ∈ Λ) a' (h' : a' ∈ Λ) e => by_contra fun n => w780697 (⟨a, h⟩, ⟨a', h'⟩) (mem_univ _) ?_, fun a h => ?_⟩ <;> beta_reduce at *
  · let e : Λ ≃ Λ := σ.toEquiv.subtypeEquiv fun a => ⟨hΛ σ a, fun h => by simpa using hΛ σ.symm _ h⟩
    rw [dif_pos h, dif_pos (hΛ σ a h), map_prod]
    refine Fintype.prod_equiv e _ _ fun t => ?_
    rw [map_zpow₀, map_add, map_natCast]
    exact congrArg (_ ^ ·) (sum_nbij' (· ∘ e) (· ∘ e.symm) (w894543 σ e fun _ => rfl) (w894543 σ.symm e.symm fun _ => rfl)
      (fun φ _ => by ext; simp) (fun φ _ => by ext; simp) fun φ _ => rfl).symm
  · rw [dif_pos h, dif_pos h', ← div_eq_one_iff_eq (c0 _), ← prod_div_distrib] at e
    rw [if_neg fun c => n (congrArg Subtype.val c), eval_sub, k, k, sub_eq_zero, ← div_eq_one_iff_eq (prod_ne_zero_iff.2 fun t _ =>
      pow_ne_zero _ (x0 t)), ← prod_div_distrib, ← e]
    exact prod_congr rfl fun t _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (x0 t), Int.toNat_sub_toNat_neg, zpow_sub₀ (x0 t)]
  · rw [dif_pos h]
    refine ⟨⟨_, m1 _, rfl⟩, c0 _, fun b h' h'' => ?_⟩
    rw [dif_pos h', dif_pos h'', ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => (congrArg (_ ^ ·) ?_).trans (zpow_add₀ (x0 t) _ _)
    exact (sum_congr rfl fun φ p => by rw [((hΦ φ).1 p).1 ⟨a, h⟩ ⟨b, h'⟩ ⟨_, h''⟩ rfl, add_mul]).trans sum_add_distrib

end w399838.w424436.w333915
