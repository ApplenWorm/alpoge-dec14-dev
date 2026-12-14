import P.M73067
import P.M01923
import P.M38075
import P.M62955

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849

theorem v072991 {n : ℕ} {V : w508236 n} (p : w295602 n ℤ → Prop) (h : V ≤ Submodule.span ℚ (w684624 '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → w295602 n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => w684624 (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => w684624 (g l)) := by
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (w684624 '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => w684624 (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, w207706, h.trans f2.ge⟩

open Polynomial in
theorem w727795 : w102403 := fun D => by
  obtain ⟨t₀, h0⟩ := w763171.w421220 D
  obtain ⟨c₁, pj⟩ := w314679 t₀
  obtain ⟨A, -, hA⟩ := v783488.w309628.w747341 (toBilin' (w825663 D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := v024928 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp w237790 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace w237790 := w237790.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp w237790 ⊢
  obtain ⟨l, w, w702372, w247127, w187560, w850106⟩ := pj V y Y h sp
  obtain ⟨m, g, w544947, g1, -, g2⟩ := v072991 (fun a => w684624 a ∈ V ∧ ∀ i, |a i| ≤ Y) (v777704 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← w512847] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w247127)))
  obtain ⟨ν, n1, w570428⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • w684624 w + ∑ l, (ν l : ℚ) • w684624 (g l)) P ≠ 0 := by
    by_contra! z
    have := w746703 _ _ w237790 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : w295602 D.n ℤ, ∑ l, (ν l : ℚ) • w684624 (g l) = w684624 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [w684624, Finset.sum_apply], fun i =>
      (w236842 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (w512847 ▸ Nat.mul_le_mul_right _ w544947))⟩
  have w624511 : w684624 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at w570428
  have e : ∀ (k : ℤ) (u : w295602 D.n ℤ), w684624 (k • u + s) = (k : ℚ) • w684624 u + w684624 s := fun k u => funext fun i => by simp [w684624]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : w729349 (w684624 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • w729349 (w684624 t₀) + w729349 (w684624 s) :=
      funext fun i => by simp [w729349, w684624]
    have w747348 := hA (w729349 (w684624 s)) x
    have w583709 : ‖w729349 (w684624 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, w729349, w684624, Rat.cast_intCast]; exact_mod_cast s2 i
    have w462446 := mul_le_mul_of_nonneg_right (mul_le_mul hK w583709 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have w810668 := h0 x hx
    have w623347 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast w702372 : (1 : ℝ) ≤ l) w810668 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at w747348
    rw [v027078] at w623347
    rw [e', v027078, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (w729349 (w684624 s) ⬝ᵥ w825663 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, w838305⟩ := w932159 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w247127) w624511) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w187560 x hx, smul_zero]
  · refine ⟨_, x, x1, w838305, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (w850106 i) (Int.natCast_nonneg _)

end w581521.w209888.w417231
