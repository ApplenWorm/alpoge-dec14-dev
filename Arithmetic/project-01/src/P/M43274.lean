import Mathlib

set_option autoImplicit false

noncomputable section

open Metric

namespace w675311.w997912
variable {k A ι : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p : ℕ} (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {y : ι → A}

section
variable {δ φ} {v : Fin p → ℂ} {t : ℕ → A → ℂ} (h0 : ∀ a, t 0 a = φ a) (h1 : ∀ n a, t (n + 1) a * (n + 1) = ∑ i, v i * t n (δ i a))
include h0 h1

theorem w476676 (n : ℕ) : ∀ a b, t n (a + b) = t n a + t n b := by
  induction n with
  | zero => intro a b; rw [h0, h0, h0, map_add]
  | succ n ih =>
    intro a b
    refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
    simp only [add_mul (t _ a), h1, map_add, ih, mul_add (v _), Finset.sum_add_distrib]

theorem w348019 (n : ℕ) (c : k) : t (n + 1) (algebraMap k A c) = 0 := by
  have z : t n 0 = 0 := left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (w476676 h0 h1 n 0 0))
  refine (mul_eq_zero.1 ((h1 n _).trans ?_)).resolve_right (Nat.cast_add_one_ne_zero n)
  simp only [Derivation.map_algebraMap, z, mul_zero, Finset.sum_const_zero]

theorem w689460 (n : ℕ) (a b : A) : t n (a * b) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, t q.1 a * t q.2 b := by
  have d : ∀ a, PowerSeries.derivative (R := ℂ) (PowerSeries.mk fun n => t n a) = ∑ i, v i • PowerSeries.mk fun n => t n (δ i a) := fun a =>
    PowerSeries.ext fun n => by simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, h1, map_sum, map_smul, smul_eq_mul]
  have : ∀ a b, t n (a * b) = PowerSeries.coeff n ((PowerSeries.mk fun n => t n a) * PowerSeries.mk fun n => t n b) := by
    induction n with
    | zero => intro a b; simp [h0]
    | succ n ih =>
      intro a b
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, Derivation.leibniz, d, d, h1]
      simp only [Derivation.leibniz, smul_eq_mul, w476676 h0 h1, ih, Finset.mul_sum, mul_smul_comm, map_add, map_sum, map_smul, mul_add,
        Finset.sum_add_distrib]
  simp only [this, PowerSeries.coeff_mul, PowerSeries.coeff_mk]

theorem hom (top : Algebra.adjoin k (Set.range y) = ⊤) (s : ∀ i, Summable fun n => ‖t n (y i)‖) :
    ∃ ψ : A →ₐ[k] ℂ, ∀ a, HasSum (fun n => t n a) (ψ a) := by
  have c : ∀ c, HasSum (fun n => t n (algebraMap k A c)) (algebraMap k ℂ c) := fun c => by
    rw [← φ.commutes, ← h0]
    exact hasSum_single 0 fun n hn => (Nat.exists_eq_succ_of_ne_zero hn).elim fun m e => e ▸ w348019 h0 h1 m c
  have s : ∀ a, Summable fun n => ‖t n a‖ := fun a => by
    induction (top.ge Algebra.mem_top : a ∈ Algebra.adjoin k (Set.range y)) using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact s i
    | algebraMap r => exact (c r).summable.norm
    | add a b _ _ ha hb =>
      simp only [w476676 h0 h1]
      exact (ha.of_norm.add hb.of_norm).norm
    | mul a b _ _ ha hb =>
      simp only [w689460 h0 h1]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => t n a) (g := fun n => t n b) ha hb
  exact ⟨{ toFun := fun a => ∑' n, t n a
           map_one' := by simpa only [map_one] using (c 1).tsum_eq
           map_zero' := by simpa only [map_zero] using (c 0).tsum_eq
           map_add' := fun a b => by
             simp only [w476676 h0 h1]
             exact (s a).of_norm.tsum_add (s b).of_norm
           map_mul' := fun a b => by
             simp only [w689460 h0 h1]
             exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => t n a) (g := fun n => t n b) (s a) (s b)).symm
           commutes' := fun r => (c r).tsum_eq }, fun a => (s a).of_norm.hasSum⟩

theorem v957874 {a : A} {j : Fin p} (h : ∀ i, δ i a = if i = j then 1 else 0) : HasSum (fun n => t n a) (φ a + v j) := by
  have e : t 1 a = v j := by simpa [h, h0, apply_ite φ] using h1 0 a
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (f := fun n => t n a) (s := Finset.range 2) fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt Finset.mem_range.2 hn))
    refine (mul_eq_zero.1 ((h1 (m + 1) _).trans (Finset.sum_eq_zero fun i _ => ?_))).resolve_right (Nat.cast_add_one_ne_zero _)
    have := w348019 h0 h1 m (if i = j then 1 else 0)
    rw [apply_ite (algebraMap k A), map_one, map_zero] at this
    rw [h, this, mul_zero]
  rwa [Finset.sum_range_succ, Finset.sum_range_one, h0, e] at this
end

def M : (n : ℕ) → A → ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin p → ℂ) ℂ
  | 0, a => ContinuousMultilinearMap.constOfIsEmpty ℂ _ (φ a)
  | n + 1, a => ((n : ℂ) + 1)⁻¹ • ∑ i, ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin (n + 1) => Fin p → ℂ)
      ((ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ).smulRight (M n (δ i a)))

theorem w660966 (v : Fin p → ℂ) (n : ℕ) (a : A) : M δ φ (n + 1) a (fun _ => v) * (n + 1) = ∑ i, v i * M δ φ n (δ i a) fun _ => v := by
  rw [M, smul_apply, sum_apply, smul_eq_mul, mul_comm,
    mul_inv_cancel_left₀ (Nat.cast_add_one_ne_zero n)]
  rfl

theorem w945267 (n : ℕ) (a : A) : (n + 1) * ‖M δ φ (n + 1) a‖ ≤ ∑ i, ‖M δ φ n (δ i a)‖ := by
  rw [M, norm_smul, norm_inv, ← Nat.cast_succ, ← Nat.cast_succ, Complex.norm_natCast, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.uncurryLeft_norm, ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (norm_le_pi_norm x i).trans_eq (one_mul _).symm)

variable {δ φ} {c : ℕ} {B R : ℝ} {S : ℕ → ℝ → A → Prop} (d : ∀ j e b a, S e b a → S (e + c) (b * (B * e)) (δ j a))
  (l : ∀ e b a, S e b a → ‖φ a‖ ≤ b * R ^ e)
include d l

theorem w596958 (n : ℕ) : ∀ e b a, S e b a → n.factorial * ‖M δ φ n a‖ ≤ b * (∏ j ∈ Finset.range n, p * (B * (e + j * c : ℕ))) * R ^ (e + n * c) := by
  induction n with
  | zero => intro e b a h; simpa [M] using l e b a h
  | succ n ih =>
    intro e b a h
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (n.factorial : ℝ), mul_assoc, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (w945267 δ φ n a) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => ih _ _ _ (d j e b a h)).trans_eq ?_
    rw [Finset.prod_range_succ', Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [add_one_mul, add_assoc, add_comm c, zero_mul, add_zero]
    ring

theorem w883590 (w858269 : 0 ≤ B) (r : 1 ≤ R) {x : A} (s : S 1 1 x) (n : ℕ) :
    ‖M δ φ (n + 1) x‖ * (4 * (p * B * (c + 1) + 1) * R ^ (c + 1))⁻¹ ^ (n + 1) ≤ 1 / 2 / 2 / 2 ^ n := by
  have w669257 := one_pos.trans_le r
  have a : ∏ j ∈ Finset.range (n + 1), p * (B * (1 + j * c : ℕ)) ≤ (n + 1).factorial * (p * B * (c + 1) + 1) ^ (n + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    push_cast
    have : 0 ≤ (p : ℝ) * B * (j + c) + j + 1 := by positivity
    linarith
  have e := (w596958 d l (n + 1) 1 1 _ s).trans (mul_le_mul_of_nonneg_right ((one_mul _).trans_le a) (by positivity))
  rw [mul_assoc] at e
  have K0 : 0 < p * B * (c + 1) + 1 := by positivity
  generalize p * B * (c + 1) + 1 = K at e K0 ⊢
  refine (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left e (by positivity)) (by positivity)).trans ?_
  have : K ^ (n + 1) * R ^ (1 + (n + 1) * c) * (4 * K * R ^ (c + 1))⁻¹ ^ (n + 1) = 1 / 2 / 2 / (4 * R) ^ n := by
    rw [inv_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
    field_simp
    ring
  rw [this]
  gcongr
  linarith

omit l in
theorem v044035 (w971503 : 0 ≤ B) (s : ∀ i, S 1 1 (y i)) (w161593 : ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∀ e b a, S e b a → ‖φ a‖ ≤ b * R ^ e)
    (top : Algebra.adjoin k (Set.range y) = ⊤) {τ : Fin p → A}
    (hτ : ∀ i j, δ i (τ j) = if i = j then 1 else 0) : ∃ (B : ℝ) (c : ℕ), 1 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
      ∃ Φ : (Fin p → ℂ) → A →ₐ[k] ℂ, (∀ a, AnalyticOnNhd ℂ (fun v => Φ v a) (ball 0 (B * R ^ c)⁻¹)) ∧ Φ 0 = φ ∧
        ∀ v ∈ ball (0 : Fin p → ℂ) (B * R ^ c)⁻¹, (∀ j, Φ v (τ j) = φ (τ j) + v j) ∧ ∀ i, ‖Φ v (y i) - φ (y i)‖ ≤ 1 / 2 := by
  have K0 : 0 ≤ p * B * (c + 1) := by positivity
  refine ⟨4 * (p * B * (c + 1) + 1), c + 1, by linarith, fun φ R r l => ?_⟩
  have e := fun i => w883590 d (w161593 φ R r l) w971503 r (s i)
  have w669257 := one_pos.trans_le r
  have w873201 : 0 < (4 * (p * B * (c + 1) + 1) * R ^ (c + 1))⁻¹ := by positivity
  generalize (4 * (p * B * (c + 1) + 1) * R ^ (c + 1))⁻¹ = ρ at e w873201 ⊢
  have g := hasSum_geometric_two' (1 / 2)
  have e' : ∀ v ∈ ball (0 : Fin p → ℂ) ρ, ∀ i n, ‖M δ φ (n + 1) (y i) fun _ => v‖ ≤ 1 / 2 / 2 / 2 ^ n := fun v m i n =>
    (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le _ ((pi_norm_const_le v).trans (mem_ball_zero_iff.1 m).le)).trans (e i n)
  have : Nonempty (A →ₐ[k] ℂ) := ⟨φ⟩
  choose! Φ hΦ using fun v (m : v ∈ ball (0 : Fin p → ℂ) ρ) => hom (φ := φ) (t := fun n a => M δ φ n a fun _ => v) (fun _ => rfl) (w660966 δ φ v) top
    fun i => (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun _ => norm_nonneg _) (e' v m i) g.summable)
  refine ⟨Φ, fun a => ?_, AlgHom.ext fun a => (hΦ 0 (mem_ball_self w873201) a).unique (hasSum_single 0 fun n hn => ?_), fun v m =>
    ⟨fun j => (hΦ v m _).unique (v957874 (t := fun n a => M δ φ n a fun _ => v) (fun _ => rfl) (w660966 δ φ v) fun i => hτ i j), fun i => ?_⟩⟩
  · induction (top.ge Algebra.mem_top : a ∈ Algebra.adjoin k (Set.range y)) using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      let P : FormalMultilinearSeries ℂ (Fin p → ℂ) ℂ := fun n => M δ φ n (y i)
      have w570589 := P.le_radius_of_summable_norm (r := ⟨ρ, w873201.le⟩) ((summable_nat_add_iff 1).1
        (.of_nonneg_of_le (fun _ => by positivity) (e i) g.summable))
      exact (P.analyticOnNhd.mono fun v m => lt_of_lt_of_le (edist_lt_coe.2 m) w570589).congr isOpen_ball fun v m => (hΦ v m _).tsum_eq
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact analyticOnNhd_const
    | add a b _ _ ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul a b _ _ ha hb =>
      simp only [map_mul]
      exact ha.mul hb
  · exact ContinuousMultilinearMap.map_coord_zero _ ⟨0, Nat.pos_of_ne_zero hn⟩ rfl
  · have := ((hasSum_nat_add_iff' 1).2 (hΦ v m (y i))).norm_le_of_bounded g (e' v m i)
    rwa [Finset.sum_range_one] at this

end w675311.w997912
