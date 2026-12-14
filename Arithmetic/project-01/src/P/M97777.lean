import Mathlib

set_option autoImplicit false

namespace w675311.w686089

theorem v163401 {k E : Type} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) (D : Derivation k E E) (h : ∀ x ∈ A, D x ∈ A) :
    ∃ δ : Derivation k A A, ∀ x : A, (δ x : E) = D x :=
  ⟨{ toFun := fun x => ⟨D x, h _ x.2⟩
     map_add' := fun x x' => Subtype.ext (D.map_add x x')
     map_smul' := fun c x => Subtype.ext (D.map_smul c x)
     map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
     leibniz' := fun x x' => Subtype.ext (D.leibniz x x') }, fun _ => rfl⟩

theorem top {k E ι : Type} [Field k] [Field E] [Algebra k E] {A : Subalgebra k E} {y : ι → A}
    (h : A = Algebra.adjoin k (Set.range fun i => (y i : E))) : Algebra.adjoin k (Set.range y) = ⊤ :=
  Subalgebra.map_injective (f := A.val) Subtype.val_injective (by
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    exact h.symm)

section
variable {k A ι : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {y : ι → A} (t : Algebra.adjoin k (Set.range y) = ⊤)
include t

theorem w609506 (a : A) : ∃ (B : ℝ) (c : ℕ), 0 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ‖φ a‖ ≤ B * R ^ c := by
  induction (t.ge Algebra.mem_top : a ∈ Algebra.adjoin k (Set.range y)) using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨1, 1, zero_le_one, fun φ R _ l => by simpa using l i⟩
  | algebraMap r => exact ⟨_, 0, norm_nonneg (algebraMap k ℂ r), fun φ R _ _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨B, c, w858269, ha⟩ := ha
    obtain ⟨B', c', w572631, hb⟩ := hb
    refine ⟨B + B', c + c', add_nonneg w858269 w572631, fun φ R r l => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((ha φ R r l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r (Nat.le_add_right _ _)) w858269))
      ((hb φ R r l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r (Nat.le_add_left _ _)) w572631)))
  | mul a b _ _ ha hb =>
    obtain ⟨B, c, w858269, ha⟩ := ha
    obtain ⟨B', c', w572631, hb⟩ := hb
    refine ⟨B * B', c + c', mul_nonneg w858269 w572631, fun φ R r l => ?_⟩
    rw [map_mul, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (ha φ R r l) (hb φ R r l) (norm_nonneg _) ((norm_nonneg _).trans (ha φ R r l))

theorem first {κ : Type} [Fintype κ] (a : κ → A) {b : A} (u : IsUnit b) {C : ℝ} (C0 : 0 ≤ C) (B : ℝ) : ∃ (K : ℝ) (c : ℕ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
    1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∀ (j : ℕ) (x z : ℝ), z ≤ B → x ^ 2 * ‖φ b‖ ^ (2 * j) ≤ (C * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * z → x ≤ (K * R ^ c) ^ (j + 1) := by
  obtain ⟨b', e⟩ := u.exists_right_inv
  choose D c w109557 h using fun β => w609506 t (a β * b')
  have S0 : 0 ≤ C * ∑ β, D β ^ 2 := by positivity
  obtain ⟨K, K1, K2, w513889⟩ : ∃ K : ℝ, 1 ≤ K ∧ C * ∑ β, D β ^ 2 ≤ K ∧ B ≤ K :=
    ⟨1 + C * ∑ β, D β ^ 2 + |B|, by linarith [abs_nonneg B], by linarith [abs_nonneg B], by linarith [le_abs_self B]⟩
  refine ⟨K, ∑ β, c β, fun φ R r l j x z w332852 hx => ?_⟩
  have r1 : 1 ≤ R ^ ∑ β, c β := one_le_pow₀ r
  have h1 : ∀ β, ‖φ (a β)‖ * ‖φ b'‖ ≤ D β * R ^ ∑ β, c β := fun β => by
    rw [← norm_mul, ← map_mul]
    exact (h β φ R r l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r
      (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))) (w109557 β))
  generalize R ^ ∑ β, c β = T at r1 h1 ⊢
  have h2 : (C * ∑ β, ‖φ (a β)‖ ^ 2) * ‖φ b'‖ ^ 2 ≤ (K * T) ^ 2 := by
    rw [mul_assoc, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => (mul_pow _ _ _).symm.trans_le
      ((pow_le_pow_left₀ (by positivity) (h1 β) 2).trans_eq (mul_pow _ _ _))) C0).trans ?_
    rw [← Finset.sum_mul, ← mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (K2.trans (by nlinarith)) (by positivity)
  have h3 : z ≤ (K * T) ^ 2 := w332852.trans (w513889.trans ((le_mul_of_one_le_right (by linarith) r1).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le K1 r1) two_ne_zero)))
  have h4 := mul_le_mul_of_nonneg_right hx (pow_nonneg (norm_nonneg (φ b')) (2 * j))
  rw [mul_assoc, ← mul_pow, ← norm_mul, ← map_mul, e, map_one, norm_one, one_pow, mul_one, mul_right_comm, pow_mul, ← mul_pow] at h4
  refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
  rw [← pow_mul, mul_comm (j + 1), pow_mul, pow_succ _ j]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 j) (by positivity))
end

theorem v258391 {κ : Type} [Fintype κ] (a : κ → ℂ) {w x z T C B : ℝ} {t b : ℂ} {j ρ : ℕ} (C0 : 0 ≤ C) (w744651 : 0 ≤ T)
    (h1 : w * ‖t‖ ^ 2 ≤ ρ.factorial * x ^ (2 * ρ)) (h2 : x ^ 2 * ‖b‖ ^ (2 * j) ≤ (C * ∑ β, ‖a β‖ ^ 2) ^ j * z) (h3 : z * T ≤ B) :
    w * T ^ ρ * ‖t * b ^ (j * ρ)‖ ^ 2 ≤ ρ.factorial * (C ^ j * B) ^ ρ * ∑ β : Fin (j * ρ) → κ, ‖∏ i, a (β i)‖ ^ 2 := by
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.sum_pow (fun β => ‖a β‖ ^ 2)]
  have S0 : 0 ≤ ∑ β, ‖a β‖ ^ 2 := by positivity
  generalize ∑ β, ‖a β‖ ^ 2 = S at h2 S0
  have h4 : x ^ 2 * ‖b‖ ^ (2 * j) * T ≤ (C * S) ^ j * B :=
    (mul_le_mul_of_nonneg_right h2 w744651).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left h3 (by positivity)))
  calc w * T ^ ρ * ‖t * b ^ (j * ρ)‖ ^ 2 = w * ‖t‖ ^ 2 * (‖b‖ ^ (2 * j) * T) ^ ρ := by rw [norm_mul, norm_pow]; ring
    _ ≤ ρ.factorial * x ^ (2 * ρ) * (‖b‖ ^ (2 * j) * T) ^ ρ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ρ.factorial * (x ^ 2 * ‖b‖ ^ (2 * j) * T) ^ ρ := by ring
    _ ≤ ρ.factorial * ((C * S) ^ j * B) ^ ρ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 ρ) (by positivity)
    _ = _ := by ring

theorem v440608 {R P ι ι' μ : Type} [CommRing R] [Fintype P] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype μ] [DecidableEq μ]
    (e : μ × ι ≃ ι') (s : R) (f : (ι → P) → R) (v : ι' → P → R) :
    ∑ I : ι' → P, (s * ∏ t, f fun q => I (e (t, q))) * ∏ i, v i (I i) = s * ∏ t, ∑ I : ι → P, f I * ∏ q, v (e (t, q)) (I q) := by
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Fintype.sum_equiv ((e.symm.arrowCongr (Equiv.refl P)).trans (Equiv.curry μ ι P)) _ _ fun I => ?_
  rw [mul_assoc, ← e.prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  rfl

theorem v509008 {E : Type} [Field E] (O : ValuationSubring E) {m : ℕ} (m0 : 0 < m) {s c b : E} {n : ℕ} (hb : O.valuation b = 1) (T : Fin m → E)
    (h : ∀ t, T t * b ^ n ≠ 0 → ∃ a ∈ O, O.valuation (s * c * (T t * b ^ n) ^ m) ≤ O.valuation a ^ m) : c * (s * ∏ t, T t) ∈ O := by
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun t => O.valuation (T t)
  by_cases z : T t = 0
  · rw [Finset.prod_eq_zero (Finset.mem_univ t) z, mul_zero, mul_zero]
    exact O.zero_mem
  obtain ⟨a, ha, l⟩ := h t (mul_ne_zero z (pow_ne_zero _ fun e => by rw [e, map_zero] at hb; exact zero_ne_one hb))
  rw [← O.valuation_le_one_iff] at ha ⊢
  refine le_trans ?_ (l.trans (pow_le_one' ha m))
  rw [← mul_assoc, mul_comm c, map_mul _ (s * c), map_mul _ (s * c), map_pow, map_mul _ (T t), map_pow, hb, one_pow, mul_one, map_prod]
  exact mul_le_mul_right ((Finset.prod_le_pow_card _ _ _ fun i _ => ht i).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])) _

end w675311.w686089
