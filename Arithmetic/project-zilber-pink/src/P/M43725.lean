import P.M18742
import P.M43507

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField
open w056784.P (v674267 v593690 w448691 w992191 w085725)
variable {g r : ℕ}

lemma w733012 (wt : w930260) (h0 : v019152) (k : w870640) [NumberField k] {x : ℂ} {σ₀ : ℂ ≃+* ℂ} (m : x ∈ k) (m' : σ₀ x ∈ k)
    (ne : σ₀ x ≠ x) {H : ℝ} (h : v674267 x ≤ H) : w654877 k (fun O => ∃ σ, w521768 O σ ∧ σ₀ x = σ x) (3 * H + 1) := by
  have x0 : x ≠ 0 := fun z => ne (by simp [z])
  let z : Bool → k := fun b => cond b (⟨_, m'⟩ - ⟨x, m⟩) (⟨x, m⟩ : k)⁻¹
  have z0 : ∀ b, z b ≠ 0 := by
    rintro (_ | _)
    exacts [inv_ne_zero fun c => x0 (congrArg Subtype.val c), sub_ne_zero.2 fun c => ne (congrArg Subtype.val c)]
  refine ((wt k).1 Bool Finset.univ _ _ _ (fun b _ => (wt k).2.2.1 (z b) 1 (z0 b) one_pos) ?_).mono (fun _ x => x) ?_
  · rintro O - ⟨σ, s1, s2⟩
    by_cases c : x ∈ O
    · have := s1 x (w810138.w557246.w351632 k m) c
      rw [← s2] at this
      exact ⟨true, Finset.mem_univ _, z true, this, (pow_one _).ge⟩
    · have : O.valuation x⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 ((O.valuation_le_one_iff x).not.2 c))
      exact ⟨false, Finset.mem_univ _, z false, this, (pow_one _).ge⟩
  · have w085608 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
    have a := Height.logHeight₁_sub_le (⟨_, m'⟩ : k) ⟨x, m⟩
    rw [totalWeight_eq_finrank] at a
    have h1 := (div_le_iff₀ w085608).1 ((w992191 h0 k ⟨x, m⟩).symm.trans_le h)
    have h2 := (div_le_iff₀ w085608).1 ((w992191 h0 k ⟨_, m'⟩).symm.trans_le ((w085725 h0 σ₀ x).trans_le h))
    simp only [Fintype.sum_bool, Nat.cast_one, div_one, z, cond_true, cond_false, Height.logHeight₁_inv]
    rw [← add_div, div_le_iff₀ w085608]
    nlinarith [Real.log_two_lt_d9]

lemma w831879 (h0 : v019152) {κ κ' : Type} {x : κ → ℂ} {d R : ℕ} {t : ℝ} (α : κ' → κ →₀ ℕ) (h : v593690 x d) (h' : w448691 x t) (t0 : 0 ≤ t)
    (hα : ∀ i, (α i).degree ≤ R) : v593690 (v454453 α x) d ∧ w448691 (v454453 α x) (R * t) := by
  obtain ⟨k, _, a, b⟩ := h
  refine ⟨⟨k, inferInstance, a, fun i => prod_mem fun j _ => pow_mem (b j) _⟩, fun i => ?_⟩
  have e : v454453 α x i = ((∏ j ∈ (α i).support, (⟨x j, b j⟩ : k) ^ α i j : k) : ℂ) := by simp [v454453, Finsupp.prod]
  rw [e, w992191 h0]
  refine (div_le_div_of_nonneg_right (Height.logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (g := fun j => (α i j : ℝ) * t) fun j _ => ?_).trans ?_
  · rw [Height.logHeight₁_pow, mul_div_assoc, ← w992191 h0]
    exact mul_le_mul_of_nonneg_left (h' j) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.degree_apply _).symm.trans_le (hα i)) t0

lemma w782959 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {x y : w247873 g r M → ℂ} (h : w478944 x y) :
    w022064 (v454453 D.α y) = w022064 (v454453 D.α x) := by
  obtain ⟨s, s0, rfl⟩ := h
  have e : ∀ i, v454453 D.α (s • x) i = s ^ (D.α i).degree * v454453 D.α x i := fun i => by
    simp only [v454453, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ext i
  rw [w022064, w022064, e, e, (D.hom i.1 i.2).1, mul_div_mul_left _ _ (pow_ne_zero _ s0)]

lemma w006725 {h H W : ℝ} {U Q c δ d : ℕ} (H0 : 0 ≤ H) (w492572 : 0 ≤ W) (w087246 : U + 2 * U * (5 + ((U ^ 3 + U) * W + 1)) + 2 ≤ Q)
    (w105579 : δ ≤ Q * d) (w358612 : 2 * c + 2 + 1 ≤ Q) (e : U * δ + h + 2 ≤ (U + 2 * |(U : ℝ)| *
      (|Real.log 4 + Real.log (1 : ℕ) + H| + (3 * H + 1) + (U ^ 3 + U) * W + 1) + 2) * (δ : ℝ) ^ (2 * c + 2)) :
    h ≤ (Q * (d + H + 2)) ^ Q := by
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have w413276 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have w285968 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rw [Nat.cast_one, Real.log_one, add_zero, abs_of_nonneg u0, abs_of_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) H0),
    add_assoc _ _ (1 : ℝ)] at e
  have w752523 : 0 ≤ ((U : ℝ) ^ 3 + U) * W + 1 := by positivity
  generalize ((U : ℝ) ^ 3 + U) * W + 1 = Z at *
  have a1 : U + 2 * U * (Real.log 4 + H + (3 * H + 1) + Z) + 2 ≤ Q * (d + H + 2) := by
    have w747348 := mul_le_mul_of_nonneg_right w087246 (show 0 ≤ d + H + 2 by positivity)
    have w583709 := mul_nonneg (show 0 ≤ U + 2 * U * Z + 2 by positivity) (show 0 ≤ d + H + 1 by positivity)
    have w462446 := mul_le_mul_of_nonneg_left (show Real.log 4 + H + (3 * H + 1) ≤ 5 * (d + H + 2) by linarith) u0
    linarith
  have a2 : (δ : ℝ) ≤ Q * (d + H + 2) := (show (δ : ℝ) ≤ Q * d by exact_mod_cast w105579).trans (by gcongr; linarith)
  have a3 := e.trans (mul_le_mul a1 (pow_le_pow_left₀ (Nat.cast_nonneg _) a2 _) (by positivity) (by positivity))
  rw [← pow_succ'] at a3
  have := a3.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w413276 (by linarith)) w358612)
  linarith [mul_nonneg u0 (Nat.cast_nonneg δ)]
end w228282.w642562
