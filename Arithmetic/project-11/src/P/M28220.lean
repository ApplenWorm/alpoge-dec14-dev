import P.M82765

section

noncomputable section

namespace w403962.w693281

open NumberField

open MvPolynomial

section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def w540198 (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def w574913 (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem w909659 (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (w574913 ι d) (w540198 θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem w739532 (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (w574913 ι d)
      (aeval (w540198 θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (w909659 θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem w635746 (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : v089293 Δ (k + 1) P = C Δ * v089293 Δ k P := by
  unfold v089293
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem w614202 (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (w540198 θ d) (v089293 Δ e P)).coeff n =
      P.coeff (n.weight (w574913 ι d)) *
        Δ ^ (e - (n.weight (w574913 ι d)).degree) *
        (aeval (w540198 θ d)
          (monomial (n.weight (w574913 ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have w220495 (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (w540198 θ d) (monomial m c) =
      C c * aeval (w540198 θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold v089293
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (w574913 ι d))]
  · rw [w220495, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [w220495, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((w739532 θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [w220495, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem w304150 (n : ι × Fin d →₀ ℕ) :
    (n.weight (w574913 ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, w574913]

variable [NumberField F]

private def w896164 (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem w150217 (θ : 𝓞 F) : 1 ≤ w896164 θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem w566528 (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * w540198 θ d l).coeff n : 𝓞 F) : F) ≤ w896164 θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have w220495 (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold w540198 w896164
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => w220495 a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem w983331 (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((w540198 θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ w896164 θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (w896164 θ d)]
    exact w566528 θ ih l n

private theorem w441402 (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (w540198 θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      w896164 θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact w983331 θ ih l b n

private theorem w989453 (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (w795580 : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (w540198 θ d) (v089293 (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (w439130.v023688 Δ + Real.log (w896164 θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (w574913 ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ w896164 θ d := w150217 θ
  have hbound : house (((aeval (w540198 θ d) (v089293 (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) :
      F) ≤ A * D ^ k * w896164 θ d ^ k := by
    rw [w614202, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have w062960 : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans w795580
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((w441402 θ m n).trans (pow_le_pow_right₀ hE w062960))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * w896164 θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * w439130.v023688 Δ + k * Real.log (w896164 θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, w439130.v023688]
    _ ≤ B + k * (w439130.v023688 Δ + Real.log (w896164 θ d)) := by linarith [hB m]

end Substitution

theorem w968937 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w200268 F d θ f Δ co)
    (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ)
    (w795580 : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, w439130.v023688 ((ρ' q).coeff a) ≤ B + w269377 d k * w439130.v896959.w627752 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (v089293 (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL : 1 ≤ w439130.v896959.w627752 F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this, show w439130.v896959.w627752 F = 1 + Real.log |(discr F : ℝ)| from
        rfl]
  have hC : (k * w153122 d + k * d + k * d * w153122 d +
      w153122 d : ℝ) ≤ w269377 d k := by
    unfold w153122 w269377
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (w896164 θ d) ≤ d + d * (w153122 d *
      w439130.v896959.w627752 F) := by
    unfold w896164
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.w231143 (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (w540198 θ d) (v089293 (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', w694965⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have w536135 : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [w694965, h])
    rw [w614202] at w536135
    change n.degree ≤ k
    rw [← w304150]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul w536135)))).trans
      (w795580 q.1)
  · rw [w694965]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc w439130.v023688 (co ((T q.1).coeff n) q.2)
        ≤ B + k * (w439130.v023688 Δ + Real.log (w896164 θ d)) + w153122 d *
            w439130.v896959.w627752 F :=
          by linarith [hT.w430114 ((T q.1).coeff n) q.2,
            w989453 θ Δ (w795580 q.1) (hcoeff q.1) n]
      _ ≤ B + (k * w153122 d + k * d + k * d * w153122 d +
          w153122 d) * w439130.v896959.w627752 F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.w977616 hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + w269377 d k * w439130.v896959.w627752 F := by gcongr
  · change _ = aeval (w540198 θ d) _
    rw [w635746 _ (w795580 i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.w026292, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, w694965, eq_intCast, zsmul_eq_mul, mul_comm]

end w403962.w693281
