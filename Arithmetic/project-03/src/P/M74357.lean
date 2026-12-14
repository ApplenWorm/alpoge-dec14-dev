module
public import P.M19380

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w331952
open MvPolynomial w439130.V.w618655 Matrix

private theorem w669701 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem w602587 : w628571 := by
  intro g M s R hR τ hτ E₀ w636585 a κ μ B w315482 hB w286148
  have hκ : κ ≠ 0 := left_ne_zero_of_mul w315482
  have w047094 : w667951 M τ a ≠ 0 := right_ne_zero_of_mul w315482
  have hQ : ∀ e e' : w246527 g M, ∑ j, ∑ k, B j k *
      (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, w135782⟩ := hR a e e'
    have h := w135782 τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [v049955] at h2
    set r := fun c => aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M τ))
      (R a e e' c) with hr
    have w269974 : ∀ c, aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) fun b =>
        κ * w667951 M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (w935068 g M) => o.elim (w794249 M) fun b => κ * w667951 M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (w794249 M) (w667951 M τ) from
          funext fun o => by cases o <;> simp]
      exact w669701 (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * w970752 {j, k} M τ 0 c with hS
    have hp := w286148 e e'
    simp only [w269974] at hp
    have w354342 : ∑ c, κ ^ 3 * r c * (μ * (κ * w667951 M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * w667951 M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * w970752 {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (w970752 {k} M τ 0 e.1 * w970752 {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have w579418 : κ ^ 3 * (2 ^ g * w667951 M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, w354342, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * w970752 {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * w667951 M τ a ^ 2 *
            (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1 +
              w970752 {k} M τ 0 e.1 * w970752 {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * w667951 M τ a ^ 2 *
          (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1 +
            w970752 {k} M τ 0 e.1 * w970752 {j} M τ 0 e'.1)) =
          2 ^ g * w667951 M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (w970752 {j} M τ 0 e.1 * w970752 {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (w970752 {k} M τ 0 e.1 * w970752 {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have w713276 : κ ^ 3 * (2 ^ g * w667951 M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ w047094))) this
    rw [← mul_assoc] at w579418
    exact (mul_eq_zero.mp w579418).resolve_left w713276
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => w970752 {j} M τ 0 (E₀ i).1 with hA
  have w557112 : IsUnit A.det := isUnit_iff_ne_zero.mpr w636585
  have w701067 : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have w909556 : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A w557112, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ w909556, Matrix.mul_one]
    _ = 0 := by rw [w701067, Matrix.mul_zero, Matrix.zero_mul]

end w439130.w611278.w960669.w331952
