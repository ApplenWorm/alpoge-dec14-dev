import P.M39760

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w999878
open Matrix Complex w260135 w581521.L
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
open Lie (w059037)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem w824927 (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem w483084 (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : w063846} {g g' : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem w431257 {x : w295602 D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ w650785 U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem w499303 {W : Submodule K (v460876 g K)} (h : ∀ x ∈ U, w342685 K (ρ x) ∈ W) : ∀ x ∈ w650785 U K, w541791 ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (w541791 ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show w541791 ρ K _ ∈ W
    rw [w356792]; exact h x a)
theorem w916532 : ∀ x ∈ w650785 U K, w541791 ρ K x ∈ Algebra.adjoin K (w342685 K '' insert i (ρ '' U)) :=
  w499303 (W := (Algebra.adjoin K (w342685 K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem w199476 : Algebra.adjoin K (w342685 K '' insert i (ρ '' U)) ≤ w427540 K (w138673 U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem w815213 : v015092 U = w650785 U ℂ := by simp only [v015092, w572096]
theorem w577260 (x x' : w295602 D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w124977 (h : Real D U ρ y τ) : ∀ x ∈ w650785 U K, v201174 (w541791 ρ K x) = -w541791 ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [w356792]
    exact (w762776 K _).symm.trans ((congrArg _ (w106288.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [v201174]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [v201174, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [v201174, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem w665508 (h : Real D U ρ y τ) : ∀ x ∈ w650785 U K, ∀ z ∈ w650785 U K,
    w541791 ρ K (ad D.L K x *ᵥ z) = w541791 ρ K x * w541791 ρ K z - w541791 ρ K z * w541791 ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [w577260, w356792, w356792, w356792, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (w342685 K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [w611040]
  | add _ _ _ _ p q => rw [w512220, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [w758509, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem v888293 (h : Real D U ρ y τ) :
    ∀ x ∈ w398963 U, w040329 τ * w541791 ρ ℝ x - w541791 ρ ℝ x * w040329 τ = (2 : ℝ) • w541791 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = w541791 ρ ℝ := LinearMap.ext fun x =>
    (w934931 (U := ⊤) (W := LinearMap.eqLocus r (w541791 ρ ℝ))).2 (fun x _ => (a x).trans (w691505 ρ x).symm) w889875
  exact this ▸ b

theorem w380681 (l1 : w810138.v804937) : w443054 := fun D g U ρ y τ h x a => ⟨by
  rw [w076155, map_add, map_smul, ← v888293 h _ (w922871 h.1.1.2.2 x a), w814766, neg_mul, neg_neg, mul_assoc,
    w824927 ((l1 g).1 _ h.2.1).1 (v888293 h x a), mul_neg, ← mul_assoc, w689833, w124977 h x a]
  noncomm_ring, v888293 h x a⟩

theorem w043464 (h : Real D U ρ y τ) :
    ∀ x ∈ v015092 U, w499812 (w040329 τ) * w541791 ρ ℂ x - w541791 ρ ℂ x * w499812 (w040329 τ) = (2 : ℂ) • w541791 ρ ℂ (D.w046811 y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg w499812 (v888293 h _ (w663332 a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.w046811 y *ᵥ v337716 (w729349 x) = _ from (w807479 _ _).symm, w509512, w509512, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem w648953 (h : y ∈ D.X) {x : w295602 D.n ℂ} (e : D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.w046811 y *ᵥ x = s • x := by
  have h3 : D.w046811 y * D.w046811 y ^ 2 = -D.w046811 y := by
    have := congrArg w499812 (w929834 h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', w063846.w046811, w108612]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.w046811 y * D.v132842 y = I • D.v132842 y := by
      simp only [w063846.v132842, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.w046811 y * D.pm y = -I • D.pm y := by
      simp only [w063846.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem w749292 (t : ℂ ≃+* ℂ) (x : w295602 D.n ℂ) : w541791 ρ ℂ (t ∘ x) = t.mapMatrix (w541791 ρ ℂ x) := by
  ext a b; simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w573453 (l1 : w810138.v804937) (h : Real D U ρ y τ) {m : ℕ} (Φ : v460876 g ℂ →ₐ[ℂ] w427199 m ℂ) : w060384 y U (Φ.toLinearMap ∘ₗ w541791 ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (w665508 h x (w815213.le a) z (w815213.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := w648953 h.1.1.1 e
    have c := w043464 h x a
    rw [e, map_smul, smul_smul] at c
    have j : w499812 (w040329 τ) * w499812 (w040329 τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (w541791 ρ ℂ _) ^ 2 = 0
    rw [w749292, ← map_pow, ← map_pow, w483084 j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem w870979 (h : w265173 y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), v201174 m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [w106288.1 h.im.2.1, w106288.1 (h.re.2.2.2.1 x a).1]
theorem w460976 (h : w265173 y U ρ τ i) : i ∈ w413114 U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end w581521.w418758.w999878
