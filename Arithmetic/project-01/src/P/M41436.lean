import P.M43846
set_option autoImplicit false

namespace w675311.C.w063826
open MvPolynomial NumberField IsDedekindDomain w341306.w063834 w675311.w785506

theorem w768951 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : 0 < ∏ w ∈ S, Ideal.absNorm w.asIdeal ∧ 1 ≤ w341306.w063834.v966035 S ∧
    (∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) * |(discr K : ℝ)| ≤ Real.exp (w341306.w063834.v966035 S) := by
  have a : ∀ w ∈ S, Ideal.absNorm w.asIdeal ≠ 0 := fun w _ z => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 z)
  have p := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 a)
  have d : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  rw [w341306.w063834.v966035, ← Real.log_prod fun w m => Nat.cast_ne_zero.2 (a w m), ← Nat.cast_prod]
  refine ⟨p, by linarith [Real.log_nonneg d, Real.log_natCast_nonneg (∏ w ∈ S, Ideal.absNorm w.asIdeal)], ?_⟩
  rw [Real.exp_add, Real.exp_add, Real.exp_log (Nat.cast_pos.2 p), Real.exp_log (one_pos.trans_le d), mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)

theorem v952775 {A P c e L U : ℕ} {Δ κ : ℝ} (d : 0 ≤ Δ) (k : 1 ≤ κ) (h : P * Δ ≤ Real.exp κ) (a : A ≤ c) (l : (L : ℝ) ≤ (2 * (A * P : ℕ) * Δ) ^ e) (u : U ≤ L * c ^ c) :
    (U : ℝ) ≤ Real.exp ((e * (2 * c + 1) + c * c : ℕ) * κ) := by
  have x : ∀ m : ℕ, (m : ℝ) ≤ Real.exp κ ^ m := fun m => by
    rw [← Real.exp_nat_mul]
    nlinarith [Real.add_one_le_exp (m * κ), Nat.cast_nonneg (α := ℝ) m]
  have y : 2 * (A * P : ℕ) * Δ ≤ Real.exp κ ^ (2 * c + 1) := calc
    _ = (2 * A : ℕ) * (P * Δ) := by push_cast; ring
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul ((Nat.cast_le.2 (by omega)).trans (x _)) h (by positivity) (by positivity)
  rw [Real.exp_nat_mul, pow_add, pow_mul', pow_mul (Real.exp κ) c]
  refine (Nat.cast_le.2 u).trans ?_
  push_cast
  exact mul_le_mul (l.trans (by gcongr)) (by gcongr; exact x c) (by positivity) (by positivity)

theorem v655071 {α : Type} {T : Finset α} {g : α → Prop} {r s : α → α → Prop} {B : ℝ} (b : 0 ≤ B) (h : ∀ I, g I → ∃ J ∈ T, g J ∧ r I J)
    (k : ∀ J, g J → ∃ U : Finset α, (U.card : ℝ) ≤ B ∧ ∀ I, g I → r I J → ∃ J' ∈ U, s I J') : ∃ U : Finset α, (U.card : ℝ) ≤ T.card * B ∧ ∀ I, g I → ∃ J ∈ U, s I J := by
  classical
  choose! U u v using k
  refine ⟨(T.filter g).biUnion U, (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_, fun I m => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ B fun J m => u J (Finset.mem_filter.1 m).2).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact Finset.filter_subset _ _
  · obtain ⟨J, p, q, t⟩ := h I m
    exact (v J q I m t).imp fun J' w => ⟨Finset.mem_biUnion.2 ⟨J, Finset.mem_filter.2 ⟨p, q⟩, w.1⟩, w.2⟩

theorem v918387 {α β : Type} [Nonempty α] {p : α → β → Prop} {n : ℕ} (h : {w | ∃ a, p a w}.encard ≤ n) : ∃ U : Finset α, U.card ≤ n ∧ ∀ a w, p a w → ∃ a' ∈ U, p a' w := by
  classical
  have f := Set.finite_of_encard_le_coe h
  choose! c k using fun w (m : ∃ a, p a w) => m
  rw [f.encard_eq_coe_toFinset_card] at h
  exact ⟨f.toFinset.image c, Finset.card_image_le.trans (by exact_mod_cast h), fun a w m => ⟨_, Finset.mem_image_of_mem c (f.mem_toFinset.2 ⟨a, m⟩), k w ⟨a, m⟩⟩⟩

open IntermediateField hiding map
variable {K Ω R R' : Type} [Field K] [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {x : Fin N → R}
theorem w373349 (e : R →ₐ[Ω] R') : e '' {w | ∃ i j, w = x i / x j} = {w | ∃ i j, w = e (x i) / e (x j)} :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨i, j, a⟩, b⟩ => ⟨i, j, by rw [← b, a, map_div₀]⟩, fun ⟨i, j, a⟩ => ⟨_, ⟨i, j, rfl⟩, by rw [a, map_div₀]⟩⟩
theorem v481252 {P : Ideal (MvPolynomial (Fin N) Ω)} (e : R ≃ₐ[Ω] R') (h : w199692 P x) : w199692 P fun i => (e : R →ₐ[Ω] R') (x i) :=
  ⟨fun f m q => (h.1 f m q).trans (by rw [← comp_aeval_apply]; exact (map_eq_zero _).symm), by
    rw [← w373349, ← adjoin_map, h.2]
    exact top_unique fun w _ => ⟨e.symm w, trivial, e.apply_symm_apply w⟩⟩

variable [Algebra K Ω] [Algebra K R] [IsScalarTower K Ω R] {I : Ideal (MvPolynomial (Fin N) K)} (h : w199692 (I.map (map (algebraMap K Ω))) x)
include h
theorem w281695 [CharZero K] [IsAlgClosure K Ω] {r : R} (a : IsAlgebraic K r) (f : ∃ (e : ℕ) (A B : MvPolynomial (Fin N) K), A.IsHomogeneous e ∧ B.IsHomogeneous e ∧ aeval x B ≠ 0 ∧
    aeval x A = aeval x B * r) : r ∈ Set.range (algebraMap K R) := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨e, A, B, p, q, s, t⟩ := f
  obtain ⟨c, rfl⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible (a.tower_top Ω).isIntegral))
  have k : ∀ c', map (algebraMap K Ω) A - C c' * map (algebraMap K Ω) B ∈ I.map (map (algebraMap K Ω)) ↔ c' = c := fun c' => by
    rw [h.1 _ e ((p.map _).sub ((q.map _).C_mul c')), map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, t, mul_comm, ← sub_mul, mul_eq_zero_iff_right s,
      sub_eq_zero, (algebraMap Ω R).injective.eq_iff, eq_comm]
  obtain ⟨b, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := K) c).2 fun σ => (k _).1 (by
    have u : (map (σ := Fin N) (σ : Ω →+* Ω)).comp (map (algebraMap K Ω)) = map (algebraMap K Ω) :=
      RingHom.ext fun f => (MvPolynomial.map_map _ _ f).trans (congrArg (map · f) (RingHom.ext σ.commutes))
    have := Ideal.mem_map_of_mem (map (σ : Ω →+* Ω)) ((k c).2 rfl)
    rwa [Ideal.map_map, u, map_sub, map_mul, map_C, ← RingHom.comp_apply _ _ A, ← RingHom.comp_apply _ _ B, u] at this))
  exact ⟨b, IsScalarTower.algebraMap_apply K Ω R b⟩

theorem v105279 (cm : (I.map (map (algebraMap K Ω))).comap (map (algebraMap K Ω)) = I)
    (sc : ∀ (f : MvPolynomial (Fin N) K) m, f.IsHomogeneous m → ∀ c : R, aeval (c • x) f = c ^ m * aeval x f) {W : IntermediateField K R}
    (w : W = adjoin K {w | ∃ i j, w = x i / x j}) : ∃ y : Fin N → W, w199692 (I.map (map (algebraMap K K))) y := by
  obtain ⟨u, u0, m⟩ : ∃ u ≠ (0 : R), ∀ i, (u • x) i ∈ W := by
    by_cases z : x = 0
    · exact ⟨1, one_ne_zero, fun i => by simp [z]⟩
    · obtain ⟨l, n⟩ := Function.ne_iff.1 z
      exact ⟨_, inv_ne_zero n, fun i => w ▸ subset_adjoin _ _ ⟨i, l, (div_eq_inv_mul _ _).symm⟩⟩
  refine ⟨fun i => ⟨_, m i⟩, fun f e q => ?_, map_injective W.val ?_⟩
  · rw [show (map (algebraMap K K) : MvPolynomial (Fin N) K →+* _) = .id _ from RingHom.ext map_id, Ideal.map_id, ← cm, Ideal.mem_comap, h.1 _ e (q.map _), aeval_map_algebraMap,
      ← map_eq_zero W.val, comp_aeval_apply]
    exact (mul_eq_zero_iff_left (pow_ne_zero e u0)).symm.trans (Eq.congr_left (sc f e q u).symm)
  · rw [adjoin_map, w373349, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine Eq.trans (congrArg _ (Set.ext fun _ => exists₂_congr fun i j => Eq.congr_right ?_)) w.symm
    exact mul_div_mul_left _ _ u0
end w675311.C.w063826
