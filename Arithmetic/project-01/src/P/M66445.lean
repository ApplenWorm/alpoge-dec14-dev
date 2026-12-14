import P.M93984

set_option autoImplicit false

open MvPolynomial

namespace w675311.B

theorem w426927 : w639336 → w539223 → w891814 := by
  rintro o w281353 k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J J' _ _ u u' θ ϑ ν e G H G' P P₂ t M
    h1 hs w942729 sf
  have eq : ∀ (φ : A →ₐ[k] ℂ) (j : ℕ) (v : Fin j → Fin p → ℂ), ‖w737743 ϑ δ G' P₂ φ v‖ = ‖w737743 ϑ δ G' P φ v‖ := fun φ j v => by
    obtain ⟨B₀, c₀, w971503, hs'⟩ := o.w945307 k E p m A τ δ₀ δ y hb hr hδ
    have w669257 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨Φ, sh, e0, -⟩ := hs' φ _ w669257 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
      Metric.mem_ball_self (by positivity)
    generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
    clear w669257
    generalize (fun i => φ (τ i)) = w at e0 mem
    subst e0
    have w107538 := (o.w378954 k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
    have c2 := (o.w038961 p k A J J' U Φ sh.1 sh.2.1).2
    have w207706 := ((o.w038961 p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' hs.top).2.2
    have w070244 : ∀ P, v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => w689945.w910061 (Φ w : A →+* ℂ) P) w v =
        w737743 ϑ δ G' P (Φ w) v := fun P => congrArg _ (_root_.funext fun i => w207706 p δ (v i) w (v i) fun x => w107538 x _)
    rw [← w070244, ← w070244]
    refine w942729 p U _ _ _ (c2 _ _ G' P h1.base h1.top h1.patch) _ _ (c2 _ _ G' P₂ hs.base hs.top hs.patch)
      (fun y _ K _ ψ x on β β' a b z w317680 => ?_) w mem j v
    have g := ((o.gen N' A J' G').2.2.2 ℂ (Φ y : A →+* ℂ)).1
    have s := ((o.sat N' A (gen G')).2.2.2.2.2.2 ℂ (Φ y : A →+* ℂ)).2.1 K ψ x
    rw [g] at on w317680
    rw [s.2 (s.1.1 on)] at w317680
    have := sf K _ x (s.1.1 on) β β' (by simpa only [w689945.w910061, eval₂_map] using a) (by simpa only [w689945.w910061, eval₂_map] using b) z w317680
    simpa only [w689945.v489398, w689945.w910061, pderiv_map, ← map_mul, ← map_sub, eval₂_map] using this
  obtain ⟨u₁, h⟩ := w281353 N n d u u' J e
  obtain ⟨B, h⟩ := h k E p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' θ ϑ ν H G' P₂ hs
  simp only [eq] at h
  let z : Option (Option (Fin p) × Σ j, (H j).support) → A := fun o =>
    o.elim 1 fun w => w.1.elim ((H w.2.1).coeff w.2.2) fun i => ∑ c, M i c * δ c ((H w.2.1).coeff w.2.2)
  let ε := Fintype.equivFin (Option (Option (Fin p) × Σ j, (H j).support))
  refine ⟨_, fun β => z (ε.symm β) ^ (u₁ + 1), fun C hC β => pow_mem ?_ _, B ^ 2, fun φ j I => ?_⟩
  · obtain _ | ⟨_ | i, b, α⟩ := ε.symm β
    exacts [C.one_mem, (hC b α).1, (hC b α).2 i]
  obtain ⟨o, ho⟩ := Finite.exists_max fun o => ‖φ (z o)‖
  have r1 : 1 ≤ ‖φ (z o)‖ := le_trans (le_of_eq (by rw [show z none = 1 from rfl, map_one, norm_one])) (ho none)
  have := h φ t j (fun i c => φ (M (I i) c)) _ _ r1 (zero_lt_one.trans_le r1) fun b α => by
    by_cases w : α ∈ (H b).support
    · refine ⟨ho (some (none, ⟨b, α, w⟩)), fun i => le_trans (le_of_eq (congrArg _ ?_)) (ho (some (some (I i), ⟨b, α, w⟩)))⟩
      exact (Finset.sum_congr rfl fun c _ => (map_mul φ _ _).symm).trans (map_sum φ _ _).symm
    · simp only [notMem_support_iff.1 w, map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
      exact ⟨norm_nonneg _, fun _ => norm_nonneg _⟩
  have le := Finset.single_le_sum (f := fun β => ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (ε o))
  generalize ∑ β, ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2 = T at le ⊢
  rw [Equiv.symm_apply_apply, map_pow, norm_pow] at le
  rw [map_pow, norm_pow, ← pow_mul, mul_left_comm, mul_comm 2, pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) this 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, mul_assoc B, ← pow_succ, mul_pow, mul_assoc (B ^ 2)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le.trans
    (le_mul_of_one_le_left ((sq_nonneg _).trans le) (le_add_of_nonneg_right (sq_nonneg _)))) (sq_nonneg _)) j) (sq_nonneg _)

end w675311.B
