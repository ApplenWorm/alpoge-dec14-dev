import P.M02252
import P.M93332
set_option autoImplicit false
noncomputable section
namespace w056784.H
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval eval X)
open w299695 (w524132 E w731930)
open w228282.w642562 (w740649 w892880 w693447)
open w228282.w642562.w231710

theorem w840090 {μ κ : Type} [Fintype μ] [Fintype κ] (a : μ → ℂ) (x : κ → ℂ) (s : ℂ) {F : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ}
    (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) :
    aeval (Sum.elim a (s • x)) F = s ^ k * aeval (Sum.elim a x) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] at this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w499261 {σ : Type} {P : MvPolynomial σ ℤ} {N : ℕ} (h : w250134.w418758 P N (2 ^ N)) :
    w558988 N (MvPolynomial.map (Int.castRingHom ℚ) P) := ⟨2 ^ N * P, by rw [map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
  rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)⟩

theorem w860289 (w743280 : w008834) {g r M : ℕ} {𝔲 : w228282.Sub r} (D : v974137 g r M 𝔲) {R : ℕ} (hR : w524132 R) (hD : w323743 D R) {μ : ℕ}
    (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)) (c₀ : w570889 r → w529675 g M) (w228200 : w294455 R 𝒢) :
    ∃ e : Fin D.n → w570889 r → ℤ, (∀ i, w728383 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ v996760 (w982834 g r) D.θ 𝒢 a, (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : w300491 (g + r)) (S : w300491 r),
      Δ.IsSymm → v918804 Δ = 0 → S.IsSymm → w740649 𝔲 (v996760 (w982834 g r) D.θ 𝒢 a) T →
      (∀ f : MvPolynomial (Fin μ ⊕ w247873 g r M ⊕ Fin D.n) ℤ, w250134.w418758 f (w731930 2 R) (2 ^ w731930 2 R) →
        aeval (Sum.elim a (w902116 c₀ e T)) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (w902116 c₀ e (w754461 T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → w570889 r → ℤ), (∀ χ, w728383 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 c₀ e' (w754461 T Δ S s) j = w902116 c₀ e' T j := by
  classical
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => h0.elim i, fun a T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → w570889 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  have dg : ∀ i, ∑ k, D.α i k ≤ R := fun i => Finsupp.degree_eq_sum (D.α i) ▸ hD.2.2.1 i
  have w595790 : ∀ i o, b i o ≤ R := fun i o => le_trans (by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (dg i)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => ⟨?_, fun o => by have := w595790 i o; have := w595790 i₀ o; beta_reduce; omega⟩,
    fun a T hT w713276 Δ S h1 h2 h3 hN h𝒢 Y e' w681963 j => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [w485238, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := w329186 (M := M) hT.1 h1 h2 h3
  have w309973 : ∀ p : w247873 g r M, Differentiable ℂ fun s => w228282.co M (w754461 T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (w915305 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have w422123 : ∀ (T : w300491 (g + r)) i, D.θ T i = ∏ k, w228282.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have w129337 : ∀ F ∈ 𝒢, ∀ s, aeval (Sum.elim a (D.θ (w754461 T Δ S s))) F = 0 := by
    intro F hF
    obtain ⟨p2, k, p1⟩ := w228200 F hF
    let G : Fin μ ⊕ Fin D.n → MvPolynomial (Fin μ ⊕ w247873 g r M ⊕ Fin D.n) ℤ :=
      Sum.elim (fun i => X (.inl i)) fun i => (∏ k, X (.inr (.inl k)) ^ D.α i k) * X (.inr (.inr i))
    have key : ∀ T : w300491 (g + r), (∀ o, w228282.co M T (o, c₀ o) ≠ 0) →
        (aeval (Sum.elim a (w902116 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (MvPolynomial.bind₁ G F) = 0 ↔
          aeval (Sum.elim a (D.θ T)) F = 0) := by
      intro T w713276
      have n1 : ∀ i, ∏ o, w228282.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (w713276 o)
      have a1 : (fun i => aeval (Sum.elim a (w902116 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (G i)) =
          Sum.elim a ((∏ o, w228282.co M T (o, c₀ o) ^ b i₀ o)⁻¹ • D.θ T) := by
        funext i
        rcases i with i | i
        · exact MvPolynomial.aeval_X _ _
        have w570428 : ∏ k : w247873 g r M, w228282.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, w228282.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (w228282.co M T (o, c₀ o))
        simp only [G, Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, w902116, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (w713276 _), zpow_natCast, Finset.prod_div_distrib, w422123, w570428]
        rw [div_mul_div_cancel₀ (n1 i), div_eq_inv_mul]
      rw [MvPolynomial.aeval_bind₁, a1, w840090 _ _ _ p1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero (n1 i₀)))]
    have sz : w250134.w418758 (MvPolynomial.bind₁ G F) (w731930 2 R) (2 ^ w731930 2 R) := fun t ρ r1 r2 => by
      rw [MvPolynomial.aeval_bind₁]
      refine (p2 _ (ρ ^ (R + 1)) (one_le_pow₀ r1) ?_).trans ?_
      · rintro (i | i)
        · simp only [G, Sum.elim_inl, MvPolynomial.aeval_X]
          exact (r2 _).trans (le_self_pow₀ r1 (Nat.succ_ne_zero _))
        · simp only [G, Sum.elim_inr, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have w575353 := zero_le_one.trans r1
          rw [pow_succ]
          refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ r1 (dg i))) (r2 _) (norm_nonneg _) (pow_nonneg w575353 _)
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (r2 _) _
      · rw [← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ one_le_two (w299695.w765902 2 R)) (pow_le_pow_right₀ r1
          (((w299695.Le.v570375 le_rfl).add (w299695.Le.v952775 (j := 0))).mul (w299695.Le.v570375 le_rfl) hR))
          (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
    have a2 : AnalyticOnNhd ℂ (fun s => aeval (Sum.elim a (D.θ (w754461 T Δ S s))) F) Set.univ := fun s _ => by
      simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ F]
      refine AnalyticAt.aeval_mvPolynomial ?_ _
      rintro (i | i)
      · exact analyticAt_const
      · simp only [w422123, Sum.elim_inr]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((w309973 k).analyticAt s).fun_pow _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ sz ((key T w713276).2 (hT.2 F hF)), eventually_all.2 fun o =>
      (w309973 (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [w486723]; exact w713276 o)] with s s1 s2
    exact (key _ s2).1 s1
  have w499379 : w750543 (w536605 (w754461 T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [w536605, w754461, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (w754461 T Δ S) ⟨w499379, fun t _ => (ac t).1⟩ (w486723 _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => w129337 f hf t⟩)
    fun j => (w490455 fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (v394629 g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [w536605, w754461, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((w743280 g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, w561709 D.symm hT.1 a1 c₀ w681963]

theorem w987158 (w743280 : w008834) : w238945 := fun _ _ _ _ D _ hR hD _ 𝒢 c₀ h => (w860289 w743280 D hR hD 𝒢 c₀ h).imp fun _ x =>
  ⟨x.1, fun a T hT n Δ S h1 h2 h3 hN H => x.2 a T hT n Δ S h1 h2 h3 hN fun f s z =>
    (H _ ⟨w499261 s, (MvPolynomial.aeval_map_algebraMap ℚ _ f).trans z⟩).mono fun _ y =>
      (MvPolynomial.aeval_map_algebraMap ℚ _ f).symm.trans y⟩

end w056784.H
