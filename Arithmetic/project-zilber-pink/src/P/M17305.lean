import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w544678
open Filter Topology Metric Function

theorem w581994 {𝕜 ι κ : Type} [Field 𝕜] [Fintype ι] [Fintype κ] (A : (ι → 𝕜) →ₗ[𝕜] κ → 𝕜) (h : Injective A) :
    ∃ I : ι → κ, Injective fun z => A z ∘ I := by
  obtain ⟨κ', a, a1, a2, a3⟩ := exists_linearIndependent' 𝕜 (fun k => (LinearMap.proj k).comp A : κ → Module.Dual 𝕜 (ι → 𝕜))
  have := Fintype.ofInjective a a1
  have i : Injective ((LinearMap.funLeft 𝕜 𝕜 a).comp A) := (injective_iff_map_eq_zero _).2 fun z e => h (by
    rw [map_zero]
    funext k
    exact (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ z))).2 (Set.range_subset_iff.2 fun j => congrFun e j)
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩)))
  have c : Fintype.card ι = Fintype.card κ' := le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective i)
    (by simpa using a3.fintype_card_le_finrank)
  exact ⟨a ∘ Fintype.equivOfCardEq c, fun z z' h => i (funext fun j => by
    simpa using congrFun h ((Fintype.equivOfCardEq c).symm j))⟩

variable {𝕜 E E' F : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem v034485 {f : E → F} {A : E →L[𝕜] F} {s : Set E} {c K : NNReal} (h : ApproximatesLinearOn f A s c) (a : AntilipschitzWith K A)
    (K0 : 0 < K) (l : c ≤ (2 * K)⁻¹) {x y : E} (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ 2 * K * dist (f x) (f y) := by
  have l' : (K : ℝ) * c ≤ 1 / 2 := by
    have : (c : ℝ) ≤ (2 * (K : ℝ))⁻¹ := by exact_mod_cast l
    have k : (0 : ℝ) < K := K0
    exact (mul_le_mul_of_nonneg_left this k.le).trans_eq (by field_simp)
  have b := a.le_mul_dist x y
  have d := norm_sub_le (f x - f y) (f x - f y - A (x - y))
  rw [sub_sub_cancel] at d
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at b
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [mul_le_mul_of_nonneg_left (d.trans (add_le_add le_rfl (h x hx y hy))) K.2, norm_nonneg (x - y),
    mul_le_mul_of_nonneg_right l' (norm_nonneg (x - y)), NNReal.val_eq_coe K]

theorem v076777 {G : E × E' → F} {G' : E × E' →L[𝕜] F} {φ : ℕ → E → E'} {ε : ℕ → NNReal} {r : ℝ} (hr : 0 < r)
    (hG : HasStrictFDerivAt G G' 0) (hε : Tendsto ε atTop (𝓝 0)) (hφ : ∀ n, LipschitzOnWith (ε n) (φ n) (ball 0 r) ∧ ‖φ n 0‖ ≤ ε n)
    {c : NNReal} (hc : 0 < c) {s : Set (E × E')} (hs : s ∈ 𝓝 0) : ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ᶠ n in atTop,
      (∀ z ∈ ball 0 ρ, (z, φ n z) ∈ s) ∧ ApproximatesLinearOn (fun z => G (z, φ n z)) (G'.comp (.inl 𝕜 E E')) (ball 0 ρ) c := by
  obtain ⟨s', s1, s2⟩ := hG.approximates_deriv_on_nhds (.inr (half_pos hc))
  obtain ⟨t, t0, ht⟩ := Metric.mem_nhds_iff.1 (inter_mem hs s1)
  have T : ∀ a b : ℝ, 0 < b → ∀ᶠ n in atTop, a * ε n < b := fun a b h =>
    ((NNReal.tendsto_coe.2 hε).const_mul a).eventually_lt_const (by simpa using h)
  refine ⟨min r t, lt_min hr t0, min_le_left _ _, ?_⟩
  filter_upwards [T (r + 1) t t0, T 1 1 one_pos, T ‖G'‖ (c / 2) (half_pos hc)] with n h1 h2 h3
  have L : ∀ z ∈ ball (0 : E) (min r t), ∀ z' ∈ ball (0 : E) (min r t), ‖φ n z - φ n z'‖ ≤ ε n * ‖z - z'‖ := fun z a z' b => by
    simpa only [dist_eq_norm] using (hφ n).1.dist_le_mul z (ball_subset_ball (min_le_left _ _) a) z' (ball_subset_ball (min_le_left _ _) b)
  have m : ∀ z ∈ ball (0 : E) (min r t), (z, φ n z) ∈ s ∩ s' := fun z a => ht (by
    have b := L z a 0 (mem_ball_self (lt_min hr t0))
    rw [mem_ball_zero_iff, lt_min_iff] at a
    rw [sub_zero] at b
    rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
    exact ⟨a.2, by nlinarith [norm_le_insert' (φ n z) (φ n 0), (hφ n).2, (ε n).coe_nonneg]⟩)
  refine ⟨fun z a => (m z a).1, fun z a z' b => ?_⟩
  have e : G (z, φ n z) - G (z', φ n z') - G'.comp (.inl 𝕜 E E') (z - z') =
      G (z, φ n z) - G (z', φ n z') - G' ((z, φ n z) - (z', φ n z')) + G' (0, φ n z - φ n z') := by
    rw [sub_add, ← map_sub]; simp
  have n1 : ‖(z, φ n z) - (z', φ n z')‖ ≤ ‖z - z'‖ := by
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    exact max_le le_rfl (by nlinarith [L z a z' b, norm_nonneg (z - z')])
  have w570428 := G'.le_opNorm (0, φ n z - φ n z')
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at w570428
  have w074350 := s2 _ (m z a).2 _ (m z' b).2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  push_cast at w074350
  nlinarith [mul_le_mul_of_nonneg_left (L z a z' b) (norm_nonneg G'), mul_le_mul_of_nonneg_right h3.le (norm_nonneg (z - z')),
    mul_le_mul_of_nonneg_left n1 c.coe_nonneg]

theorem w713216 (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
    (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) (G' : (ι → 𝕜) × (ι' → 𝕜) →L[𝕜] κ → 𝕜) (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ)
    (hr : 0 < r) (hG : HasStrictFDerivAt G G' 0) (hi : Injective G') (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ n, LipschitzOnWith (ε n) (φ n) (ball 0 r) ∧ ‖φ n 0‖ ≤ ε n)
    (hR : ∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ ball 0 r, MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) :
    ∃ n n', n ≠ n' ∧ ∃ z ∈ ball 0 r, φ n =ᶠ[𝓝 z] φ n' := by
  obtain ⟨K, K0, hK⟩ := G'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨s, s1, s2⟩ := hG.approximates_deriv_on_nhds (c := (2 * K)⁻¹) (.inr (by positivity))
  obtain ⟨I, hI⟩ := w581994 (G'.comp (.inl 𝕜 _ _)).toLinearMap (hi.comp (Prod.mk_left_injective 0))
  let P : (κ → 𝕜) →L[𝕜] ι → 𝕜 := .pi fun i => .proj (I i)
  have hP := P.hasStrictFDerivAt.comp 0 hG
  obtain ⟨L, w763331, hL⟩ := ((P.comp G').comp (.inl 𝕜 _ _)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hI)
  obtain ⟨fs, w314287⟩ := ((P.comp G').comp (.inl 𝕜 _ _)).exists_nonlinearRightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hI))
  obtain ⟨ρ, w873201, w727999, ev⟩ := v076777 hr hP hε hφ (c := min (2 * L)⁻¹ (fs.nnnorm⁻¹ / 2)) (by positivity) s1
  have t0 : (0 : ℝ) < (fs.nnnorm : ℝ)⁻¹ * ρ / 8 := by positivity
  have T : Tendsto (fun n => P (G (0, φ n 0))) atTop (𝓝 (P (G 0))) := hP.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (squeeze_zero_norm (fun n => (hφ n).2) (NNReal.tendsto_coe.2 hε)))
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (ev.and (T.eventually (ball_mem_nhds _ t0)))
  have w582664 : closedBall (0 : ι → 𝕜) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self w873201)
  have w592866 : ∀ w ∈ ball (P (G 0)) ((fs.nnnorm : ℝ)⁻¹ * ρ / 8), ∀ n ≥ n₀, ∃ z ∈ ball 0 ρ, P (G (z, φ n z)) = w := fun w a n l => by
    obtain ⟨z, w617143, w020316⟩ := (h n l).1.2.surjOn_closedBall_of_nonlinearRightInverse fs (half_pos w873201).le w582664 (a := w) (by
      have b := dist_triangle_right w (P (G (0, φ n 0))) (P (G 0))
      have c : ((min (2 * L)⁻¹ (fs.nnnorm⁻¹ / 2) : NNReal) : ℝ) ≤ (fs.nnnorm : ℝ)⁻¹ / 2 := by exact_mod_cast min_le_right _ _
      have d := (h n l).2
      rw [mem_ball] at a
      rw [mem_closedBall]
      nlinarith)
    exact ⟨z, w582664 w617143, w020316⟩
  choose R w669257 hR using fun k => hR fun o => o.elim k I
  let a := ∏ k, (MvPolynomial.optionEquivLeft 𝕜 ι (R k)).leadingCoeff
  let Ω := ball (P (G 0)) ((fs.nnnorm : ℝ)⁻¹ * ρ / 8) ∩ {w | MvPolynomial.eval w a ≠ 0}
  have w152883 : IsOpen Ω := isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval a) continuous_const)
  have w269892 : Ω.Nonempty := by_contra fun c => Finset.prod_ne_zero_iff.2 (fun k _ => Polynomial.leadingCoeff_ne_zero.2
    ((map_ne_zero_iff _ (MvPolynomial.optionEquivLeft 𝕜 ι).injective).2 (w669257 k))) (MvPolynomial.funext_set (p := a) _
      (fun i => infinite_of_mem_nhds (P (G 0) i) (ball_mem_nhds _ t0)) fun x hx => by_contra fun k =>
        c ⟨x, (ball_pi _ t0).ge hx, by simpa using k⟩)
  obtain ⟨w, w247127, w187560⟩ := (dense_iUnion_interior_of_closed (f := fun o : Option {q : ℕ × ℕ // n₀ ≤ q.1 ∧ q.1 ≠ q.2} => o.elim Ωᶜ fun q =>
    closure ((fun z => P (G (z, φ q.1.1 z))) '' {z ∈ ball 0 ρ | φ q.1.1 z = φ q.1.2 z}))
    (by rintro (_ | q); exacts [w152883.isClosed_compl, isClosed_closure]) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ Ω
      swap
      · exact ⟨none, hw⟩
      choose! z w617143 w020316 using w592866 w hw.1
      obtain ⟨n, l, n', l', ne, e⟩ := (Set.Ici_infinite n₀).exists_ne_map_eq_of_mapsTo (f := fun n => G (z n, φ n (z n)))
        (t := Set.univ.pi fun k => {y | ((MvPolynomial.optionEquivLeft 𝕜 ι (R k)).map (MvPolynomial.eval w)).IsRoot y}) (fun n l k _ => by
          rw [Set.mem_ofPred, Polynomial.IsRoot, ← MvPolynomial.optionEquivLeft_elim_eval, ← hR k n _ (ball_subset_ball w727999 (w617143 n l)),
            ← w020316 n l]
          congr 2
          funext o
          cases o <;> rfl) (Set.Finite.pi fun k => Polynomial.finite_setOfPred_isRoot fun e => hw.2 (by
            rw [map_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ k) ((Polynomial.coeff_map _ _).symm.trans (by rw [e]; rfl))))
      have := v034485 s2 hK K0 le_rfl ((h n l).1.1 _ (w617143 n l)) ((h n' l').1.1 _ (w617143 n' l'))
      rw [e, dist_self, mul_zero, dist_le_zero, Prod.mk.injEq] at this
      exact ⟨some ⟨(n, n'), l, ne⟩, subset_closure ⟨z n, ⟨w617143 n l, this.2.trans (by rw [this.1])⟩, w020316 n l⟩⟩))).inter_open_nonempty Ω w152883 w269892
  obtain ⟨_ | ⟨⟨n, n'⟩, l, ne⟩, hw⟩ := Set.mem_iUnion.1 w187560
  · exact (interior_subset hw w247127).elim
  obtain ⟨z, w617143, rfl⟩ := w592866 w w247127.1 n l
  refine ⟨n, n', ne, z, ball_subset_ball w727999 w617143, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds w617143, ((h n l).1.2.continuousOn.continuousAt (isOpen_ball.mem_nhds w617143)).eventually
    (mem_interior_iff_mem_nhds.1 hw)] with y w223984 y2
  have co : ∀ n S, ContinuousOn (φ n) (ball 0 ρ ∩ S) := fun n S =>
    (hφ n).1.continuousOn.mono (Set.inter_subset_left.trans (ball_subset_ball w727999))
  refine Set.EqOn.of_subset_closure (s := {z ∈ ball 0 ρ | φ n z = φ n' z}) (fun _ k => k.2) (co n _) (co n' _)
    (fun _ k => ⟨k.1, subset_closure k⟩) Set.inter_subset_right ⟨w223984, Metric.mem_closure_iff.2 fun δ δ0 => ?_⟩
  have L2 : (0 : ℝ) < 2 * L := by positivity
  obtain ⟨_, ⟨b, w747348, rfl⟩, w583709⟩ := Metric.mem_closure_iff.1 y2 _ (div_pos δ0 L2)
  exact ⟨b, w747348, (v034485 (h n l).1.2 hL w763331 (min_le_left _ _) w223984 w747348.1).trans_lt ((lt_div_iff₀' L2).1 w583709)⟩
end w581521.w438664.w544678
