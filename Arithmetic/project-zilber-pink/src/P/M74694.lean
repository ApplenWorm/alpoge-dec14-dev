import P.M33808
import P.M40387
import P.M60038
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.w046518
open Matrix Complex Filter Topology w581521.L W w926680.A
open v783488 (w122178 w832119)
open w964983 (w379299 v376252 w595371 w731612)
open w964983.P (w350410 w733708 w902096 w887782)
open w926680 (w917840)
open Z.w384949 (w818455)

section
variable {D : w063846} (c : w122178 D) {e : ℕ}
theorem v099498 (h : e = v426578 D) {b : Fin e → w295602 D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => v783488.w505966.v814383 c w764984 w926741 (b k)
  have w039685 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((w039685 v).symm.trans (congrArg _ q)).trans (w039685 v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, w377580.w934566 w764984 w926741 c])).toContinuousLinearEquiv, w039685⟩
theorem w953442 {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : v592540 D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← v783488.w309628.w929001 c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem v233583 {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → w295602 D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, w379299 D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ w917840 D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.w384949.w117297 c g (q v m).1
  have d := (Z.w384949.w068416 c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem w329596 {γ : w473129 D.n} (r : w379299 D (w656176 ℝ γ)) (r' : w379299 D (w656176 ℝ γ⁻¹)) : w323984 D.L D.y₀ γ := by
  have mp : ∀ y : w295602 D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [v089970, mulVec_mulVec, (w619373 γ).1, one_mulVec]
end

theorem w480074 (cn : w731612) (w130284 : w832119) : w308928 := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (w377580.w159904 w764984 w926741 w130284) hβ
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨T, hT⟩ := v099498 c rfl hβ.1 hβ.2
  obtain ⟨κ, w269957, hk⟩ := v233583 c k.op T T (p := v749107 D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (v426578 D) → ℂ) →L[ℂ] Fin (v426578 D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (v426578 D) → ℂ) →L[ℂ] Fin (v426578 D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (v426578 D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.w384949.w568519 (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ v749107 D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := w900572 r (k.mem _ (m z)).1
  rw [show g' *ᵥ v749107 D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], w964983.v376252, w594646 cn w350410, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 w269957), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem w391106 {n N M : ℕ} {L L' : w148367 n} {g g' : w427199 n ℝ} (i : Is L' L g g') {A γ : w427199 n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : w217210 (M * N ^ 2 * (w825663 L' ℤ).det.natAbs) γ 1) : ∃ Z : w427199 n ℤ, w217210 M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (w825663 L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : w427199 n ℤ →+* w427199 n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : w148367 n, φ (w825663 L ℤ) = w825663 L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (w825663 L' ℤ) * (Aᵀ * w825663 L ℤ)) * g = ((N : ℤ) * (w825663 L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.w825663, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (w825663 L' ℤ) * (Aᵀ * w825663 L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem v784864 {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem v511422 (cn : w731612) (w130284 : w832119) : w412175 := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := w381899 hα.2.2
  have u := (w984431 hα).1.2
  have b : ∀ y ∈ D'.X, w343542 α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • w343542 α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show w039537 α = fun x => w343542 α *ᵥ x from rfl]
  generalize w343542 α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (w377580.w159904 w764984 w926741 w130284) hβ'
  obtain ⟨c, -⟩ := w130284 D
  have T := v159054 cn w130284 D' D g
  have m0 : D'.y₀ ∈ D'.X := w350410
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨w723868, -, -, hl, j, -, w874362, w648164, w707046⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.w883369 (m' := m) (b _ m0)
  have h : v426578 ⟨n', L', a', m'⟩ = v426578 ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ v202846 L' a', G *ᵥ x ∈ v202846 L a := fun x => s.v202846 (by rw [← e]; exact mem_connectedComponentIn m) m'
  have w507285 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := v099498 c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := v099498 c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.w382967))))) fun k =>
      (congrArg (w063846.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.w808595, hβ'.2])
  obtain ⟨κ, w269957, hk⟩ := v233583 c k.op S T (p := fun v => G *ᵥ v749107 _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (v749107 _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA w721339 using hk h₀ r
  obtain ⟨κ', w525533, w903079⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ v202846 L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((w648164 y hy).2 _ m0).trans (w594646 cn hy)
    have p2 := fun y hy => (w660198 r (mG y hy) w350410).trans (w594646 cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero w269957 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have w087246 := p1 y hy
    have w105579 := p2 y hy
    have w358612 := w721339 _ (k.inv y hy).1
    rw [w507285, w507285 y, ← e] at w087246
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at w358612
    rw [det_transpose, LinearMap.det_toMatrix']
    exact v784864 w087246 w105579 w358612
  have w271445 := fun y hy => right_ne_zero_of_mul (w903079 y hy ▸ w525533 :)
  have w457948 := w887782 ((w902096 _).smul_mem w874362 κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (w271445 y hy)).2 (w903079 y hy)
  refine ⟨w723868.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (w903079 y hy ▸ w525533 :),
    w457948.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(w902096 _).mul_mem ((w902096 _).pow_mem w457948 w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((w733708 c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← w507285]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ v749107 _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← w507285, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.v460242 ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← w953442 c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((w229411 _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((w229411 _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, w617143⟩ := w391106 i a0 c1
  obtain ⟨Z', -, w020316⟩ := w391106 i a0 c2
  have w476996 : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ w020316).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) w617143).trans (by
      rw [mul_assoc, (w619373 γ).1, mul_one, one_mul])))))
  have r1 := (w707046 _ _ w617143).1.2 (w818455 a1)
  have t := hf.2 ⟨Z, Z', w476996, mul_eq_one_comm.1 w476996⟩ (((w229411 _ _).1 _).2 ⟨w329596 r1 ((w707046 _ _ w020316).1.2 (w818455 a2)), z0⟩) _ (b y hy)
  have v := (w707046 _ _ w617143).2.2 r1 y hy
  have o : ∀ Y : w427199 n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [w917840, w917840, o, o] at v
  rw [v089970, mulVec_mulVec, w617143, ← mulVec_mulVec] at t
  have d1 := w903079 _ (w964983.P.w893910 a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (w271445 y hy) ?_)
  rw [mul_assoc, v, mul_assoc, w903079 y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end w581521.w632733.w046518
