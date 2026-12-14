import P.M29272

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Matrix Complex Filter Topology Metric
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w165106 v449048 w402188)
open w581521.w964983.P (w350410 w611667)

theorem w541791 (ch : w722121) (w109143 : w781405) (w557745 : N.w943397) (cn : w731612) : w383603 := by
  intro D M a K M0 hK w821985
  obtain ⟨c1, c2⟩ := (ch D).1 _ w350410
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.w019269.w638569 (N.w019269.w778835 w350410))
  have a0 : ∀ ξ, v298013 D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (w109143 D).1 _ (((w109143 D).2.2 _ w350410).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × w295602 D.n ℂ → w427199 D.n ℂ, G = fun p => D.e2 (a.w366591 p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, v298013 D (G p) := fun p => hG ▸ w165106 (w038680 w109143 a _) (a0 _)
  have w464246 : ∀ p, w508730 (w356276 p) G := fun p => hG ▸ (w863079.e2 (D := D) (w863079.v714144 (w402188.2 analyticAt_fst) _)).mul
    (w863079.e2 ((w508730.const _).v481252 (w402188.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.w366591 z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (w109143 D).2.1, mul_assoc]
  have w265582 : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.w062698 (a.w366591 z) x y ↔ w165337 D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ w354353 w109143 w350410 (a0 ξ) (e ▸ (c2 x hx).2.1) (w038680 w109143 a z)
  have sp : ∀ z' ξ, (∃ y, w165337 D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.w062698 (a.w366591 z) (w007744 D.y₀ (G (z', ξ))) y ↔ w165337 D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ w354353 w109143 w350410 (ga _) (v554185 h) (w038680 w109143 a z)
  have w018320 : IsOpen {p | ∃ y, w165337 D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (w754151 w109143 w557745 w350410 (w464246 p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, w512593⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono w821985)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, w165337 D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact w018320.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (w821985 hx)).imp fun y =>
          (w265582 x (w821985 hx) _ (c2 x (w821985 hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have w968591 : IsOpen {ξ | ∃ y, w165337 D (G (c, ξ)) D.y₀ y} := w018320.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, w165337 D (G (c, ξ)) D.y₀ y) →
      ∃ y, w165337 D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (v554185 m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have w093081 := fun p (h : ∃ y, w165337 D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ w350410 _ (v554185 h)
  refine ⟨η, w512593, _, w968591, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (w265582 x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, w747348, w583709, w462446⟩ := ext M0 w512593 w968591 (F := fun p => f (w007744 D.y₀ (G p)) / D.w825404 (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, w066881⟩ := w754151 w109143 w557745 w350410 (w464246 (z, ξ)) ga (v554185 (ex z hz ξ m))
      exact (w766587 hf.1.1 (m1.mono fun q h => h.1) w066881).div (AnalyticAt.pow (w697322 (w464246 (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (w093081 _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, w731638⟩ := w868153 w109143 a M n
      have t := v554185 (ex z hz ξ m)
      have t' := (w611667 g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (w611667 g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← w731638, w911380 w109143 w350410 (w165106 (w611667 g2).1 (ga _)) ((w354353 w109143 w350410 (ga _) t (w611667 g2).1).1 t'),
        hf.2 γ g1 _ t.1, (w093081 _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := w609506 w109143 a cn hf.1 k (‖w007744 D.y₀ (G (c, ξ))‖ + 1)
    have w271445 := norm_pos_iff.2 (w093081 _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.w825404 (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [w968591.mem_nhds m, (((w754151 w109143 w557745 w350410 (w464246 (c, ξ)) ga (v554185 m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (w697322 (w464246 (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self w271445)] with w m1 w066881 w894543 z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (v554185 m1).1 w066881 z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (v554185 (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.w825404 (G (z' + c, w)) D.y₀ = _ by rw [ad, (w093081 _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) w894543 k)
  refine ⟨Θ, w747348, fun x hx m z y hz t => ?_, fun w144888 => w462446 fun z hz ξ m j => ?_⟩
  · have t' := (w265582 x hx _ (c2 x hx).1.symm z y).1 t
    rw [w583709 z hz _ m, w911380 w109143 w350410 (ga _) t', w917342 _ x, show D.e2 (a.w366591 z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (w093081 _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (w144888 a _ (v554185 m1).1 j (fun t => w007744 D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (v554185 m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (v554185 ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.w825404 (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (w093081 _ m1).2.1, ← ad]

theorem w326192 (w109143 : w781405) (cn : w731612) : w671498 := by
  intro D k f w450000 ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, w915672, -⟩ := cn D
  obtain ⟨p, hp⟩ := v185148 a (w595371 D x) (Pi.single j 1) x
  have z0 : a.w366591 0 = 0 := by simp [w063846.w498032.w366591]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, w573381⟩ : ∃ v : w295602 D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := w241474 w109143 a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, w043041, mul_one, ← v376252] at e1
      rw [hp, hp, zero_smul, z0, w043041, mul_one, ← v376252, (c1 _ (w038680 w109143 a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (w915672 x hx).1.ne' (by
        linear_combination (‖D.w825404 (w595371 D x) y‖ ^ 2) * e1 - v376252 D y * (v376252 D x + ‖D.w825404 (w595371 D x) y‖ *
          ‖D.w825404 (D.e2 (a.w366591 ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine w341187 (show w165337 D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show w165337 D (D.e2 (a.w366591 ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.w366591 ((s : ℂ) • Pi.single j 1) = (s : ℂ) • v337716 v by
        rw [w063846.w498032.w366591, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), w573381]; ext i; simp [v337716], w063846.e2, L.w758509, smul_pow,
        show ad D.L ℂ (v337716 v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.w019269.w307075 v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.w605519, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.v749107 hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (w573381.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.w891079, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, w573381, w902578, ← map_mul, ← map_mul, (a.w067924 j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop w450000.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := w241474 w109143 a cn hx (hy t ht)
  have w586492 := (w915672 _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos w586492 k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end w581521.w964983.Y
