import P.M76433

set_option autoImplicit false

noncomputable section
namespace w228282.w468798.P
open Matrix Complex Filter Topology Metric w810138 w810138.w468798

def w265480 (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ v017302, φ u ≤ C * Real.exp (C * u.im)

theorem w076398 {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem w337563 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ v017302, φ u ≤ C * Real.exp (C * u.im)) : w265480 φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (w076398 (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem w265480.mono {φ ψ : ℂ → ℝ} (h : w265480 ψ) (k : ∀ u ∈ v017302, φ u ≤ ψ u) : w265480 φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem w125927 (c : ℝ) : w265480 fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem w265480.add {φ ψ : ℂ → ℝ} (h : w265480 φ) (k : w265480 ψ) : w265480 fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, w450000, w456038⟩ := k
  refine ⟨C + D, add_nonneg h0 w450000, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, w456038 u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b w450000]

theorem w265480.mul {φ ψ : ℂ → ℝ} (h : w265480 φ) (k : w265480 ψ) (p : ∀ u, 0 ≤ ψ u) : w265480 fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, w450000, w456038⟩ := k
  have cd := mul_nonneg h0 w450000
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (w456038 u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem w856671 {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, w265480 (φ i)) : w265480 fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w125927 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem w639741 {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : w265480 fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    w265480 fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using w125927 ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem w318352 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : w634623 P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have w702372 := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) w702372
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) w702372
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ w702372)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have w583709 := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have w462446 : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 w583709
  refine w462446.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem v485831 : w028416 := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.w050328
  have g1 : w265480 fun u => ‖(β u).1‖ := w337563 fun u hu => (hC u hu).1
  have g2 : w265480 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := w337563 fun u hu => (hC u hu).2
  have w731638 : ∀ j, w265480 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((w856671 (Finset.range (Q.P j).natDegree) _ fun i => w639741 g1 ((Q.P j).coeff i)).mul
      ((w639741 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (w125927 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := w318352 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.w464246 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := w856671 Finset.univ _ fun j : m => w731638 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := w731638 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem w666817 : w648325 := by
  intro κ _ D f ho hc hf u v hu w573381 hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have w702372 : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [w702372]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (w573381.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have w417289 : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (w702372 ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := w417289.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [w702372]; exact hxu)] at this
  exact hx.2 (w702372 ▸ this : f x = 0)

theorem w299775 : w210268 := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (w612121 G × w768082 G × w768082 G))
  let X : w541248 G → m ⊕ Option (w612121 G × w768082 G × w768082 G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have w487940 : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : w541248 G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, w177209 γ v ∈ C.W := fun γ hγ v w573381 =>
    (w487940 _).2 ⟨(U.w050415 γ hγ v (C.sub w573381)).1, by rw [(hI γ hγ v w573381).1]; exact ((w487940 v).1 w573381).2⟩
  let U' : w369767 G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      w795163 := fun γ hγ v w573381 => U.w795163 γ hγ v (C.sub w573381)
      w050415 := fun γ hγ v w573381 => ⟨st γ hγ v w573381, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.w050415 γ hγ v (C.sub w573381)).2, (hI γ hγ v w573381).1, (hI γ hγ v w573381).2]⟩
      w464246 := fun v w573381 => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.w464246 v (C.sub w573381)) j
        · exact (hδ v (C.sub w573381)).inv ((w487940 v).1 w573381).2
        · exact C.w587397 p.1 p.2.1 p.2.2 v w573381
      w729444 := fun v w573381 => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.w667821 v w573381⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v w573381 => (w487940 v).2 ⟨a1 w573381.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v w573381 hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := w573381.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub w573381) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (w177209 γ v)‖
          have w747348 := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at w747348
          have w583709 : ‖δ v‖⁻¹ ≤ M := by simpa [X] using w747348
          rw [(hI γ hγ v w573381).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((w487940 v).1 w573381).2)).1 w583709 }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : w591428 U' v1 :=
    { w517287 := C.w517287
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      w681595 := fun i j => (C.w681595 i j).mono C.sub
      w163620 := fun γ hγ v w573381 => C.w163620 γ hγ v (C.sub w573381)
      flag := fun v w573381 => C.flag v (C.sub w573381)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      w667821 := by simpa only [hx2] using C.w667821
      w835628 := C.w835628
      ne := C.ne
      w587397 := C.w587397
      conn := by simpa only [hx2] using C.conn
      w846424 := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.w846424 j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v w573381 => ((w487940 v).1 w573381).2
        · exact C.w474799 p.1 p.2.1 p.2.2
      w474799 := by simpa only [hx2] using C.w474799 }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem w412151 : w613173 := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    w795163 := fun γ hγ v w573381 => U.w795163 γ hγ v w573381.1
    w050415 := fun γ hγ v w573381 => ⟨⟨(U.w050415 γ hγ v w573381.1).1, by rw [(hI γ hγ v w573381.1 w573381.2).1]; exact w573381.2⟩, by
      simp only [(U.w050415 γ hγ v w573381.1).2, (hI γ hγ v w573381.1 w573381.2).1, (hI γ hγ v w573381.1 w573381.2).2]⟩
    w464246 := fun v w573381 => AnalyticAt.pi ?_
    w729444 := fun v w573381 => let ⟨f, hf⟩ := U.w729444 v w573381.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.w464246 v w573381.1) j
    · exact (hδ v w573381.1).inv w573381.2
    · exact analyticAt_pi_iff.1 (hψ v w573381) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v w573381 => ⟨a1 w573381.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v w573381 hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := w573381.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v w573381.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (w177209 γ v)‖
      have w583709 : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v w573381.1 w573381.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 w573381.2)).1 w583709

theorem w239122 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem w205458 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => w634623 P (ξ y) (φ y)) v := by
  simp only [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (w239122 h _).fun_mul (k.fun_pow i)

theorem w042638 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : w073487 D ξ φ) (e : d' ≃ d) :
    w073487 D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, w634623, w634623, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem w899913 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : w804539 D ξ) (e : d' ≃ d) :
    w804539 D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem w200661 {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem w055843 {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : w634623 P w y = 0) : w634623 Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => w634623 R w y) hc
  simp only [w634623, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : w369767 G m)

theorem w364180 (f : w612121 G → m) {v : w541248 G} (w573381 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.w464246 v w573381) (f p)

theorem w825748 (w305341 : w218678) (f : w612121 G → m) {v : w541248 G} (w573381 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : w541248 G → w541248 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := w305341 _ _ v (w364180 U f w573381) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact w573381))
end

theorem w131620 : w232911 := by
  intro fill w305341 f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, w573381, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => w239122 (U.w464246 y hy) b) hc w573381 ?_
    filter_upwards [(w239122 (U.w464246 v w573381) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds w573381] with y w223984 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left w223984
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (w612121 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (w612121 G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (w899913 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => w042638 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := w825748 U w305341 f hv1 hi
    refine w200661 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, w634623 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, w634623, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v w573381 => ?_)
    rw [← ev]
    exact hP v w573381
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.w464246.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, w573381, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v w573381 (ball_subset_closedBall b)
    exact ⟨_, k, (U.w050415 γ hγ v w573381).2⟩
  · rintro _ ⟨v, w573381, rfl⟩ -
    let L : (Fin (Fintype.card (w612121 G)) → ℂ) →L[ℂ] w541248 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using w573381)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.w464246 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.w464246 v w573381).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', w674330⟩ := U.w729444 v w573381
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at w674330
    rw [d2.fderiv]
    intro a b k
    have w456038 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have w475049 : L a = L b := w674330 (by simp only [ContinuousLinearMap.comp_apply, w456038])
    funext i
    simpa [L] using congrFun w475049 (e i)

theorem w479509 : w600251 := by
  intro w711191 w958031 w305341 c1 f1 f2 w207706 w022064 w467199 G m _ U P f w512847 hc
  have part : ∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (w711191 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (w512847.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : w804539 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := w899913 s1 s.equivFin.symm
    have t2 : ∀ j, w073487 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      w042638 (s2 j) s.equivFin.symm
    choose R w669257 hR using t2
    obtain ⟨Q, hQ⟩ := w958031 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [w669257 j, j.elim])
    have w087246 : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      w055843 k (hR j z hz)
    obtain ⟨w579066, σ, w747348, w583709⟩ := w207706 G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) w512847.2.subset w087246 fun w hw => by
      obtain ⟨z, w617143, w020316⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 w087246 w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) w617143, w020316⟩
    have le : s.card ≤ Fintype.card (w612121 G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) w579066) w579066 :=
        (analyticAt_fst.comp w747348).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.w464246 _ w583709.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) w579066 d2 d1).unique
        ((hasFDerivAt_id w579066).congr_of_eventuallyEq (w583709.mono fun w hw => hw.2.2))
      have w674330 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) w579066) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) w579066).toLinearMap) w674330
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (w612121 G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, w744651, hT⟩ := (f2 m _ P i w512847.1 t1 fun j => ⟨R j, w669257 j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => w744651
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v w573381 => ?_⟩
    have w617143 := (MvPolynomial.mem_zeroLocus_iff.1 (w512847.2.superset ⟨v, w573381, rfl⟩)) _ hT
    rw [w634623, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← w617143,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R w669257 hR using part
  obtain ⟨Q, hQ⟩ := w958031 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [w669257 j, j.elim])
  have w333840 : ∀ p ∈ w364208 U Q, w897359 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, w744651, hT⟩ := w467199 G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : w052118 G (w612121 G) Empty => p.2.1) (hφ _ (w333840 p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (w333840 p hp).2.1) fun β hβ => ht _ (w022064 G m _ Empty U Q _ β w333840 hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) w744651,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => w634623 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v w573381 => w205458 (w364180 U f w573381) (hφ v w573381) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := w825748 U w305341 f hv1 hi
  filter_upwards [a1, (w364180 U f hv1).continuousAt.eventually a2.eventually_nhds] with v w747348 w583709
  simp only [w634623, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    w583709.self_of_nhds.1.prod analyticAt_const, by simp only [w747348], ?_⟩
  filter_upwards [w583709, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact w055843 k this
  · exact j.elim

end w228282.w468798.P
