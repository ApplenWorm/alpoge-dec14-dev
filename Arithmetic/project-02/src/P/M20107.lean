import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593
open _root_.w439130.w705092.Order v256363 Complex

private theorem w257284 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem w536058 {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem w283638 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem w538881 {d m : ℕ} {φ : MulAut (Order.v895175 d)}
    (h : w670651 (fun _ => 0) m φ) : φ = MulAut.conj ((v394181 Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, v108763 (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [v108763]
  have hφ : φ.toMonoidHom = (MulAut.conj ((v394181 Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

private theorem w570904 {X : Type*} [TopologicalSpace X] {k d : ℕ} {f : X → w767388 k d}
    (hf : Continuous f) : Continuous fun x => (f x).v717013 := by
  unfold w767388.v717013
  exact ((continuous_snd.comp continuous_subtype_val).comp hf).subtype_mk _

theorem w575984 : w539205 := by
  intro w535803 _ _ w734219 w528839 w081456 w308357 w787261 w718933 w297205 k d Q A Ω v
    hR u e hu hcusp
  have w890153 := w528839 k (d + 2)
  have w269974 : Continuous fun w : ℂ × w209440 k (d + 2) => w209440.v563462 w.1 w.2 :=
    continuousOn_univ.1 w890153.1.continuousOn
  obtain ⟨η, L, a, β, w469651⟩ := w308357 k (d + 2) (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → w209440 k (d + 2), u' = fun s => w209440.v563462 (exp (η * I)) (u s) :=
    ⟨_, rfl⟩
  have w343311 : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × w209440 k (d + 2) => w209440.v563462 w.1 w.2)
      (f := fun s => (exp (η * I), u s)) w269974.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have w179998 : ¬w209440.w519440 u' := fun h =>
    hcusp ((w890153.2 (u 0) (exp (η * I))).2.2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have w889936 : v916798 (u' 0) L a β := by rw [hu']; exact w469651
  obtain ⟨-, O, hO, hcols⟩ := w787261 k d Q (u' 0) L a β w889936
  have hoff := w297205 k d Q u' L a β v w343311 w889936 w179998
  filter_upwards [w257284 hu.eventually_analyticAt,
    w257284 (w343311.eventually_mem hO), w257284 hoff,
    self_mem_nhdsWithin] with r han w660186 w365229 (hr : 0 < r)
  intro x g hx0 hx w139471
  have w926297 : ∀ θ, (u (circleMap 0 r θ)).w767388 := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((w890153.2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.2.1 h
  have w645889 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → w767388 k (d + 2),
      (∀ z θ, (V z θ).1 = w209440.v563462 (exp z) (u (circleMap 0 r θ))) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((w890153.2 _ _).2.2.2.1 (exp_ne_zero z)).2.2.2 (w926297 θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × w209440 k (d + 2) => w209440.v563462 w.1 w.2)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) w269974
        ((continuous_exp.comp continuous_fst).prodMk (w645889.comp continuous_snd))).subtype_mk _⟩
  have w833412 : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have w354342 : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact w283638 z' n
  have w745280 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → w767388 k (d + 2) := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let w162785 : ℝ × ℝ → w767388 k (d + 2) := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have w069535 : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have w327966 : Continuous w162785 :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have w152520 : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, w536058 hr θ e]
    congr 2
    push_cast
    ring)
  have w049415 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    w833412 _ _ _ _ (w354342 _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact w745280 0)
  have w119855 : ∀ θ, H (θ, 1) = w162785 (θ, θ) := fun θ =>
    w833412 _ _ _ _ (by congr 1; push_cast; ring) rfl
  have w714409 : v296056 A (fun θ => w162785 (θ, θ)) g := by
    have h := (w081456 _ A g).2 H w069535 w049415
      (by rw [show (fun θ => H (θ, 0)) = x from funext w152520]; exact w139471)
    rwa [show (fun θ => H (θ, 1)) = fun θ => w162785 (θ, θ) from funext w119855] at h
  have w235660 : w162785 (0, 0) ∈ Ω := by
    have w689599 : Continuous fun t : ℝ => H (0, t) :=
      w069535.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range w689599).subset_isClopen hR.1 ⟨x 0, ⟨0, w152520 0⟩, hx0⟩
    rw [← w119855 0]
    exact hsub ⟨1, rfl⟩
  have w499379 := w535803 (v114827 (d + 2)) (MulAut (Order.v895175 (d + 2))) Q.R.K Q.R.cocycle
  let w223984 : ℝ → v114827 (d + 2) := fun θ => (V (((θ + η : ℝ) : ℂ) * I) 0).v717013
  have w431377 : Continuous w223984 := w570904
    (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have w454424 : Function.Periodic w223984 (2 * Real.pi) := fun θ =>
    congrArg w767388.v717013 (w833412 _ _ _ _ (w354342 _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (w499379.1 w223984 w431377).1.exists
  have hy1 : ∀ θ : ℝ,
      (w223984 θ).1 = (w209440.v563462 (exp (θ * I)) (V (((0 + η : ℝ) : ℂ) * I) 0).1).2 := fun θ => by
    show (V _ 0).1.2 = _
    rw [hV, hV, ← (w890153.2 _ _).2.1, ← exp_add]
    congr 3
    push_cast
    ring
  have w188753 : w670651 (fun _ => 0) k g1 := by
    refine w734219 (d + 2) Q.R w223984 (fun _ => 0) (fun _ => 0) k g1 w431377 monotone_const
      (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : v730958 (V (((0 + η : ℝ) : ℂ) * I) 0).1.2 = ∏ i, (X - C (Q.R.y (w223984 0) i)) :=
      Q.R.prod (w223984 0)
    rw [hy1 θ, (w890153.2 _ (exp (θ * I))).2.2.1 _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have w540662 := w538881 w188753
  have w836948 : w750543 Q.R.K (fun θ => (w162785 (θ, 0)).v717013) (g1 ^ e) := (w499379.1 w223984 w431377).2 g1 w454424 hg1 e
  have w492877 : Continuous fun θ : ℝ => w162785 (0, θ) :=
    w327966.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (w499379.1 (fun θ => (w162785 (0, θ)).v717013) (w570904 w492877)).1.exists
  have w256722 : ∀ θ, (w162785 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol, -⟩ := hcols (w162785 (0, 0)) (by rw [w256722]; exact w660186 0)
  have hfix := w718933 k (d + 2) Q.R (fun θ => w162785 (0, θ)) L a col g' w469651.1 w492877
    (fun θ => (hcols (w162785 (0, θ)) (by rw [w256722]; exact w660186 θ)).imp fun _ h => h.1) hcol hg'
  have huniv : g' (v394181 Finset.univ) = v394181 Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have w796801 := w499379.2 (fun p => (w162785 p).v717013) (g1 ^ e) g' (w570904 w327966)
    (fun p => congrArg w767388.v717013 (w833412 _ _ _ _
      (w354342 _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg w767388.v717013 (w833412 _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact w745280 p.2))) w836948 hg'
  obtain ⟨n, t, hw⟩ := w365229 0 (w162785 (0, 0)) col (w256722 0) hcol
  refine (hR.2 (fun θ => w162785 (θ, θ)) (g' * g1 ^ e) g
    (w327966.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) w235660 w796801.2 w714409).2 _ e hw ?_
  have hY : g' ((v394181 Finset.univ ^ k)⁻¹ ^ e) = (v394181 Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (v394181 Finset.univ ^ n * v394181 {j | col j ≤ t}) =
      v394181 Finset.univ ^ n * v394181 {j | col j ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have w462571 : (v394181 (Finset.univ : Finset (Fin (d + 2))) ^ k)⁻¹ ^ e =
      (v394181 Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, w540662, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    w462571, inv_inv]

end w439130.w705092.w823593
