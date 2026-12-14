import P.M63081

namespace w239205.T

open Filter Topology Polynomial
variable {E T I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [AddCommGroup T] [Fintype I]
  {p : T → I → ℂ}

theorem w031904 {P : MvPolynomial (I ⊕ I) ℂ} {m : ℕ × ℕ} (h : P.IsWeightedHomogeneous
    (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m) (c c' : ℂ) (x y : I → ℂ) :
    MvPolynomial.eval (Sum.elim (c • x) (c' • y)) P =
      c ^ m.1 * c' ^ m.2 * MvPolynomial.eval (Sum.elim x y) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Prod.fst_sum, Prod.snd_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem w796937 (h : w462184 2 p) : ∃ Φ : I → I → (I → ℂ) × (I → ℂ) → ℂ,
    (∀ i i', Differentiable ℂ (Φ i i')) ∧ ∀ i i' (c c' : ℂ) a b,
      Φ i i' (c • p a, c' • p b) = c ^ 2 * c' ^ 2 * (p (a + b) i * p (a - b) i') := by
  choose P h1 h2 using fun i i' => h.law i i' Fin.elim0
  refine ⟨fun i i' v => MvPolynomial.eval (Sum.elim v.1 v.2) (P i i'), fun i i' v =>
    (AnalyticAt.aeval_mvPolynomial (fun s => ?_) _).differentiableAt, fun i i' c c' a b => ?_⟩
  · cases s
    exacts [analyticAt_pi_iff.1 analyticAt_fst _, analyticAt_pi_iff.1 analyticAt_snd _]
  · simp [w031904 (h1 i i'), h2]

theorem w579272 (h : w462184 2 p) (a b : T) : ∃ F F' : (I → ℂ) × (I → ℂ) → I → ℂ,
    Continuous F ∧ Continuous F' ∧ F (p a, p b) = p (a + b) ∧ F' (p a, p b) = p (a - b) ∧
      ∀ (c c' : ℂ) a' b', (∃ d : ℂ, F (c • p a', c' • p b') = d • p (a' + b')) ∧
        ∃ d : ℂ, F' (c • p a', c' • p b') = d • p (a' - b') := by
  obtain ⟨Φ, h1, h2⟩ := w796937 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (a + b))
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (h.ne (a - b))
  have e := fun i i' => h2 i i' 1 1 a b
  simp only [one_smul, one_pow, one_mul, Pi.zero_apply] at e hi hi'
  have := fun i i' => (h1 i i').continuous
  refine ⟨fun v k => Φ k i' v / p (a - b) i', fun v k => Φ i k v / p (a + b) i, by fun_prop,
    by fun_prop, funext fun k => ?_, funext fun k => ?_, fun c c' a' b' =>
      ⟨⟨c ^ 2 * c' ^ 2 * p (a' - b') i' / p (a - b) i', funext fun k => ?_⟩,
        c ^ 2 * c' ^ 2 * p (a' + b') i / p (a + b) i, funext fun k => ?_⟩⟩
  · simp only [e, mul_div_cancel_right₀ _ hi']
  · simp only [e, mul_div_cancel_left₀ _ hi]
  all_goals
    simp only [h2, Pi.smul_apply, smul_eq_mul]
    ring

theorem w280541 {h k : E → ℂ} {z : E} (h₁ : DifferentiableAt ℂ h z) (h₀ : h z = 0)
    (hk : ContinuousAt k z) : DifferentiableAt ℂ (fun w => k w * h w) z := by
  refine HasFDerivAt.differentiableAt (f' := k z • fderiv ℂ h z) (.of_isLittleO ?_)
  have a := (Asymptotics.isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hk)
  have b := a.mul_isBigO (Asymptotics.isBigO_refl (fun w => h w - h z) _)
  simp only [one_mul] at b
  refine ((b.trans_isBigO h₁.isBigO_sub).add
    (h₁.hasFDerivAt.isLittleO.const_mul_left (k z))).congr_left fun w => ?_
  simp [h₀]
  ring

theorem w663140 {W : Set E} (hW : IsOpen W) {f : (E → ℂ)[X]}
    (hf : ∀ n, DifferentiableOn ℂ (f.coeff n) W) {X : Type} [TopologicalSpace X] {u : X → E}
    {r : X → ℂ} {x : X} (hu : ContinuousAt u x) (hr : ContinuousAt r x) (hx : u x ∈ W) :
    ContinuousAt (fun y => f.eval₂ (Pi.evalRingHom _ (u y)) (r y)) x := by
  simp only [eval₂_eq_sum_range]
  exact tendsto_finsetSum _ fun n _ =>
    (((hf n).continuousOn.continuousAt (hW.mem_nhds hx)).comp hu).mul (hr.pow n)

theorem w836276 {W : Set E} (hW : IsOpen W) {r : E → ℂ} (hr : ∀ z ∈ W, ContinuousAt r z) (d : ℕ) :
    ∀ f : (E → ℂ)[X], f.natDegree ≤ d → (∀ n, DifferentiableOn ℂ (f.coeff n) W) →
      (∃ z ∈ W, f.map (Pi.evalRingHom _ z) ≠ 0) → (∀ z ∈ W, f.eval₂ (Pi.evalRingHom _ z) (r z) = 0) →
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ DifferentiableOn ℂ r W' := by
  have c : ∀ (f : (E → ℂ)[X]) z, (derivative f).map (Pi.evalRingHom _ z) = 0 →
      f.eval₂ (Pi.evalRingHom _ z) (r z) = 0 → f.map (Pi.evalRingHom _ z) = 0 := fun f z a b => by
    rw [← derivative_map] at a
    rw [eval₂_eq_eval_map, eq_C_of_derivative_eq_zero a, eval_C] at b
    rw [eq_C_of_derivative_eq_zero a, b, C_0]
  induction d with
  | zero =>
    rintro f h1 - ⟨z, w617143, w020316⟩ h4
    exact (w020316 (c f z (by rw [derivative_of_natDegree_zero (Nat.le_zero.1 h1), Polynomial.map_zero])
      (h4 z w617143))).elim
  | succ d ih =>
    rintro f h1 h2 ⟨z, w617143, w020316⟩ h4
    have d2 : ∀ n, DifferentiableOn ℂ ((derivative f).coeff n) W := fun n => by
      rw [coeff_derivative]
      exact (h2 _).mul (differentiableOn_const (n + 1 : ℂ))
    by_cases e : ∀ z ∈ W, (derivative f).eval₂ (Pi.evalRingHom _ z) (r z) = 0
    · exact ih _ ((natDegree_derivative_le f).trans (by omega)) d2
        ⟨z, w617143, fun a => w020316 (c f z a (h4 z w617143))⟩ e
    push Not at e
    refine ⟨{z | z ∈ W ∧ (derivative f).eval₂ (Pi.evalRingHom _ z) (r z) ≠ 0}, fun _ h => h.1,
      isOpen_iff_mem_nhds.2 fun y hy => (hW.eventually_mem hy.1).and
        ((w663140 hW d2 continuousAt_id (hr y hy.1) hy.1).eventually_ne hy.2), e,
      fun y hy => DifferentiableAt.differentiableWithinAt ?_⟩
    let D : E → ℂ := fun w => ∑ n ∈ Finset.range (f.natDegree + 1),
      f.coeff n w * ∑ i ∈ Finset.range n, r w ^ i * r y ^ (n - 1 - i)
    have D1 : ContinuousAt D y := tendsto_finsetSum _ fun n _ =>
      ((h2 n).continuousOn.continuousAt (hW.mem_nhds hy.1)).mul
        (tendsto_finsetSum _ fun i _ => ((hr y hy.1).pow i).mul_const _)
    have D2 : D y ≠ 0 := fun a => hy.2 (by
      rw [← a, derivative_apply, sum_over_range _ (by simp), eval₂_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [geom_sum₂_self, mul_assoc])
    have w033410 : ∀ w, D w * (r w - r y) = f.eval₂ (Pi.evalRingHom _ w) (r w) -
        f.eval₂ (Pi.evalRingHom _ w) (r y) := fun w => by
      rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, geom_sum₂_mul, mul_sub]
      rfl
    have := (w280541 (h := fun w => f.eval₂ (Pi.evalRingHom _ w) (r y)) (by
      simp only [eval₂_eq_sum_range]
      exact .fun_sum fun n _ => ((h2 n).differentiableAt (hW.mem_nhds hy.1)).mul_const _)
      (h4 y hy.1) (D1.inv₀ D2)).const_sub (r y)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy.1, D1.eventually_ne D2] with w w247127 w187560
    have := w033410 w
    rw [h4 w w247127] at this
    rw [Pi.inv_apply]
    field_simp
    linear_combination this

theorem w388672 (ne : ∀ a, p a ≠ 0) {K L : AddSubgroup T}
    (par : ∀ a b, (∃ c : ℂ, p a = c • p b) → a - b ∈ L) (b : T) (R : I → I → Finset ℂ)
    (h : ∀ a ∈ K, ∀ i k, p (a + b) i ≠ 0 → p (a + b) k / p (a + b) i ∈ R i k) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ a ∈ K, n • a ∈ L := by
  classical
  have : ∀ y : K.map (QuotientAddGroup.mk' L), ∃ (a : T) (i : I), (a : T ⧸ L) = y ∧ a ∈ K ∧
      p (a + b) i ≠ 0 := by
    rintro ⟨_, a, ha, rfl⟩
    exact (Function.ne_iff.1 (ne (a + b))).elim fun i hi => ⟨a, i, rfl, ha, hi⟩
  choose a i a1 a2 a3 using this
  have : Finite (K.map (QuotientAddGroup.mk' L)) := Finite.of_injective
    (β := I × (I → Finset.univ.biUnion fun s : I × I => R s.1 s.2))
    (fun y => (i y, fun k => ⟨_, Finset.mem_biUnion.2
      ⟨(i y, k), Finset.mem_univ _, h _ (a2 y) _ k (a3 y)⟩⟩)) fun y y' e => by
      have e1 : i y = i y' := congrArg Prod.fst e
      refine Subtype.ext ((a1 y).symm.trans (Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2 ?_) (a1 y')))
      rw [← add_sub_add_right_eq_sub _ _ b]
      refine par _ _ ⟨p (a y + b) (i y) / p (a y' + b) (i y'), funext fun k => ?_⟩
      have e2 : p (a y + b) k / p (a y + b) (i y) = p (a y' + b) k / p (a y' + b) (i y') :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd e) k)
      have := a3 y
      have := a3 y'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp at e2 ⊢
      exact e2
  exact ⟨Nat.card (K.map (QuotientAddGroup.mk' L)), Nat.card_pos.ne', fun k hk => by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, k, hk, rfl⟩ : K.map _)))⟩

theorem w144958 (h : w462184 2 p) (G : AddSubgroup (E × T)) (L : AddSubgroup T)
    (tot : ∀ z, ∃ a, (z, a) ∈ G) (par : ∀ a b, (∃ c : ℂ, p a = c • p b) ↔ a - b ∈ L)
    (ker : ∀ a, (0, a) ∈ G → a ∈ L) (cl : IsClosed {v | ∃ (a : T) (c : ℂ), v = c • p a})
    {W : Set E} (hW : IsOpen W) (h₀ : W.Nonempty) (f : I → I → (E → ℂ)[X])
    (f₁ : ∀ i k n, DifferentiableOn ℂ ((f i k).coeff n) W)
    (f₂ : ∀ i k, ∀ z ∈ W, (f i k).map (Pi.evalRingHom _ z) ≠ 0)
    (f₃ : ∀ i k z a, z ∈ W → (z, a) ∈ G → p a i ≠ 0 →
      (f i k).eval₂ (Pi.evalRingHom _ z) (p a k / p a i) = 0) (x : E) :
    ∃ q : E → I → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
      ∀ a, (z, a) ∈ G → ∃ c : ℂ, p a = c • q z := by
  classical
  choose α hα using tot
  have w145165 : ∀ {z a b}, (z, a) ∈ G → (z, b) ∈ G → a - b ∈ L := fun ha hb =>
    ker _ (by simpa using sub_mem ha hb)
  let Γ : Set (E × (I → ℂ)) := {y | ∃ a, (y.1, a) ∈ G ∧ ∃ c : ℂ, y.2 = c • p a}
  have g1 : ∀ {z a}, (z, a) ∈ G → (z, p a) ∈ closure Γ := fun ha =>
    subset_closure ⟨_, ha, 1, (one_smul _ _).symm⟩
  have g2 : ∀ {z w a b}, (z, p a) ∈ closure Γ → (w, p b) ∈ closure Γ →
      (z + w, p (a + b)) ∈ closure Γ ∧ (z - w, p (a - b)) ∈ closure Γ := fun {z w a b} ha hb => by
    obtain ⟨F, F', c1, c2, e1, e2, w694113⟩ := w579272 h a b
    rw [← e1, ← e2]
    refine ⟨map_mem_closure₂ (f := fun y y' : E × (I → ℂ) => (y.1 + y'.1, F (y.2, y'.2)))
      (by fun_prop) ha hb ?_, map_mem_closure₂
        (f := fun y y' : E × (I → ℂ) => (y.1 - y'.1, F' (y.2, y'.2))) (by fun_prop) ha hb ?_⟩
    all_goals rintro ⟨z, _⟩ ⟨a, ha, c, rfl⟩ ⟨w, _⟩ ⟨b, hb, c', rfl⟩
    exacts [⟨_, add_mem ha hb, (w694113 c c' a b).1⟩, ⟨_, sub_mem ha hb, (w694113 c c' a b).2⟩]
  let K : AddSubgroup T :=
    { carrier := {a | (0, p a) ∈ closure Γ}
      zero_mem' := g1 G.zero_mem
      add_mem' := fun ha hb => by simpa using (g2 ha hb).1
      neg_mem' := fun ha => by simpa using (g2 (g1 G.zero_mem) ha).2 }
  obtain ⟨z₀, hz⟩ := h₀
  have w731638 : ∀ i k a, (z₀, p a) ∈ closure Γ → p a i ≠ 0 →
      (f i k).eval₂ (Pi.evalRingHom _ z₀) (p a k / p a i) = 0 := fun i k a ha hi => by
    have ci : ∀ l, ContinuousAt (fun y : E × (I → ℂ) => y.2 l) (z₀, p a) := fun l => by fun_prop
    refine isClosed_singleton.mem_of_frequently_of_tendsto ?_ (w663140 hW (f₁ i k)
      continuousAt_fst ((ci k).div₀ (ci i) hi) hz)
    refine ((mem_closure_iff_frequently.1 ha).and_eventually (((ci i).eventually_ne hi).and
      (continuousAt_fst.eventually (hW.mem_nhds hz)))).mono ?_
    rintro ⟨z, _⟩ ⟨⟨b, hb, c, rfl⟩, h1, h2⟩
    have := f₃ i k z b h2 hb (right_ne_zero_of_mul h1)
    rwa [← mul_div_mul_left _ _ (left_ne_zero_of_mul h1)] at this
  obtain ⟨n, n0, hn⟩ := w388672 h.ne (K := K) (fun a b => (par a b).1) (α z₀)
    (fun i k => ((f i k).map (Pi.evalRingHom _ z₀)).roots.toFinset) fun a ha i k hi => by
      rw [Multiset.mem_toFinset, mem_roots (f₂ i k _ hz), IsRoot, ← eval₂_eq_eval_map]
      exact w731638 i k _ (by simpa using (g2 ha (g1 (hα z₀))).1) hi
  have nn : ∀ z : E, (z, n • α ((n : ℂ)⁻¹ • z)) ∈ G := fun z => by
    have := nsmul_mem (hα ((n : ℂ)⁻¹ • z)) n
    rwa [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n0)] at this
  have sc : ∀ i (c : ℂ) (v : I → ℂ), c • v ≠ 0 → ((c • v) i)⁻¹ • c • v = (v i)⁻¹ • v :=
    fun i c v e => by
      rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev,
        inv_mul_cancel_right₀ (left_ne_zero_of_smul e)]
  have w130284 : ∀ i z, p (α z) i ≠ 0 → ContinuousAt (fun z => (p (α z) i)⁻¹ • p (α z)) z := by
    intro i z hi
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨v, v1, v2⟩ := (isCompact_sphere (0 : I → ℂ) 1).ultrafilter_le_nhds'
      (U.map fun w => ((‖p (α ((n : ℂ)⁻¹ • w))‖ : ℂ)⁻¹) • p (α ((n : ℂ)⁻¹ • w)))
      (mem_map.2 (Eventually.of_forall fun w => by simp [norm_smul, h.ne]))
    obtain ⟨a, c, rfl⟩ := cl.mem_of_tendsto v2 (.of_forall fun w => ⟨_, _, rfl⟩)
    have c0 : c ≠ 0 := by rintro rfl; simp at v1
    have v3 := Tendsto.const_smul v2 c⁻¹
    simp only [inv_smul_smul₀ c0, smul_smul] at v3
    have w490815 : ∀ k : ℕ, ∃ d : E → ℂ, Tendsto (fun w => d w • p (k • α ((n : ℂ)⁻¹ • w))) U
        (𝓝 (p (k • a))) := fun k => by
      induction k with
      | zero => exact ⟨fun _ => 1, by simp⟩
      | succ k ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨F, _, c1, -, e1, -, w694113⟩ := w579272 h (k • a) a
        choose d' hd' using fun w => (w694113 (d w) _ (k • α ((n : ℂ)⁻¹ • w)) (α ((n : ℂ)⁻¹ • w))).1
        refine ⟨d', ?_⟩
        simp only [succ_nsmul, ← hd', ← e1]
        exact (c1.tendsto _).comp (hd.prodMk_nhds v3)
    obtain ⟨d, hd⟩ := w490815 n
    have w269817 : ((n : ℂ)⁻¹ • z, p a) ∈ closure Γ := mem_closure_of_tendsto
      ((Tendsto.const_smul hU _).prodMk_nhds v3) (.of_forall fun w => ⟨_, hα _, _, rfl⟩)
    obtain ⟨e, he⟩ := (par (α z) (n • a)).2 (by
      have := hn (α _ - a) (show (0, _) ∈ closure Γ by
        simpa using (g2 (g1 (hα ((n : ℂ)⁻¹ • z))) w269817).2)
      simpa [smul_sub] using add_mem (w145165 (hα z) (nn z)) this)
    rw [he] at hi
    beta_reduce
    rw [he, sc _ _ _ (he ▸ h.ne _)]
    refine ((((continuous_apply i).continuousAt.inv₀ (right_ne_zero_of_mul hi)).smul
      continuousAt_id).tendsto.comp hd).congr' ((hd.eventually_ne (h.ne _)).mono fun w hw => ?_)
    obtain ⟨e', w681963⟩ := (par _ _).2 (w145165 (hα w) (nn w))
    beta_reduce
    rw [w681963, sc _ _ _ (w681963 ▸ h.ne _)]
    exact sc _ _ _ hw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (α z₀))
  have o : IsOpen {z | p (α z) i ≠ 0} := isOpen_iff_mem_nhds.2 fun z e =>
    ((((continuous_apply i).continuousAt.comp (w130284 i z e)).eventually_ne (y := 0)
      (by simpa using e)).mono fun w hw => by simpa using hw :)
  obtain ⟨W', w247127, w187560, ⟨z₁, w850106⟩, w392929⟩ : ∃ W' ⊆ W ∩ {z | p (α z) i ≠ 0}, IsOpen W' ∧ W'.Nonempty ∧
      ∀ k ∈ Finset.univ, DifferentiableOn ℂ (fun z => ((p (α z) i)⁻¹ • p (α z)) k) W' := by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => exact ⟨_, subset_rfl, hW.inter o, ⟨z₀, hz, hi⟩, by simp⟩
    | insert k s _ ih =>
      obtain ⟨W₁, a1, a2, ⟨y, a3⟩, w560602⟩ := ih
      obtain ⟨W₂, w747348, w583709, w462446, w810668⟩ := w836276 a2 (r := fun z => ((p (α z) i)⁻¹ • p (α z)) k)
        (fun z e => (continuous_apply k).continuousAt.comp (w130284 i z (a1 e).2)) _ (f i k) le_rfl
        (fun n => (f₁ i k n).mono fun z e => (a1 e).1) ⟨y, a3, f₂ i k y (a1 a3).1⟩
        fun z e => by simpa [div_eq_inv_mul] using f₃ i k z _ (a1 e).1 (hα z) (a1 e).2
      exact ⟨W₂, w747348.trans a1, w583709, w462446, Finset.forall_mem_insert .. |>.2
        ⟨w810668, fun k hk => (w560602 k hk).mono w747348⟩⟩
  obtain ⟨Φ, h1, h2⟩ := w796937 h
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (h.ne (α z₁ - α (x - z₁)))
  let q : E → I → ℂ := fun z k => Φ k i' ((p (α (z - (x - z₁))) i)⁻¹ • p (α (z - (x - z₁))),
    (1 : ℂ) • p (α (x - z₁)))
  have w087246 : ∀ z, q z = ((p (α (z - (x - z₁))) i)⁻¹ ^ 2 * p (α (z - (x - z₁)) - α (x - z₁)) i') •
      p (α (z - (x - z₁)) + α (x - z₁)) := fun z => funext fun k => by
    simp only [q, h2, Pi.smul_apply, smul_eq_mul]
    ring
  have w105579 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z := by
    have : ∀ᶠ z in 𝓝 x, z - (x - z₁) ∈ W' := (continuousAt_id.sub continuousAt_const).eventually
      (w187560.mem_nhds (by simpa using w850106))
    refine this.mono fun z e => differentiableAt_pi.2 fun k => (h1 k i' _).comp z (.prodMk
      (differentiableAt_pi.2 fun l => ?_) (differentiableAt_const _))
    exact ((w392929 l (Finset.mem_univ l)).differentiableAt (w187560.mem_nhds e)).comp z
      (differentiableAt_id.sub_const _)
  refine ⟨q, (w105579.and (w105579.self_of_nhds.continuousAt.eventually_ne (y := 0) ?_)).mono
    fun z e => ⟨e.1, fun a ha => ?_⟩⟩
  · rw [w087246, sub_sub_cancel]
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (w247127 w850106).2)) hi') (h.ne _)
  · obtain ⟨c, hc⟩ := (par _ _).2 (w145165 ha (by simpa using add_mem (hα (z - (x - z₁))) (hα (x - z₁))))
    have := e.2
    rw [w087246] at this ⊢
    exact ⟨c * _⁻¹, by rw [mul_smul, inv_smul_smul₀ (left_ne_zero_of_smul this), hc]⟩

end w239205.T
