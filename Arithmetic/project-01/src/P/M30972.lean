import Mathlib
import P.M16635
import P.M64909

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810099.w413376

open Filter Topology w211692.F w211692.w026710 w211692.F.w075704

noncomputable section

section w382447
variable {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ}
include hT

theorem w177320 (a : ℕ → ℂ) : w670009 T S fun m _ => a m := by
  simpa using w830794 N ℓ T hT S a _ (w409155 N ℓ T hT S).1

theorem w636511 {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, w670009 T S (f i)) :
    w670009 T S fun m x => ∑ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w177320 hT fun _ => 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using w709534 N ℓ T hT S _ _ (h i) ih

theorem w818969 {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, w670009 T S (f i)) :
    w670009 T S fun m x => ∏ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w177320 hT fun _ => 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using w647006 N ℓ T hT S _ _ (h i) ih

theorem w345819 {ι : Type} [Fintype ι] (u : ℕ → X N ℓ → ι → ℂ) (h : ∀ e, w670009 T S fun m x => u m x e)
    (P : ℕ → MvPolynomial ι ℂ) {δ : ℕ} (hP : ∀ m, (P m).totalDegree ≤ δ) :
    w670009 T S fun m x => MvPolynomial.eval (u m x) (P m) := by
  classical
  have h1 : ∀ m x, MvPolynomial.eval (u m x) (P m) = ∑ μ ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm
      fun _ : ι => δ), (P m).coeff μ * ∏ e, ∏ _i ∈ Finset.range (μ e), u m x e := fun m x => by
    simp only [Finset.prod_const, Finset.card_range]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun μ hμ => Finset.mem_Icc.mpr ⟨bot_le, fun e => ?_⟩) fun μ _ hμ => by
      rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
    exact ((MvPolynomial.monomial_le_degreeOf e hμ).trans (MvPolynomial.degreeOf_le_totalDegree _ e)).trans (hP m)
  simp only [h1]
  exact w636511 hT _ _ fun μ => w830794 N ℓ T hT S _ _ (w818969 hT _ _ fun e => w818969 hT _ _ fun _ => h e)

end w382447

theorem w462842 {N k : ℕ} {T : ℕ → ℝ} (hT : ∀ m, 1 ≤ T m) {S : v623521 N 0} {z : ℕ → Fin k → ℂ} {p : Fin k → ℂ}
    (hz : Tendsto z w947202 (𝓝 p)) (q : Fin k → Fin N) {F : (Fin k → ℂ) → ℂ} (hF : AnalyticAt ℂ F p) :
    w670009 T S fun m x => F fun j => z m j + x.1 (q j) := by
  refine ⟨⟨k, 0, fun m => z m - p, fun _ => Fin.elim0, Fin.elim0, fun _ j => j.elim0,
    tendsto_sub_nhds_zero_iff.mpr hz⟩, fun w => F fun j => p j + w.1 j + w.2.2 (q j),
    fun C => Eventually.of_forall fun m x _ => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT m)) _)).mpr fun j => j.elim0, ?_, fun _ => 1,
    fun _ => one_ne_zero, Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp [w478944.arg]⟩
  refine hF.comp_of_eq (AnalyticAt.pi fun j => (analyticAt_const.add ?_).add ?_) (funext fun j => by simp)
  · exact ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin k → ℂ)
      ((Fin 0 → ℂ) × (Fin N → ℂ)))).analyticAt _
  · exact ((ContinuousLinearMap.proj (q j)).comp ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin k → ℂ) _))).analyticAt _

variable {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ : ℝ) (T : ℕ → ℝ) (a : ℕ → Fin c → Fin k → ℂ)

abbrev w763651 : v827334 where
  K := k
  ι := Fin c × Fin e
  L := Fin c
  w287700 m d ζ := ζ ∈ Z ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * d (l, r)
  w161820 m d ζ := ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ (∀ u, |(d u : ℝ)| ≤ T m) ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)
  R l m ζ := MvPolynomial.C (∑ j, a m l j * ζ j) - ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)

theorem w992181 : (w763651 Z β ρ T a).v364617 := by
  have h : ∀ (l : Fin c) (w : ℂ) (d : Fin c × Fin e → ℂ), MvPolynomial.eval d (MvPolynomial.C w -
      ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)) = w - ∑ r, β r * d (l, r) :=
    fun l w d => by simp [MvPolynomial.eval_monomial]
  refine ⟨fun l m ζ => (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_C _).trans_le zero_le_one)
    (MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_monomial_le _ _).trans
      (by simp))), fun m d ζ h1 l => (h _ _ _).trans (sub_eq_zero.mpr (h1.2 l)),
    fun m d d' ζ ζ' h1 h2 h3 => ⟨h1.1, h1.2.1, h2.2.2.1, fun l => sub_eq_zero.mp ((h _ _ _).symm.trans (h3 l))⟩⟩

theorem w451520 (w512847 : w583172 Z) : w662694 (w763651 Z β ρ T a) T := by
  intro S g hT hR hB _ Pm δ hδ hP
  classical
  have w404670 : ∀ m, (T m : ℂ) ≠ 0 := fun m => by exact_mod_cast (zero_lt_one.trans_le (hT.2 m)).ne'
  have w857782 : ∀ m (η : ℝ), 0 < η → 1 ≤ T m ^ η := fun m η h => Real.one_le_rpow (hT.2 m) h.le
  have hρ : ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ j, ‖x.1 j‖ ≤ |ρ| := hR.mono fun m hm x hx j =>
    ((norm_le_pi_norm _ j).trans (hm x hx).1.2.1).trans (le_abs_self ρ)
  obtain ⟨w417231, ⟨q⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin k)
  let φ : Fin w417231 → ℕ → X k 0 → ℂ := fun i m x => Sum.elim (fun u => (g m x u : ℂ) / T m) x.1 (q.symm i)
  obtain ⟨S', x0, η, hS, hB', hη, h0, h1⟩ := w211692.GL.w346867.w086550 w211692.F.w921727.w207411
    w211692.F.w921727.w872669 _ T hT S w417231 φ (fun i η hη => ⟨1 + |ρ|, (hR.and hρ).mono fun m hm =>
      ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (w857782 m η hη))
        obtain ⟨u | j, rfl⟩ := q.surjective i <;> simp only [φ, Equiv.symm_apply_apply, sub_zero]
        · refine le_add_of_le_of_nonneg ?_ (abs_nonneg ρ)
          rw [Sum.elim_inl, norm_div, Complex.norm_intCast, Complex.norm_real]
          exact div_le_one_of_le₀ (((hm.1 x hx).1.2.2.1 u).trans (le_abs_self _)) (norm_nonneg _)
        · exact le_add_of_nonneg_of_le zero_le_one (hm.2 x hx j)⟩⟩) hB
  have hR' := w758804 hR hS
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : Fin k → ℂ) ρ).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun m => (x0 m).1) (le_principal_iff.mpr ((h0.and hR').mono fun m hm =>
      mem_closedBall_zero_iff.mpr (hm.2 _ hm.1).1.2.1))
  replace hp : Tendsto (fun m => (x0 m).1) w947202 (𝓝 p) := hp
  obtain ⟨N, F, hF, hU⟩ := w512847 p
  have h2 : ∀ᶠ m in w947202, ∀ x ∈ S' m, ‖fun i => φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η) :=
    (eventually_all.mpr h1).mono fun m hm x hx => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT.2 m)) _)).mpr fun i => hm i x hx
  have h3 : ∀ᶠ m in w947202, ∀ x ∈ S' m, (∀ i, F i x.1 = 0) ∧ ∀ᶠ ζ in 𝓝 x.1, (∀ i, F i ζ = 0) → ζ ∈ Z := by
    obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp hU
    filter_upwards [eventually_all.mpr h1, hR', Metric.tendsto_nhds.mp hp _ (half_pos hε),
      ((tendsto_rpow_neg_atTop hη).comp hT.1).eventually_lt_const (half_pos hε)] with m e1 e2 w694113 w033666 x hx
    refine hU (((dist_triangle _ (x0 m).1 _).trans_lt (add_lt_add ((dist_pi_lt_iff (half_pos hε)).mpr
      fun j => ?_) w694113)).trans_eq (add_halves ε)) (e2 x hx).1.1
    simpa [φ, dist_eq_norm] using (e1 (q (.inr j)) x hx).trans_lt w033666
  obtain ⟨w173738, ⟨r⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin c ⊕ Fin N)
  let w443908 : ℕ → X w417231 0 → Fin c × Fin e → ℂ := fun m y u => g m (x0 m) u + T m * y.1 (q (.inl u))
  let w676561 : ℕ → X w417231 0 → Fin k → ℂ := fun m y j => (x0 m).1 j + y.1 (q (.inr j))
  let f : (Fin c × Fin e) ⊕ Fin c ⊕ Fin N → ℕ → X w417231 0 → ℂ := Sum.elim
    (fun u m y => MvPolynomial.eval (w443908 m y) (Pm u m)) (Sum.elim
      (fun l m y => ∑ j, a m l j * w676561 m y j + -1 * ∑ s, β s * w443908 m y (l, s)) fun i m y => F i (w676561 m y))
  let emb : ℕ → X k 0 → X w417231 0 := fun m x => (fun i => φ i m x - φ i m (x0 m), 0)
  have hg : ∀ m x, w443908 m (emb m x) = w519884 (g m x) := fun m x => funext fun u => by
    have := w404670 m
    simp only [w443908, emb, φ, w519884, Equiv.symm_apply_apply, Sum.elim_inl]; field_simp; ring
  have hz : ∀ m x, w676561 m (emb m x) = x.1 := fun m x => funext fun j => by simp [w676561, emb, φ]
  have im : ∀ {P : ℕ → X w417231 0 → Prop}, w662836 S' (fun m x => P m (emb m x)) →
      w662836 (v514832.w715144 (M := w763651 Z β ρ T a) ⟨w417231, 0, 0, w173738, emb, w443908, w676561, fun i => f (r.symm i), fun _ => 0,
        fun u => q (.inl u), fun m => g m (x0 m), Fin.elim0⟩ S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hy
    exact hm x hx
  refine ⟨S', ⟨w417231, 0, 0, w173738, emb, w443908, w676561, fun i => f (r.symm i), fun _ => 0, fun u => q (.inl u),
    fun m => g m (x0 m), Fin.elim0⟩, hS, hB', fun m x _ y _ h => ?_, ⟨η, hη, im h2⟩, fun i => ?_, fun i => im ?_,
    fun u => ⟨r (.inl u), fun m y => by simp [f]⟩, fun m x _ => hg m x, fun m x _ => hz m x,
    fun u v h => Sum.inl_injective (q.injective h), fun _ _ _ => rfl,
    ⟨0, .of_forall fun m => ⟨(x0 m).1, (LinearMap.funLeft ℂ ℂ fun j => q (.inr j)).comp (LinearMap.fst ℂ _ _),
      fun _ => rfl, fun y => ?_⟩⟩, fun _ _ => Subsingleton.elim _ _, ?_,
    fun κ h => absurd (Subsingleton.elim _ _) h, le_rfl, .of_forall fun _ _ _ _ _ => rfl,
    fun _ => ⟨0, .of_forall fun m y y' => (pi_norm_le_iff_of_nonneg (by rw [Real.rpow_zero]; positivity)).mpr
      fun j => j.elim0⟩,
    im (h3.mono fun m hm x hx => ?_), .of_forall fun m y _ => .of_forall fun y' _ _ h4 h5 => ?_⟩
  · exact Prod.ext ((hz m x).symm.trans ((congrArg (w676561 m) h).trans (hz m y))) (Subsingleton.elim _ _)
  · have g1 := fun S u => w709534 w417231 0 T hT.1 S _ _ (w177320 hT.1 fun m => (g m (x0 m) u : ℂ))
      (w830794 w417231 0 T hT.1 S (fun m => T m) _ ((w409155 w417231 0 T hT.1 S).2 (q (.inl u))))
    show w670009 T _ (f (r.symm i))
    rcases r.symm i with u | l | i
    · exact w345819 hT.1 w443908 (g1 _) _ (hδ u)
    · exact w709534 w417231 0 T hT.1 _ _ _ (w636511 hT.1 _ _ fun j => w830794 w417231 0 T hT.1 _ _ _
        (w709534 w417231 0 T hT.1 _ _ _ (w177320 hT.1 _) ((w409155 w417231 0 T hT.1 _).2 _)))
        (w830794 w417231 0 T hT.1 _ (fun _ => -1) _ (w636511 hT.1 _ _ fun s =>
          w830794 w417231 0 T hT.1 _ (fun _ => β s) _ (g1 _ _)))
    · exact w462842 hT.2 hp _ (hF i)
  · show w662836 S' fun m x => f (r.symm i) m (emb m x) = 0
    rcases r.symm i with u | l | i <;> simp only [f, Sum.elim_inl, Sum.elim_inr, hg, hz]
    · exact w758804 (hP u) hS
    · exact hR'.mono fun m hm x hx => by simp [(hm x hx).1.2.2.2 l, w519884]
    · exact h3.mono fun m hm x hx => (hm x hx).1 i
  · rw [Real.rpow_zero, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (norm_le_pi_norm y.1 _).trans (norm_fst_le y)
  · rw [show w211692.GL.Loc T S = ⊤ from eq_top_iff.mpr fun μ _ η hη => ⟨∑ j, |(μ j : ℝ)| * |ρ|,
      hρ.mono fun m hm => ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (w857782 m η hη))
        rw [sub_zero]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hm x hx j)) (abs_nonneg _)))⟩⟩]
    simp
  · have g1 : Tendsto (w676561 m) (𝓝 (emb m x)) (𝓝 x.1) := Continuous.tendsto' (by fun_prop) _ _ (hz m x)
    refine (g1.eventually (hm x hx).2).mono fun y hy h4 _ => ⟨hy fun i => ?_, fun l => ?_⟩
    · simpa [f] using h4 (r (.inr (.inr i)))
    · simpa [f, add_neg_eq_zero] using h4 (r (.inr (.inl l)))
  · refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    obtain ⟨u | j, rfl⟩ := q.surjective i
    · exact mul_left_cancel₀ (w404670 m) (add_left_cancel (congrFun h4 u))
    · exact add_left_cancel (congrFun h5 j)

theorem w656168 : w715211 := by
  intro k c e Z β ρ ε w512847 hε
  classical
  by_contra w713276
  push Not at w713276
  choose T hT a w421579 w935674 hc hA using fun m : ℕ => w713276 m
  choose G hG using fun m ζ h => (w935674 m ζ h).2.2
  refine w801354 w211692.GL.w875832.w779200 w371656.w185772 w371656.w954991 w371656.w245799
    w125321.w265102 w125321.w542957 w125321.w455643 w371656.w080237 w371656.w738067
    w125321.w284948 w125321.w890549 _ (fun m => max (T m) m) (w992181 Z β ρ _ a) w211692.v527048.w526903
    w211692.B.v232118.w419360 w921727.w207411 w921727.w872669 (w451520 Z β ρ _ a w512847)
    (fun m => (w421579 m).image fun z => (z, 0)) (fun m x => if h : x.1 ∈ w421579 m then G m x.1 h else 0)
    ⟨tendsto_atTop_mono (fun m => le_max_right _ _) (tendsto_natCast_atTop_atTop.mono_left
      Nat.hyperfilter_le_atTop), fun m => (hT m).trans (le_max_left _ _)⟩
    (.of_forall fun m x hx => ?_) ⟨min ε 1, lt_min hε one_pos, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simp only [dif_pos hz]
    exact ⟨⟨(w935674 m z hz).1, (w935674 m z hz).2.1, fun u => ((hG m z hz).1 u).trans (le_max_left _ _),
      (hG m z hz).2⟩, hA m z hz⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono Nat.hyperfilter_le_atTop] with m hm
    rw [Finset.card_image_of_injective _ fun z w h => (Prod.ext_iff.mp h).1]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 ≤ T m ^ ε := Real.one_le_rpow (hT m) hε.le
    refine le_trans ?_ (hc m).le
    rcases le_total (T m) (m : ℝ) with h | h
    · rw [max_eq_right h]
      exact ((Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)).trans_eq (Real.rpow_one _)).trans
        (le_mul_of_one_le_right (by linarith) h1)
    · rw [max_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le (hT m) (min_le_left _ _)).trans
        (le_mul_of_one_le_left (by linarith) hm1)

theorem w740174 : ∀ E, v739701 E := by
  intro E n w413139 p
  let w018474 : ((Fin n → ℂ) → ℂ) → Prop := fun g => ∃ w : (Fin n → ℂ) → ℂ, AnalyticAt ℂ w p ∧
    AnalyticAt ℂ (fun ζ => w ζ * g ζ) p ∧ ∀ ζ, (∀ i, ζ i ∉ E.L.lattice) → w ζ ≠ 0
  have hp : ∀ i, AnalyticAt ℂ (fun ζ : Fin n → ℂ => ζ i) p := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have h1 : ∀ (f : ℂ → ℂ) (i : Fin n), Meromorphic f → AnalyticOnNhd ℂ f E.L.latticeᶜ → w018474 fun ζ => f (ζ i) := by
    intro f i h h'
    by_cases hi : p i ∈ E.L.lattice
    · obtain ⟨k, hk⟩ := h (p i)
      exact ⟨fun ζ => (ζ i - p i) ^ k, ((hp i).sub analyticAt_const).pow k, hk.comp_of_eq (hp i) rfl,
        fun ζ hζ => pow_ne_zero _ (sub_ne_zero.mpr fun e => hζ i (e ▸ hi))⟩
    · exact ⟨fun _ => 1, analyticAt_const, analyticAt_const.mul ((h' _ hi).comp_of_eq (hp i) rfl),
        fun _ _ => one_ne_zero⟩
  have h2 : ∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ,
      w018474 fun ζ => MvPolynomial.aeval (Sum.elim (fun i => v617636 E (ζ i)) fun i => v325544 E (ζ i)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨fun _ => 1, analyticAt_const, by simpa using analyticAt_const, fun _ _ => one_ne_zero⟩
    | add G H hG hH =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, w747348, w583709, w462446⟩ := hH
      refine ⟨w * v, a1.mul w747348, ((a2.mul w747348).add (a1.mul w583709)).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (w462446 ζ h)⟩
      simp only [Pi.add_apply, Pi.mul_apply, map_add]; ring
    | mul_X G i hG =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, w747348, w583709, w462446⟩ : w018474 fun ζ => Sum.elim (fun i => v617636 E (ζ i)) (fun i => v325544 E (ζ i)) i := by
        rcases i with i | i
        · exact h1 (v617636 E) i (fun z => (E.L.meromorphic_weierstrassP z).add (.const _ _))
            (E.L.analyticOnNhd_weierstrassP.add analyticOnNhd_const)
        · exact h1 (v325544 E) i (fun z => (E.L.meromorphic_derivWeierstrassP z).div (.const _ _))
            E.L.analyticOnNhd_derivWeierstrassP.div_const
      refine ⟨w * v, a1.mul w747348, (a2.mul w583709).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (w462446 ζ h)⟩
      simp only [Pi.mul_apply, map_mul, MvPolynomial.aeval_X]; ring
  choose w _ h3 h4 using h2
  refine ⟨_, _, fun i => h3 (w413139.equivFin.symm i), .of_forall fun ζ hζ =>
    ⟨fun i => mul_eq_zero_of_right _ (hζ.2 _ (w413139.equivFin.symm i).2), ?_⟩⟩
  refine (eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    (E.L.isClosed_lattice.isOpen_compl.mem_nhds (hζ.1 i))).mono fun ζ' h5 w911673 => ⟨h5, fun G hG => ?_⟩
  have h7 := w911673 (w413139.equivFin ⟨G, hG⟩)
  rw [Equiv.symm_apply_apply] at h7
  exact (mul_eq_zero.mp h7).resolve_left (h4 G ζ' h5)

end

end w810099.w413376
