import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w105176
open Polynomial Filter Topology Function Set
open scoped Classical Nat Real
variable {d k : ℕ}

theorem w305471 {P : ℂ[X]} (h : P.degree = d) (d0 : d ≠ 0) (y : ℂ) : ∃ z ∈ P.roots.toFinset, ‖y - z‖ ^ d ≤ ‖P.eval y / P.coeff d‖ := by
  obtain rfl := natDegree_eq_of_degree_eq_some h
  have c := IsAlgClosed.card_roots_eq_natDegree (p := P)
  obtain ⟨z, m, l⟩ := P.roots.toFinset.exists_min_image (‖y - ·‖₊) (Multiset.toFinset_nonempty.2 fun e => d0 (by simp [← c, e]))
  refine ⟨z, m, ?_⟩
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, coeff_natDegree, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.2 fun e => d0 (by simp [e]))]
  have := Multiset.pow_card_le_prod (s := (P.roots.map (y - ·)).map nnnormHom) (a := ‖y - z‖₊) (by
    simp only [Multiset.forall_mem_map_iff]; exact fun x m => l x (Multiset.mem_toFinset.2 m))
  rw [← map_multiset_prod, Multiset.card_map, Multiset.card_map, c] at this
  exact_mod_cast this
theorem w496204 {P : ℂ[X]} (h : P.degree = d) {r : Fin k → ℂ} (i : Injective r) (e : Finset.univ.image r = P.roots.toFinset) :
    ∑ j, P.rootMultiplicity (r j) = d := by
  rw [← Finset.sum_image (f := fun y => P.rootMultiplicity y) i.injOn, e, ← natDegree_eq_of_degree_eq_some h,
    ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq]
  simp only [count_roots]
theorem v807956 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {P : E → ℂ[X]} {x₀ : E}
    (hA : ∀ i, AnalyticAt ℂ (fun x => (P x).coeff i) x₀) (hD : ∀ᶠ x in 𝓝 x₀, (P x).degree = d ∧ (P x).roots.toFinset.card = k) :
    ∃ r : E → Fin k → ℂ, AnalyticAt ℂ r x₀ ∧ ∀ᶠ x in 𝓝 x₀, Injective (r x) ∧ {Y | (P x).eval Y = 0} = range (r x) := by
  have w464246 : ∀ j Y, AnalyticAt ℂ (fun p : E × ℂ => (derivative^[j] (P p.1)).eval p.2) (x₀, Y) := fun j Y =>
    (Finset.analyticAt_fun_sum (Finset.range (d + 1)) fun i _ => ((analyticAt_const (v := ((i + j).descFactorial j : ℂ))).mul
      ((hA (i + j)).comp_of_eq analyticAt_fst rfl)).mul (analyticAt_snd.pow i)).congr ((continuousAt_fst.eventually hD).mono fun p h => by
        simp only
        rw [eval_eq_sum_range' (n := d + 1) ((natDegree_iterate_derivative _ _).trans_lt (by
          rw [natDegree_eq_of_degree_eq_some h.1]; omega))]
        simp [coeff_iterate_derivative])
  have nz : ∀ {Q : ℂ[X]}, Q.degree = d → Q ≠ 0 := fun h e => by simp [e] at h
  obtain ⟨h0, h1⟩ := hD.self_of_nhds
  let y : Fin k → ℂ := fun i => ((Finset.equivFinOfCardEq h1).symm i).1
  have yi : Injective y := Subtype.val_injective.comp (Equiv.injective _)
  have w258636 : ∀ i, y i ∈ (P x₀).roots.toFinset := fun i => Subtype.prop _
  have yr : ∀ i, (P x₀).IsRoot (y i) := fun i => isRoot_of_mem_roots (Multiset.mem_toFinset.1 (w258636 i))
  have d0 : Fin k → d ≠ 0 := fun i e => by simpa [h0, e] using degree_pos_of_root (nz h0) (yr i)
  have im : ∀ {s : Finset ℂ} {r : Fin k → ℂ}, s.card = k → Injective r → (∀ i, r i ∈ s) → Finset.univ.image r = s := fun c i m =>
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun j _ => m j) (by simp [c, Finset.card_image_of_injective _ i])
  choose! r r1 r2 using fun x i (h : (P x).degree = d) => w305471 h (d0 i) (y i)
  have t : ∀ i, Tendsto (r · i) (𝓝 x₀) (𝓝 (y i)) := fun i => Metric.tendsto_nhds.2 fun ε e => by
    have := (((w464246 0 (y i)).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).div (hA d).continuousAt
      (coeff_ne_zero_of_eq_degree h0)).norm.eventually_lt (continuousAt_const (y := ε ^ d)) (by simpa [(yr i).eq_zero] using pow_pos e d)
    filter_upwards [this, hD] with x a b
    rw [dist_eq_norm']
    exact lt_of_pow_lt_pow_left₀ d e.le ((r2 x i b.1).trans_lt a)
  have t2 : ∀ i, Tendsto (fun x => (x, r x i)) (𝓝 x₀) (𝓝 (x₀, y i)) := fun i => tendsto_id.prodMk_nhds (t i)
  have inj : ∀ᶠ x in 𝓝 x₀, Injective (r x) := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n : i ≠ j =>
    ((t i).sub (t j)).eventually_ne (sub_ne_zero.2 (yi.ne n))).mono fun x h i j e => by_contra fun n => h i j n (sub_eq_zero.2 e)
  have c : ∀ i, (derivative^[(P x₀).rootMultiplicity (y i)] (P x₀)).eval (y i) ≠ 0 := fun i e =>
    (lt_rootMultiplicity_of_isRoot_iterate_derivative (nz h0) fun m l => l.lt_or_eq.elim
      isRoot_iterate_derivative_of_lt_rootMultiplicity fun q => q ▸ e).false
  have mu : ∀ᶠ x in 𝓝 x₀, ∀ i, (P x).rootMultiplicity (r x i) = (P x₀).rootMultiplicity (y i) := by
    filter_upwards [eventually_all.2 fun i => ((w464246 _ (y i)).continuousAt.tendsto.comp (t2 i)).eventually_ne (c i), inj, hD] with x a b h i
    exact (Finset.sum_eq_sum_iff_of_le fun j _ => not_lt.1 fun l => a j (isRoot_iterate_derivative_of_lt_rootMultiplicity l)).1
      ((w496204 h.1 b (im h.2 b fun j => r1 x j h.1)).trans (w496204 h0 yi (im h1 yi w258636)).symm) i (Finset.mem_univ i)
  refine ⟨r, analyticAt_pi_iff.2 fun i => ?_, (inj.and hD).mono fun x h => ⟨h.1, Set.ext fun Y => ?_⟩⟩
  · obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos (nz h0)).2 (yr i)).ne'
    have c := c i
    rw [e, iterate_succ_apply'] at c
    have a := (w464246 m (y i)).contDiffAt (n := ⊤)
    have w136914 : (fderiv ℂ (fun p : E × ℂ => (derivative^[m] (P p.1)).eval p.2) (x₀, y i) ∘L .inr ℂ E ℂ).IsInvertible :=
      ⟨_, (((derivative^[m] (P x₀)).hasDerivAt (y i)).hasFDerivAt_equiv c).unique
        ((w464246 m (y i)).differentiableAt.hasFDerivAt.comp (y i) (hasFDerivAt_prodMk_right x₀ (y i)))⟩
    refine (a.contDiffAt_implicitFunction (by simp) w136914).analyticAt.congr ?_
    filter_upwards [(t2 i).eventually (a.eventually_apply_eq_iff_implicitFunction (by simp) w136914), mu] with x p q
    exact p.1 ((isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [q, e]; omega)).eq_zero.trans
      (isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [e]; omega)).eq_zero.symm)
  · simpa [nz h.2.1] using (Finset.ext_iff.1 (im h.2.2 h.1 fun j => r1 x j h.2.1) Y).symm

variable {A : Type} [TopologicalSpace A]
theorem w059037 {f : A → ℂ} {r : A → Fin k → ℂ} {a : A} {i : Fin k} (c : ContinuousAt f a) (c' : ContinuousAt r a) (j : Injective (r a))
    (m : ∀ᶠ b in 𝓝 a, f b ∈ range (r b)) (e : r a i = f a) : ∀ᶠ b in 𝓝 a, r b i = f b := by
  filter_upwards [m, eventually_all.2 fun l => eventually_all.2 fun n : l ≠ i =>
    ((continuousAt_pi.1 c' l).sub c).eventually_ne (sub_ne_zero.2 (e ▸ j.ne n))] with b ⟨l, p⟩ q
  rwa [show l = i from by_contra fun n => q l n (sub_eq_zero.2 p)] at p
variable {Z : A → Set ℂ} (h : ∀ a, ∃ r : A → Fin k → ℂ, ∀ᶠ b in 𝓝 a, ContinuousAt r b ∧ Injective (r b) ∧ Z b = range (r b))
include h
theorem w511153 : IsCoveringMap fun e : {p : A × ℂ // p.2 ∈ Z p.1} => e.1.1 := fun a => by
  obtain ⟨r, hr⟩ := h a
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 hr
  choose w899098 hx using fun e : (fun e : {p : A × ℂ // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => (u _ e.2).2.2.le e.1.2
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin k) ⟨inferInstance, U, m, o, o.preimage (by fun_prop),
    ⟨⟨fun e => (⟨_, e.2⟩, w899098 e), fun q => ⟨⟨(q.1, r q.1 q.2), (u _ q.1.2).2.2.ge ⟨_, rfl⟩⟩, q.1.2⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (hx e))), fun q => Prod.ext rfl ((u _ q.1.2).2.1 (hx ⟨⟨(q.1, r q.1 q.2), _⟩, q.1.2⟩))⟩,
    Continuous.prodMk (by fun_prop) ((IsLocallyConstant.iff_eventually_eq _).2 fun e => ?_).continuous,
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_prod_of_discrete_right.2 fun i =>
      continuous_iff_continuousAt.2 fun x => (continuousAt_pi.1 (u _ x.2).1 i).comp continuousAt_subtype_val)) _) _⟩, fun _ => rfl⟩
  exact (w059037 (f := fun e : (fun e : {p : A × ℂ // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => e.1.1.2) (r := fun e => r e.1.1.1) (by fun_prop)
    ((u _ e.2).1.comp_of_eq (by fun_prop) rfl) (u _ e.2).2.1 (.of_forall fun e => ⟨_, hx e⟩) (hx e)).mono
      fun e' q => (u _ e'.2).2.1 ((hx e').trans q.symm)
theorem w672876 [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] : ∃ s : A → Fin k → ℂ, Continuous s ∧
    (∀ a, Injective (s a) ∧ Z a = range (s a)) ∧ ∀ T : A → A, Continuous T → (∀ a, Z (T a) = Z a) → ∀ a, s (T^[k !] a) = s a := by
  have un : ∀ f g : A → ℂ, Continuous f → Continuous g → (∀ a, f a ∈ Z a) → (∀ a, g a ∈ Z a) → ∀ a, f a = g a → f = g :=
    fun f g c c' m m' a e => funext fun b => congrArg (·.1.2) (congrFun ((w511153 h).eq_of_comp_eq (g₁ := fun a => ⟨(a, f a), m a⟩)
      (g₂ := fun a => ⟨(a, g a), m' a⟩) (by fun_prop) (by fun_prop) rfl a (Subtype.ext (Prod.ext rfl e))) b)
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  choose r hr using fun a => (h a).imp fun _ h => h.self_of_nhds.2
  choose F w459039 w367924 using fun i => ((w511153 h).existsUnique_continuousMap_lifts (.id A) a₀ ⟨(a₀, r a₀ a₀ i), (hr a₀).2.ge ⟨i, rfl⟩⟩ rfl).exists
  have m : ∀ i a, (F i a).1.2 ∈ Z a := fun i a => (congrArg Z (congrFun (w367924 i) a)).le (F i a).2
  have c : ∀ i, Continuous fun a => (F i a).1.2 := fun i => by fun_prop
  have s : ∀ a, Injective (fun i => (F i a).1.2) ∧ Z a = range fun i => (F i a).1.2 := fun a => by
    have j : Injective fun i => (F i a).1.2 := fun i j e => (hr a₀).1 (by simpa [w459039] using congrFun (un _ _ (c i) (c j) (m i) (m j) a e) a₀)
    exact ⟨j, (eq_of_subset_of_ncard_le (range_subset_iff.2 (m · a)) (by
      rw [(hr a).2, ncard_range_of_injective j, ncard_range_of_injective (hr a).1]) ((hr a).2 ▸ finite_range _)).symm⟩
  refine ⟨fun a i => (F i a).1.2, continuous_pi c, s, fun T t z a => ?_⟩
  choose σ hσ using fun i => (s a₀).2.le ((z a₀).le (m i (T a₀)))
  have e := fun i => congrFun (un _ _ (c (σ i)) ((c i).comp t) (m _) (fun a => (z a).le (m i _)) a₀ (hσ i))
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun i j q => (s (T a₀)).1 ((hσ i).symm.trans (q ▸ hσ j)))
  have it : ∀ n a i, (F i (T^[n] a)).1.2 = (F ((τ ^ n) i) a).1.2 := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun a i => by rw [iterate_succ_apply, ih, pow_succ']; exact (e _ a).symm
  refine funext fun i => (it _ a i).trans ?_
  rw [show k ! = Fintype.card (Equiv.Perm (Fin k)) by simp [Fintype.card_perm], pow_card_eq_one]; rfl

omit h
open Complex in
theorem v852754 (a : ℕ) {ρ : ℝ} (P : (Fin a → ℂ) → ℂ[X]) (w873201 : 0 < ρ)
    (hA : ∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ ^ d !})
    (hD : ∀ x, (∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ ^ d !) → (P x).degree = d ∧ (P x).roots.toFinset.card = k) :
    ∃ r : (Fin a → ℂ) → Fin k → ℂ, ∀ w, (∀ j, w j ≠ 0 ∧ ‖w j‖ < ρ) → AnalyticAt ℂ r w ∧
      Injective (r w) ∧ {Y | (P (w ^ d !)).eval Y = 0} = range (r w) := by
  have op : ∀ (t : ℝ) (x : Fin a → ℂ), (∀ j, x j ≠ 0 ∧ ‖x j‖ < t) → ∀ᶠ y in 𝓝 x, ∀ j, y j ≠ 0 ∧ ‖y j‖ < t := fun t x m =>
    eventually_all.2 fun j => ((continuousAt_apply j x).eventually_ne (m j).1).and
      ((continuousAt_apply j x).norm.eventually_lt continuousAt_const (m j).2)
  have lc := fun x m => v807956 (fun i => hA i x m) ((op _ x m).mono hD)
  let c : (Fin a → ℂ) → Fin a → ℂ := fun z j => (ρ ^ d ! * Real.exp (-Real.exp (z j).re) : ℝ) * exp ((z j).im * I)
  have cc : Continuous c := by fun_prop
  have cm : ∀ z j, c z j ≠ 0 ∧ ‖c z j‖ < ρ ^ d ! := fun z j => by
    have : ‖c z j‖ = ρ ^ d ! * Real.exp (-Real.exp (z j).re) := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨norm_pos_iff.1 (this ▸ by positivity), this ▸ mul_lt_of_lt_one_right (by positivity)
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.exp_pos _)))⟩
  obtain ⟨s, s1, s2, w624511⟩ := w672876 (Z := fun z => {Y | (P (c z)).eval Y = 0}) (k := k) fun z => by
    obtain ⟨r, r1, r2⟩ := lc _ (cm z)
    exact ⟨r ∘ c, (cc.continuousAt.eventually (r1.eventually_continuousAt.and r2)).mono fun b q => ⟨q.1.comp cc.continuousAt, q.2⟩⟩
  obtain ⟨q, hq⟩ : k ! ∣ d ! := Nat.factorial_dvd_factorial ((hD _ (cm 0)).2.ge.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans_eq (natDegree_eq_of_degree_eq_some (hD _ (cm 0)).1))))
  let L : (Fin a → ℝ) → (Fin a → ℂ) → Fin a → ℂ := fun θ w j => (Real.log (-Real.log ((‖w j‖ / ρ) ^ d !)) : ℝ) + (d ! * θ j : ℝ) * I
  have w855738 : ∀ θ θ' w, (∀ j, exp (θ' j * I) = exp (θ j * I)) → s (L θ' w) = s (L θ w) := fun θ θ' w e => by
    choose n hn using fun j => exp_eq_exp_iff_exists_int.1 (e j)
    rw [← w624511 (· + fun j => ((q * n j : ℤ) : ℂ) * (2 * π * I)) (by fun_prop) (fun z => by
      have : c (z + fun j => ((q * n j : ℤ) : ℂ) * (2 * π * I)) = c z := funext fun j => by
        have := exp_int_mul_two_pi_mul_I (q * n j)
        simp [c, add_mul, exp_add, mul_assoc] at this ⊢
        exact .inl this
      simp only [this]) (L θ w), add_right_iterate_apply]
    refine congrArg s (funext fun j => ?_)
    simp only [L, Pi.add_apply, Pi.smul_apply, add_assoc, add_right_inj]
    rw [hq, nsmul_eq_mul]; push_cast
    linear_combination (k ! * q : ℂ) * hn j
  have lt : ∀ u : ℂ, u ≠ 0 ∧ ‖u‖ < ρ → 0 < (‖u‖ / ρ) ^ d ! ∧ 0 < -Real.log ((‖u‖ / ρ) ^ d !) := fun u m =>
    have := pow_pos (div_pos (norm_pos_iff.2 m.1) w873201) d !
    ⟨this, neg_pos.2 (Real.log_neg this (pow_lt_one₀ (by positivity) ((div_lt_one w873201).2 m.2) d.factorial_ne_zero))⟩
  have ce : ∀ w, (∀ j, w j ≠ 0 ∧ ‖w j‖ < ρ) → c (L (fun j => arg (w j)) w) = w ^ d ! := fun w m => funext fun j => by
    simp only [c, L, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add, Real.exp_log (lt _ (m j)).2,
      neg_neg, Real.exp_log (lt _ (m j)).1, Pi.pow_apply]
    rw [← mul_pow, mul_div_cancel₀ _ w873201.ne', ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul, ofReal_pow, ← mul_pow,
      norm_mul_exp_arg_mul_I]
  refine ⟨fun w => s (L (fun j => arg (w j)) w), fun w m => ⟨analyticAt_pi_iff.2 fun i => ?_, (s2 _).1, ce w m ▸ (s2 _).2⟩⟩
  have w130284 : ContinuousAt (fun u => s (L (fun j => arg (u j)) u)) w := (s1.continuousAt.comp (f := fun u => L (fun j => arg (w j) + arg (u j / w j)) u)
    (continuousAt_pi.2 fun j => by
      have := (continuousAt_arg (x := w j / w j) (by simp [(m j).1])).comp_of_eq ((continuousAt_apply j w).div_const (w j)) rfl
      refine .add (continuous_ofReal.continuousAt.comp (.log (.neg (.log (((continuousAt_apply j w).norm.div_const ρ).pow _) (lt _ (m j)).1.ne')) (lt _ (m j)).2.ne'))
        (.mul (continuous_ofReal.continuousAt.comp (continuousAt_const.mul (continuousAt_const.add this))) continuousAt_const))).congr
    ((op _ w m).mono fun u p => w855738 _ _ u fun j => mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (p j).1)) (by
      have e : u j = w j * (u j / w j) := (mul_div_cancel₀ _ (m j).1).symm
      rw [norm_mul_exp_arg_mul_I, ofReal_add, add_mul, exp_add, congrArg norm e, norm_mul, ofReal_mul, mul_mul_mul_comm,
        norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, ← e]))
  obtain ⟨r, r1, r2⟩ := lc (w ^ d !) (ce w m ▸ cm _)
  have w857491 : AnalyticAt ℂ (fun u : Fin a → ℂ => u ^ d !) w := analyticAt_id.pow _
  have mm := ((w857491.continuousAt.eventually r2).and (op _ w m)).mono fun u p =>
    show s (L (fun j => arg (u j)) u) i ∈ range (r (u ^ d !)) from p.1.2.le (ce u p.2 ▸ (s2 _).2.ge ⟨i, rfl⟩)
  obtain ⟨l, e⟩ := mm.self_of_nhds
  exact (analyticAt_pi_iff.1 (r1.comp_of_eq w857491 rfl) l).congr
    (w059037 (continuousAt_pi.1 w130284 i) (r1.comp_of_eq w857491 rfl).continuousAt r2.self_of_nhds.1 mm e)

end w399838.v999912.w105176
