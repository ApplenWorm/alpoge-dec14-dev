import Mathlib
set_option autoImplicit false

namespace w249175.P.w461073
open Set Filter Topology Metric MvPolynomial CategoryTheory AlgebraicGeometry
variable {ι σ : Type} [Fintype ι]

theorem w979629 {B : Set (ι → ℂ)} (o : IsOpen B) (c : Convex ℝ B) {f : (ι → ℂ) → ℂ} (d : DifferentiableOn ℂ f B) {a b : ι → ℂ} (ha : a ∈ B) (z : ∀ᶠ x in 𝓝 a, f x = 0) (hb : b ∈ B) : f b = 0 := by
  let l : ℂ → ι → ℂ := fun t => a + t • (b - a)
  have dl : Differentiable ℂ l := (differentiable_id.smul_const _).const_add a
  have w702372 : l 0 = a := by simp [l]
  have l1 : l 1 = b := by simp [l]
  have cS : Convex ℝ (l ⁻¹' B) := fun s hs t ht α β hα hβ h => by
    have e : l (α • s + β • t) = α • l s + β • l t := by
      funext k
      have : (α : ℂ) + β = 1 := by exact_mod_cast h
      simp only [l, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (-(a k)) * this
    exact mem_preimage.2 (e ▸ c hs ht hα hβ h)
  exact l1 ▸ ((d.comp dl.differentiableOn (mapsTo_preimage l B)).analyticOnNhd (o.preimage dl.continuous)).eqOn_zero_of_preconnected_of_eventuallyEq_zero cS.isPreconnected
    (mem_preimage.2 (w702372 ▸ ha) : (0 : ℂ) ∈ _) ((dl.continuous.tendsto' 0 a w702372).eventually z) (mem_preimage.2 (l1 ▸ hb) : (1 : ℂ) ∈ _)
theorem w283685 {S : Set (ι → ℂ)} (ne : S.Nonempty) (h : ∀ w, ∃ r > 0, ∀ a ∈ ball w r, (∀ᶠ x in 𝓝 a, x ∉ S) → ∀ b ∈ ball w r, b ∉ S) : Dense S := by
  have c : IsClopen (interior Sᶜ) := ⟨isClosed_of_closure_subset fun w hw => by
    obtain ⟨r, w575353, hr⟩ := h w
    obtain ⟨a, ha, hb⟩ := _root_.mem_closure_iff.1 hw _ isOpen_ball (mem_ball_self w575353)
    exact mem_interior.2 ⟨_, hr a ha (mem_interior_iff_mem_nhds.1 hb), isOpen_ball, mem_ball_self w575353⟩, isOpen_interior⟩
  rw [← compl_compl S, ← interior_eq_empty_iff_dense_compl]
  exact (isClopen_iff.1 c).resolve_right fun e => ne.elim fun x m => interior_subset (e.ge trivial : x ∈ interior Sᶜ) m

theorem w479638 {P : MvPolynomial σ ℂ} {c : ℕ} (h : P.IsHomogeneous c) (a : ℂ) (y : σ → ℂ) : eval (a • y) P = a ^ c * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = c := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem hom {k : Type} [Field k] [Algebra k ℂ] (p : MvPolynomial σ k) : ∀ᶠ c in atTop, ∃ P : MvPolynomial (Option σ) ℂ, P.IsHomogeneous c ∧ ∀ y, y none = 1 → eval y P = aeval (y ∘ some) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact .of_forall fun c => ⟨C (algebraMap k ℂ a) * X none ^ c, (isHomogeneous_X_pow none c).C_mul _, fun y e => by simp [e]⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with c ⟨P, h, e⟩ ⟨Q, h', e'⟩
    exact ⟨P + Q, h.add h', fun y n => by rw [map_add, map_add, e y n, e' y n]⟩
  | mul_X p i hp =>
    obtain ⟨c, hc⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨c + 1, fun c' l => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, c' = d + 1 := ⟨c' - 1, by omega⟩
    obtain ⟨P, h, e⟩ := hc d (by omega)
    exact ⟨P * X (some i), h.mul (isHomogeneous_X _ _), fun y n => by rw [map_mul, map_mul, e y n]; simp⟩
theorem v187697 {Y : (ι → ℂ) → σ → ℂ} (d : ∀ i, Differentiable ℂ (Y · i)) {Q : MvPolynomial σ ℂ} (n : ¬ ∀ z, eval (Y z) Q = 0) : ∀ᶠ z in residual _, eval (Y z) Q ≠ 0 := by
  have dq (Q : MvPolynomial σ ℂ) : Differentiable ℂ fun z => eval (Y z) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa only [map_add] using hp.fun_add hq
    | mul_X p i hp => simpa only [map_mul, eval_X] using hp.fun_mul (d i)
  exact residual_of_dense_open (isOpen_ne_fun (dq Q).continuous continuous_const) (w283685 (not_forall.1 n) fun w => ⟨1, one_pos, fun a ha z b hb =>
    not_not.2 (w979629 isOpen_ball (convex_ball w 1) (dq Q).differentiableOn ha (z.mono fun _ => not_not.1) hb)⟩)
theorem v777704 (k : Type) [Field k] [Countable k] [Algebra k ℂ] [Finite σ] {Y : (ι → ℂ) → Option σ → ℂ} (d : ∀ i, Differentiable ℂ (Y · i))
    (fr : ∀ (Q : MvPolynomial (Option σ) ℂ) n, Q.IsHomogeneous n → (∀ z, eval (Y z) Q = 0) → Q = 0) :
    ∀ᶠ z in residual _, Y z none ≠ 0 ∧ AlgebraicIndependent k fun i => Y z (some i) / Y z none := by
  have : Countable (MvPolynomial σ k) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  choose n Q h e using fun p : MvPolynomial σ k => (hom p).exists
  have a : ∀ p : {p : MvPolynomial σ k // p ≠ 0}, ∀ᶠ z in residual _, eval (Y z) (Q p) ≠ 0 := fun p => v187697 d fun z => p.2 (map_injective _ (algebraMap k ℂ).injective (MvPolynomial.funext fun x => by
    have := e p (·.elim 1 x) rfl
    rw [fr _ _ (h p) z, map_zero] at this
    rw [MvPolynomial.eval_map, map_zero, map_zero]
    exact this.symm))
  filter_upwards [v187697 d fun z => X_ne_zero none (fr _ _ (isHomogeneous_X ℂ none) z), eventually_countable_forall.2 a] with z z0 hz
  rw [eval_X] at z0
  refine ⟨z0, algebraicIndependent_iff.2 fun p hp => by_contra fun c => mul_ne_zero (pow_ne_zero (n p) (inv_ne_zero z0)) (hz ⟨p, c⟩) ?_⟩
  rw [← w479638 (h p), e p _ (inv_mul_cancel₀ z0), ← hp]
  exact congrArg (aeval · p) (_root_.funext fun i => (div_eq_inv_mul _ _).symm)

variable {K : Type} [Field K] {Y : Scheme.{0}} (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]
theorem v674953 (P : Spec (.of ℂ) ⟶ Y) (U : Y.Opens) : ⊤ ≤ P ⁻¹ᵁ U ↔ P (IsLocalRing.closedPoint ℂ) ∈ U :=
  ⟨fun h => h trivial, fun h z _ => (Subsingleton.elim (α := PrimeSpectrum ℂ) (IsLocalRing.closedPoint ℂ) z ▸ h : P z ∈ U)⟩
theorem w785716 {U : Y.Opens} (h : IsAffineOpen U) : ∃ κ : K →+* Γ(Y, U), κ.FiniteType ∧ h.fromSpec ≫ π = Spec.map (CommRingCat.ofHom κ) := by
  refine ⟨((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U le_top).hom, (π.finiteType_appLE (isAffineOpen_top _) h le_top).comp
    (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective), ?_⟩
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) h le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl
theorem w255389 (x : Y) {O : Y.Opens} (m : x ∈ O) : ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ O := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens) m
theorem w646030 (i : K →+* ℂ) {O : Y.Opens} (n : Nonempty O) : ∃ P : Spec (.of ℂ) ⟶ Y, P ≫ π = Spec.map (CommRingCat.ofHom i) ∧ ⊤ ≤ P ⁻¹ᵁ O := by
  obtain ⟨x, m⟩ := n
  obtain ⟨U, h, m, l⟩ := w255389 x m
  obtain ⟨κ, f, e⟩ := w785716 π h
  have : Nonempty U := ⟨⟨x, m⟩⟩
  let _ := κ.toAlgebra
  let _ := i.toAlgebra
  have : Algebra.FiniteType K Γ(Y, U) := f
  obtain ⟨M, hM⟩ := Ideal.exists_maximal Γ(Y, U)
  let _ := Ideal.Quotient.field M
  have : Module.Finite K (Γ(Y, U) ⧸ M) := finite_of_finite_type_of_isJacobsonRing _ _
  let φ : Γ(Y, U) →ₐ[K] ℂ := (IsAlgClosed.lift : (Γ(Y, U) ⧸ M) →ₐ[K] ℂ).comp (Ideal.Quotient.mkₐ K M)
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ h.fromSpec, ?_, (v674953 _ _).2 (l (h.range_fromSpec.le ⟨_, rfl⟩))⟩
  rw [Category.assoc, e, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))
theorem gen [Countable K] [IrreducibleSpace Y] (i : K →+* ℂ) (m : (ι → ℂ) → (Spec (.of ℂ) ⟶ Y)) (sj : ∀ P, P ≫ π = Spec.map (CommRingCat.ofHom i) → ∃ w, m w = P)
    (val : (ι → ℂ) → ∀ U : Y.Opens, Γ(Y, U) → ℂ) (w573381 : ∀ w U s, ⊤ ≤ m w ⁻¹ᵁ U → (val w U s ≠ 0 ↔ ⊤ ≤ m w ⁻¹ᵁ Y.basicOpen s))
    (w499379 : ∀ U s, IsOpen {w | ⊤ ≤ m w ⁻¹ᵁ U} ∧ DifferentiableOn ℂ (val · U s) {w | ⊤ ≤ m w ⁻¹ᵁ U}) : ∀ᶠ w in residual _, ∀ O : Y.Opens, Nonempty O → ⊤ ≤ m w ⁻¹ᵁ O := by
  have one (O : Y.Opens) (n : Nonempty O) : ∀ᶠ w in residual _, ⊤ ≤ m w ⁻¹ᵁ O := by
    obtain ⟨P, e, p⟩ := w646030 π i n
    obtain ⟨w, rfl⟩ := sj P e
    refine residual_of_dense_open (w499379 O 0).1 (w283685 ⟨w, p⟩ fun w => ?_)
    obtain ⟨U, h, mU, -⟩ := w255389 (m w (IsLocalRing.closedPoint ℂ)) (O := ⊤) trivial
    obtain ⟨r, w575353, hr⟩ := Metric.isOpen_iff.1 (w499379 U 0).1 w ((v674953 _ _).2 mU)
    refine ⟨r, w575353, fun a ha z b hb c => ?_⟩
    obtain ⟨s, l, ms⟩ := h.exists_basicOpen_le (V := O) ⟨_, (v674953 _ _).1 c⟩ ((v674953 _ _).1 (hr hb))
    refine (w573381 b U s (hr hb)).2 ((v674953 _ _).2 ms) (w979629 isOpen_ball (convex_ball w r) ((w499379 U s).2.mono hr) ha ?_ hb)
    filter_upwards [z, isOpen_ball.mem_nhds ha] with x hx w382937
    exact by_contra fun n => hx ((v674953 _ _).2 (l ((v674953 _ _).1 ((w573381 x U s (hr w382937)).1 n))))
  obtain ⟨x⟩ : Nonempty Y := inferInstance
  obtain ⟨U, h, mU, -⟩ := w255389 x (O := ⊤) trivial
  obtain ⟨κ, f, -⟩ := w785716 π h
  have : Countable Γ(Y, U) := by
    let _ := κ.toAlgebra
    obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (f : Algebra.FiniteType K Γ(Y, U))
    have : Countable (MvPolynomial (Fin n) K) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    exact hg.countable
  filter_upwards [eventually_countable_forall.2 fun s : {s : Γ(Y, U) // Nonempty (Y.basicOpen s)} => one _ s.2] with w hw O ⟨y, my⟩
  obtain ⟨z, w676561, w382939⟩ := nonempty_preirreducible_inter O.isOpen U.isOpen ⟨y, my⟩ ⟨x, mU⟩
  obtain ⟨s, l, ms⟩ := h.exists_basicOpen_le (V := O) ⟨z, w676561⟩ w382939
  exact (v674953 _ _).2 (l ((v674953 _ _).1 (hw ⟨s, ⟨⟨z, ms⟩⟩⟩)))
theorem both {κ : Type} [Fintype κ] (L : (ι → ℂ) →ₗ[ℝ] κ → ℂ) (s : Function.Surjective L) {p : (ι → ℂ) → Prop} {q : (κ → ℂ) → Prop} (h : ∀ᶠ z in residual _, p z) (h' : ∀ᶠ w in residual _, q w) :
    ∃ z, p z ∧ q (L z) :=
  (dense_of_mem_residual (h.and ((tendsto_residual_of_isOpenMap L.continuous_of_finiteDimensional (L.isOpenMap_of_finiteDimensional s)).eventually h'))).nonempty
theorem w729349 : Countable (AlgebraicClosure ℚ) :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
end w249175.P.w461073
