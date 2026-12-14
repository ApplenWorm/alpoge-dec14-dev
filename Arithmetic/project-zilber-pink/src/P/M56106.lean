import P.M31695

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem w287139 : ex 0 = 1 := by rw [ex, mul_zero, exp_zero]
theorem w714227 (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem w158689 (n : ℤ) : ex n = 1 := by rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem w961412 (n : ℕ) (z : ℂ) : ex (n * z) = ex z ^ n := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem w228187 (n : ℤ) (z : ℂ) : ex (n * z) = ex z ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem w967139 {z : ℂ} (h : z ≠ 0) : ex (log z / (2 * Real.pi * I)) = z := by
  rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]
theorem w623490 {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a - b = n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [mul_sub, hn]; ring)⟩
theorem w375358 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, exp_sum]; rfl

theorem w004446 {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ m : ι → ℤ, ∀ i, (m i : ℚ) = N * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ m : ℤ, (m : ℚ) = ((∏ i, (q i).den : ℕ) : ℚ) * q i := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  exact Classical.skolem.1 this

theorem v757872 {O : Type} [Fintype O] (G : Set (O → ℚ)) (w : O → ℂ)
    (h : ∀ l : O → ℤ, (∀ v ∈ G, ∑ o, (l o : ℚ) * v o = 0) → ∃ m : ℤ, ∑ o, (l o : ℂ) * w o = m) :
    ∃ n : O → ℤ, (fun o => w o - n o) ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G) := by
  classical
  let φ : (O → ℤ) →ₗ[ℤ] (G → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ l, φ l = 0 ↔ ∀ v ∈ G, ∑ o, (l o : ℚ) * v o = 0 := fun l => by
    simp [φ, Fintype.linearCombination_apply, funext_iff]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id φ.surjective_rangeRestrict
  let π := s ∘ₗ φ.rangeRestrict
  have h1 : ∀ l, φ (l - π l) = 0 := fun l => by
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict l))).symm
  choose n hn using fun o => h _ ((hφ _).1 (h1 (Pi.single o 1)))
  refine ⟨n, ?_⟩
  have e : (fun o => w o - n o) = ∑ o', w o' • fun o => ((π (Pi.single o 1) o' : ℚ) : ℂ) := by
    funext o
    rw [← hn o, Finset.sum_apply]
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun o' _ => Submodule.smul_mem _ _ ?_
  have m : (fun o => (π (Pi.single o 1) o' : ℚ)) ∈ Submodule.span ℚ G := by
    by_contra c
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
    obtain ⟨N, w314287, l, hl⟩ := w004446 fun o => f (Pi.single o 1)
    have k : ∀ v : O → ℚ, ∑ o, (l o : ℚ) * v o = N * f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hl, show (fun j => if o = j then (1 : ℚ) else 0) = Pi.single o 1 from funext fun j => by
        simp [Pi.single_apply, eq_comm], smul_eq_mul]
      ring
    have z : φ.rangeRestrict l = 0 := Subtype.ext ((hφ l).2 fun v w573381 => by
      rw [k, (Submodule.eq_bot_iff _).1 f2 _ (Submodule.mem_map_of_mem (Submodule.subset_span w573381)), mul_zero])
    have w020316 : π l o' = 0 := by rw [LinearMap.comp_apply, z, map_zero]; rfl
    rw [pi_eq_sum_univ' l, map_sum, Finset.sum_apply] at w020316
    refine mul_ne_zero (Nat.cast_ne_zero.2 w314287.ne') f1 ((k _).symm.trans ?_)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at w020316
    exact_mod_cast w020316
  change (fun (v : O → ℚ) o => (v o : ℂ)) (fun o => (π (Pi.single o 1) o' : ℚ)) ∈ _
  generalize (fun o => (π (Pi.single o 1) o' : ℚ)) = v at m
  induction m using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => convert Submodule.zero_mem _; funext o; simp
  | add x y _ _ a b => convert Submodule.add_mem _ a b using 1; funext o; simp
  | smul q x _ a => convert Submodule.smul_mem _ (q : ℂ) a using 1; funext o; simp

theorem w902294 {𝕜 E : Type} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] {A : Set 𝕜} (hA : Dense A) {s Z : Set E} (h0 : 0 ∈ Z)
    (ha : ∀ x ∈ Z, ∀ y ∈ Z, x + y ∈ Z) (hs : ∀ a ∈ A, ∀ x ∈ s, a • x ∈ Z) {x : E} (hx : x ∈ Submodule.span 𝕜 s) :
    x ∈ closure Z := by
  suffices ∀ c : 𝕜, c • x ∈ closure Z by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy => exact fun c => map_mem_closure (f := fun a : 𝕜 => a • y) (by fun_prop) (hA c) fun a h => hs a h y hy
  | zero => exact fun c => subset_closure (by rwa [smul_zero])
  | add y z _ _ h h' => exact fun c => smul_add c y z ▸ map_mem_closure₂ continuous_add (h c) (h' c) ha
  | smul a y _ h => exact fun c => smul_smul c a y ▸ h _

def w849025 : Set ℂ := {z | ex z ∈ F.w340002}
theorem w156926 (q : ℚ) {z : ℂ} (h : z ∈ w849025) : q * z ∈ w849025 := by
  refine w556295.2 (IsAlgebraic.of_pow q.den_pos ?_)
  rw [← w961412, ← mul_assoc, show (q.den : ℂ) * q = q.num by exact_mod_cast q.den_mul_eq_num, w228187]
  exact w556295.1 (zpow_mem h _)
theorem w625930 {z z' : ℂ} (h : z ∈ w849025) (h' : z' ∈ w849025) : z + z' ∈ w849025 := by
  change ex _ ∈ F.w340002
  rw [w958366]; exact mul_mem h h'
theorem w671990 (q : ℚ) : (q : ℂ) ∈ w849025 := by
  have : (1 : ℂ) ∈ w849025 := by
    change ex _ ∈ F.w340002
    rw [← Int.cast_one, w158689]; exact one_mem _
  simpa using w156926 q this
theorem w685984 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, f i ∈ w849025) : ∑ i ∈ s, f i ∈ w849025 :=
  Finset.sum_induction f (· ∈ w849025) (fun _ _ => w625930) (by simpa using w671990 0) fun i _ => h i
theorem w527864 : Dense w849025 := fun z => by
  have w702372 : (Real.log 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos one_lt_two).ne'
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine w902294 (𝕜 := ℝ) (s := w849025) Rat.denseRange_cast (by simpa using w671990 0) (fun _ a _ => w625930 a)
    (by rintro _ ⟨q, rfl⟩ x hx; simpa using w156926 q hx) ?_
  have h2 : log 2 / (2 * Real.pi * I) ∈ w849025 := by
    change ex _ ∈ F.w340002
    rw [w967139 two_ne_zero]; exact ofNat_mem _ 2
  have : z = z.re • ((1 : ℚ) : ℂ) + (-(z.im * 2 * Real.pi / Real.log 2)) • (log 2 / (2 * Real.pi * I)) := by
    rw [← ofReal_ofNat 2, ← ofReal_log zero_le_two]
    simp only [real_smul]
    push_cast [-ofReal_log, -ofNat_log]
    field_simp
    linear_combination -I * re_add_im z + z.im * I_sq
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (w671990 1)))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

instance (G : ℕ) : Countable (v460876 G ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
instance (G : ℕ) : Countable (v460876 G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
instance (G : ℕ) : Countable (Lie G) := by
  have : Countable (Submodule ℚ (v460876 G ℚ)) :=
    Function.Surjective.countable (f := fun s : Finset (v460876 G ℚ) => Submodule.span ℚ (s : Set (v460876 G ℚ)))
      fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable
theorem w921498 {κ : Type} [Fintype κ] (K : Subfield ℂ) [Countable K] (x : κ → ℂ) : Countable (w397363 K x) := by
  have : w397363 K x = Subfield.closure (K ∪ Set.range fun p : κ × κ => x p.2 / x p.1) := by
    rw [Subfield.closure_union, Subfield.closure_eq, w397363]
    congr 2; ext t; simp [eq_comm]
  rw [this]
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le
    ((Set.countable_coe_iff.1 ‹_›).union (Set.countable_range _)).le_aleph0 le_rfl))
theorem w178309 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ w397363 K x :=
  (le_sup_right : _ ≤ w397363 K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
theorem w885977 {K : Subfield ℂ} {t : ℂ} (h : t ∈ K) : IsAlgebraic K t := isAlgebraic_algebraMap (⟨t, h⟩ : K)
theorem w909157 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem w864450 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem w147385 {κ : Type} {K : Subfield ℂ} {x : κ → ℂ} (hx : x ≠ 0) {σ : ℂ ≃+* ℂ} (h : ∀ y ∈ w397363 K x, σ y = y) :
    w478944 x fun i => σ (x i) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hx
  replace hc : x c ≠ 0 := hc
  have := (map_ne_zero σ).2 hc
  refine ⟨σ (x c) / x c, div_ne_zero this hc, funext fun i => ?_⟩
  have e := h _ (w178309 K x c i)
  rw [map_div₀, div_eq_iff this] at e
  rw [e, Pi.smul_apply, smul_eq_mul]; ring
theorem w390991 {ι : Type} {K : Subfield ℂ} {x : ι → ℂ} :
    AlgebraicIndependent K x ↔ ∀ P, Over K P → eval x P = 0 → P = 0 := by
  have e : ∀ Q : MvPolynomial ι K, eval x (map K.subtype Q) = aeval x Q := fun Q => by rw [eval_map]; rfl
  rw [algebraicIndependent_iff]
  refine ⟨fun h P a b => ?_, fun h Q b => map_injective K.subtype K.subtype.injective ?_⟩
  · obtain ⟨Q, rfl⟩ := v109832.1 a
    rw [h Q (e Q ▸ b), map_zero]
  · rw [h _ (v109832.2 ⟨Q, rfl⟩) ((e Q).trans b), map_zero]
theorem w807427 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (j : σ → τ) :
    Over K (rename j P) := by
  obtain ⟨Q, rfl⟩ := v109832.1 h
  exact v109832.2 ⟨rename j Q, map_rename _ _ _⟩
theorem w138032 {κ : Type} {P : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) {m : ℕ}
    (h : ∀ j : Fin (m + 1) → κ, ∃ R, R ≠ 0 ∧ rename j R ∈ P) (q : Fin (m + 1) → MvPolynomial κ ℂ) :
    ∃ R : MvPolynomial (Fin (m + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P := by
  by_contra! c
  have w674330 : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := algebraicIndependent_iff.2 fun R e =>
    by_contra fun n => c R n (Ideal.Quotient.eq_zero_iff_mem.1 ((comp_aeval_apply _ (Ideal.Quotient.mkₐ ℂ P) R).trans e))
  have top : Algebra.adjoin ℂ (Set.range fun i => Ideal.Quotient.mkₐ ℂ P (X i)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, ← comp_aeval, aeval_X_left, AlgHom.comp_id, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ P
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun i => Ideal.Quotient.mkₐ ℂ P (X i))) (_ ⧸ P) :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, top ▸ trivial⟩ : Algebra.adjoin ℂ _)⟩
  have : FaithfulSMul ℂ (_ ⧸ P) := (faithfulSMul_iff_algebraMap_injective _ _).2 w674330.algebraMap_injective
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range fun i => Ideal.Quotient.mkₐ ℂ P (X i))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (w674330.cardinalMk_le_trdeg.trans b.cardinalMk_eq_trdeg.ge)
  choose j hj using fun i => ht (e i).2
  obtain ⟨R, w669257, hR⟩ := h j
  refine w669257 (algebraicIndependent_iff.1 (b.1.comp e e.injective) R ?_)
  rw [show Subtype.val ∘ e = _ from (funext hj).symm, ← comp_aeval_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [rename_eq_aeval] at hR)

end w228282.C
