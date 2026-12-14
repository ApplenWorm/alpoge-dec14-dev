import Mathlib
import P.M08550
import P.M87534
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w807427 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem v132512 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem w532189 {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem w414807 {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem w847383 {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := w414807 hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
    (fun n => by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      exact add_mem (by split_ifs <;> simp) (by split_ifs <;> simp)) (by simp)
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨p + q * I, ?_, add_mem (SubfieldClass.ratCast_mem K p) (mul_mem (SubfieldClass.ratCast_mem K q) hI)⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_self, add_zero,
    sub_im, add_im, mul_im, zero_add]
  linarith

theorem w145791 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem w083477 {G : ℕ} {ψ : w541248 G → ℂ} {v : w541248 G} (h : DifferentiableAt ℂ ψ v) (Δ : w300491 G) :
    deriv (fun t : ℂ => ψ (w074208 (sym v + t • Δ))) 0 = fderiv ℂ ψ v (w074208 Δ) := by
  have h1 : ∀ t : ℂ, w074208 (sym v + t • Δ) = v + t • w074208 Δ := fun t => by
    conv_rhs => rw [← w016746 v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • w074208 Δ) (w074208 Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (w074208 Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem w749274 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • v407895 c i a = w069117 ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, w256645, Finset.sum_mul]
  simp only [v407895, Matrix.smul_mul]

theorem w743381 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : w906474 ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : w007618 c a) (h2 : w598045 (Submodule.span ℂ (Set.range fun i => v407895 c i a)))
    (h3 : ∀ w ∈ D, ∀ j, v407895 c j w ∈ Submodule.span ℂ (Set.range fun i => v407895 c i a)) :
    (∀ i, v407895 (fun w => A * c w) i a = A * v407895 c i a * A⁻¹) ∧ w007618 (fun w => A * c w) a ∧
      w598045 (Submodule.span ℂ (Set.range fun i => v407895 (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, v407895 (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => v407895 (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, v407895 (fun w => A * c w) i w = A * v407895 c i w * A⁻¹ := fun w hw i => by
    simp only [v407895, w650030 A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => v407895 (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => v407895 c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 w042049 => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [w042049, hD.mem_nhds ha] with w hw w669210 z hz
    exact hw z (by rw [w650030 A fun i j => hc i j w w669210, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem w947510 {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    w836985 K (fun k => x k / x c₀) ≤ v857391 K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem w929026 (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.w340002 ≤ k ∧ s ⊆ k := by
  have h1 : ((F.w340002 : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.w340002 ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem w495472 (w079641 : v972529) (w599009 : w997614) (w702562 : w867821) (w659776 : w008834) (w677475 : w573018) (w345364 : w149117) (w297032 : w122004) (germ : w694770)
    (least : w178629) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 (g + r) d e)} {Γ Λ : Subgroup (w467740 (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : w402664 h S Γ)
    (hn : w560405 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, w419489 γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → v996760 (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : w300491 (g + r)} (hq : w228282.w668408 𝔮 T₁)
    (w660186 : ∀ w ∈ D, sym (σ w).1 ∈ w059429 Λ (w228282.v460018 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ w557982, w773707 (v886128 γ.1) 𝔩 w557982 ∧ w557982 ≤ 𝔮 ∧ w228282.w668408 𝔮 (v089970 γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, v879467 (v886128 γ.1) := fun γ hγ => ((w702562 g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : w467740 (g + r), v089970 γ.1 = w913766 (v886128 γ.1) := fun γ => funext ((w079641 _).1 γ.1)
  have w592256 : ∀ γ ∈ Λ, ∃ w271382, w773707 (v886128 γ.1) 𝔮 w271382 ∧ w228282.w496948 w271382 (v089970 γ.1 T₁) ∧ w228282.w668408 w271382 (v089970 γ.1 T₁) ∧
      v089970 γ.1 '' w228282.v460018 𝔮 T₁ = w228282.v460018 w271382 (v089970 γ.1 T₁) := fun γ hγ => by
    obtain ⟨w271382, hC⟩ := (w599009 _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨w456038, w475049, w303567, -⟩ := ((w677475 g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨w271382, hC, w456038 (((w659776 g r).2.2 _ hq.1).2.2.1 _ hq).1, w475049 hq, w303567⟩
  have : Countable (v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := w297032 g r d D (fun w => sym (σ w).1)
    ((fun γ : w467740 (g + r) => v089970 γ.1 '' w228282.v460018 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => w339855 (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨w271382, -, w456038, -, w303567⟩ := w592256 γ hγ
      exact ⟨w271382, _, w456038, w303567⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := w660186 w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨w271382, hC, w456038, w475049, w303567⟩ := w592256 γ hγ
  beta_reduce at hX
  rw [w303567] at hX
  have h1 := (germ g r w271382 _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ w271382 (by
    rw [((w345364 g r _ _ w456038).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨w557982, hC'⟩ := (w599009 _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : w467740 (g + r)) A, v886128 δ.1 * (v886128 δ⁻¹.1 * A * (v886128 δ⁻¹.1)⁻¹) * (v886128 δ.1)⁻¹ = A := fun δ A => by
    rw [w973586, w973586, inv_inv]
    simp only [← Matrix.mul_assoc, w751382, Matrix.one_mul]
    rw [Matrix.mul_assoc, w751382, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', w557982, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((w677475 g r _ (hpq _ hγ')).2.2.2 w271382 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, w475049.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 w475049.2.2

end w228282.w468798
