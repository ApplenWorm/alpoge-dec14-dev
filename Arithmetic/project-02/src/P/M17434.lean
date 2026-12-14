import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w015301

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem w599539 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.v296260 g ≤ U.v296260 g' := by
  unfold w166840.v296260
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem w922756 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.v296260 g = U.v296260 g' :=
  le_antisymm (w599539 U fun x hx => (h x hx).le) (w599539 U fun x hx => (h x hx).ge)

theorem w772980 (U : w166840 X n) {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : w166840 X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.w750543 g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem w984563 {U : w166840 X n} {g : X → ℂ} : g ∈ H U ↔ U.w750543 g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem w242095 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end w015301


theorem w015301 : w047353 := by
  classical
  have w599539 := @w439130.w705092.v028199.w015301.w599539
  have w922756 := @w439130.w705092.v028199.w015301.w922756
  have w772980 := @w439130.w705092.v028199.w015301.w772980
  have w984563 := @w439130.w705092.v028199.w015301.w984563
  have w242095 := w439130.w705092.v028199.w015301.w242095
  unfold w047353 v190726
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.w021741 B := Submodule.subset_span hB
  obtain ⟨r, W, w232779, hW⟩ := hB
  have SL := l.w793227 n X U hs
  have w878357 := l.mass n X U hs
  have w406886 := l.w329465 n X U hs
  have w231221 := l.w998366 n X U hs
  have hcont : ∀ f, U.w750543 f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.w021741 ψ → ContinuousOn ψ U.Ω := fun ψ h => (w231221.2.2.2.2.2.2.2.2 ψ h).1
  have w123776 : ∀ c : ℝ, U.w021741 (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have w477261 : ∀ ψ, U.w021741 ψ → (Submodule.span ℂ (U.v179057 ψ) : Set (X → ℂ)) = U.v179057 ψ := by
    intro ψ hψ
    exact w878357.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have w571209 : ∀ x i, ‖W i x‖ ^ 2 ≤ v728589 W x := by
    intro x i
    simp only [w439130.w705092.v728589, w142498]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have w339715 : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [w439130.w705092.v728589, w142498, hc] at this
  have w354342 : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / v728589 W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have w036146 : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.v179057 ψ → W i * f ∈ U.v179057 ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨w772980 U (w232779 i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (w599539 U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [w242095, w242095]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [w354342 ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := w571209 x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / v728589 W x)
        = ‖W i x‖ ^ 2 / v728589 W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.v296260 (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.v296260 (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := w878357.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := w339715 x0 hx0
  have w759487 : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have w005232 := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (w232779 j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) w005232 hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.v179057 ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact w759487 y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have w577065 : ∀ ψ ψ' : X → ℝ, U.w021741 ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ w439130.w705092.v028199.w015301.H U,
      (∀ i, ∃ h ∈ U.v179057 ψ', W j * h = W i * g) → ∃ u ∈ U.v179057 ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh w514821 using hex
    have w673740 : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (w232779 i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := w759487 (fun x => W k x * h i x - W i x * h k x)
        (((w673740 k).mul (hch i)).sub ((w673740 i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (w514821 i) x
          have e2 := congrFun (w514821 k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((v728589 W x : ℝ) : ℂ) else 0
    have w738766 : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((v728589 W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((v728589 W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [w439130.w705092.v728589, w142498, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := w339715 x hx
        have e := congrFun (w514821 i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← w738766 i x hx]
        ring
      · simp [u, hx, (w984563.1 hg).2 x hx]
    have w938110 : U.w750543 u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := w339715 (σ ξ) (hσ.2.2 ξ hξ).1
      have w040182 := ((w232779 i).1 O σ hσ).differentiableAt hO
      have w061861 := ((hh i).1 O σ hσ).differentiableAt hO
      have w000881 : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, w040182.continuousAt.eventually_ne hi] with ζ hζ w713276
        have hne' : W i (σ ζ) ≠ 0 := w713276
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', w738766 i _ (hσ.2.2 ζ hζ).1]
      exact ((w061861.mul (w040182.inv hi)).congr_of_eventuallyEq w000881).differentiableWithinAt
    have w167635 : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [w242095]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [w354342 ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * v728589 W x := by
        simp only [w439130.w705092.v728589, w142498, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← w738766 i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨w938110, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((w922756 U w167635).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, w730890⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.v179057 (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have w558622 : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.v179057 (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [w730890, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, w477261 _ (w123776 _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, w106157⟩ := sat (X → ℂ) (Fin r) W (w439130.w705092.v028199.w015301.H U)
    (Submodule.span ℂ (U.v179057 φ)) E
    (fun i g hg => w984563.2 ⟨w772980 U (w232779 i).1 (w984563.1 hg).1,
      fun x hx => by simp [(w984563.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [w558622] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, w036146 _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg w948687
      rw [w558622]
      exact w577065 _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (w123776 _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (w558622 _ _).1 (w948687 i)))
    (Submodule.span_le.2 fun f hf => w984563.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (w406886.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have w441061 := w106157 w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have w072954 : FiniteDimensional ℂ (Submodule.span ℂ (U.v179057 φ)) := (w406886.2 φ hφ).1
  have w179044 : FiniteDimensional ℂ (Submodule.span ℂ (U.v179057 (φ + B))) :=
    (w406886.2 _ (Submodule.add_mem _ hφ hBt)).1
  have w477662 : FiniteDimensional ℂ (Submodule.span ℂ (U.v179057 (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (w406886.2 _ (w123776 _)).1
  have w291443 : FiniteDimensional ℂ (E 0) := by
    rw [w730890 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have w604454 : ∀ v ∈ Submodule.span ℂ (U.v179057 φ), b' * v ∈ Submodule.span ℂ (U.v179057 (φ + B)) := by
    intro v w573381
    rw [← SetLike.mem_coe, w477261 _ hφ] at w573381
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (w036146 φ (φ + B) i v (fun x _ => rfl) w573381))
  let V := Submodule.span ℂ (U.v179057 φ)
  let Y := Submodule.span ℂ (U.v179057 (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let w090124 : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have w456038 := LinearMap.finrank_range_add_finrank_ker T
  have w475049 := LinearMap.finrank_range_add_finrank_ker w090124
  have hTY : LinearMap.range T ≤ LinearMap.range w090124 := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, w604454 v.1 v.2⟩, rfl⟩
  have w303567 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range w090124) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have w598953 : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have w573381 : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact w441061 _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 w573381)
  let w271445 : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) w598953
  have w824431 : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := w271445) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have w353047 : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.v179057 (φ - B))) := by
    rw [w730890 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have w828990 : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (w558622 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (w036146 φ (φ + B) j y (fun x _ => rfl) hy)
  let w630743 : E 1 →ₗ[ℂ] LinearMap.ker w090124 :=
    LinearMap.codRestrict (LinearMap.ker w090124)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => w828990 e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have w629055 : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker w090124) :=
    LinearMap.finrank_le_finrank_of_injective (f := w630743) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker w090124 => ((z : Y) : X → ℂ)) h
      exact this)
  have w839076 : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [w730890 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.v179057 (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, w477261 _ (w123776 _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.v179057 (φ - B)))
  omega

end w439130.w705092.v028199
