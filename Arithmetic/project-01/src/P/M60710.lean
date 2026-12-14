import Mathlib
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology

namespace w675311.w643346

theorem v821038 {k B E : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [NormedAddCommGroup E] [NormedSpace ℂ E] (Θ : E → B →ₐ[k] ℂ) (w e : E)
    (h : ∀ x, DifferentiableAt ℂ (fun w' => Θ w' x) w) : ∃ v : B →ₗ[k] ℂ, (∀ x, v x = fderiv ℂ (fun w' => Θ w' x) w e) ∧ ∀ x x', v (x * x') = Θ w x * v x' + Θ w x' * v x := by
  refine ⟨⟨⟨fun x => fderiv ℂ (fun w' => Θ w' x) w e, fun x x' => ?_⟩, fun c x => ?_⟩, fun _ => rfl, fun x x' => ?_⟩
  · simp only [map_add]
    rw [((h x).hasFDerivAt.fun_add (h x').hasFDerivAt).fderiv]
    rfl
  · simp only [map_smul, Algebra.smul_def c (_ : ℂ), RingHom.id_apply]
    rw [((h x).hasFDerivAt.const_mul (algebraMap k ℂ c)).fderiv]
    rfl
  · change fderiv ℂ (fun w' => Θ w' (x * x')) w e = _
    simp only [map_mul]
    rw [((h x).hasFDerivAt.fun_mul (h x').hasFDerivAt).fderiv]
    rfl

theorem w972899 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {w : E} (e : E) (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (n : g w ≠ 0) :
    fderiv ℂ (fun w' => f w' / g w') w e = (fderiv ℂ f w e * g w - f w * fderiv ℂ g w e) / g w ^ 2 := by
  have h : HasFDerivAt (fun w' => f w' * (g w')⁻¹) _ w := hf.hasFDerivAt.fun_mul ((hasDerivAt_inv n).comp_hasFDerivAt w hg.hasFDerivAt)
  simp only [div_eq_mul_inv (f _)]
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

theorem w511153 {α η : Type} [MeasurableSpace α] [Countable η] (μ : Measure α) {V N : Set α} {D : η → Set α} {f : α → ENNReal} {F : η → α → ENNReal} {c : ENNReal} (hc : c ≠ ⊤)
    (hV : MeasurableSet V) (hD : ∀ h, MeasurableSet (D h)) (hN : μ N = 0) (s : ∀ w ∈ V, w ∉ N → f w ≠ 0 → ∃ h, w ∈ D h) (b : ∀ h, ∀ w ∈ D h, f w ≤ c * F h w) :
    ∫⁻ w in V, f w ∂μ ≤ ∑' h, c * ∫⁻ w in D h, F h w ∂μ := by
  refine le_trans ?_ ((lintegral_iUnion_le D f).trans (ENNReal.tsum_le_tsum fun h => (setLIntegral_mono' (hD h) (b h)).trans_eq (lintegral_const_mul' c _ hc)))
  rw [← lintegral_indicator hV, ← lintegral_indicator (MeasurableSet.iUnion hD)]
  refine lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun w n => ?_)
  by_cases m : w ∈ V
  · by_cases z : f w = 0
    · rw [Set.indicator_of_mem m, z]
      exact zero_le
    · rw [Set.indicator_of_mem m, Set.indicator_of_mem (Set.mem_iUnion.2 (s w m n z))]
  · rw [Set.indicator_of_notMem m]
    exact zero_le

theorem w245198 {α ι : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [Finite ι] {V : Set α} (hV : MeasurableSet V) {d a : α → ℂ} {u : ι → α → ℂ} (R : ℝ)
    (hd : ContinuousOn d V) (ha : ContinuousOn a V) (hu : ∀ j, ContinuousOn (u j) V) : MeasurableSet {w | w ∈ V ∧ d w ≠ 0 ∧ ‖a w / d w‖ ≤ R ∧ ∀ j, ‖u j w / d w‖ ≤ R} := by
  classical
  have ex : ∀ f : α → ℂ, ContinuousOn f V → ∃ F : α → ℂ, Measurable F ∧ ∀ w ∈ V, F w = f w := fun f h =>
    ⟨V.piecewise f 0, h.measurable_piecewise continuousOn_const hV, fun w m => Set.piecewise_eq_of_mem _ _ _ m⟩
  obtain ⟨d', d1, d2⟩ := ex d hd
  obtain ⟨a', a1, a2⟩ := ex a ha
  choose u' u1 w780697 using fun j => ex _ (hu j)
  have m := hV.inter ((d1 (measurableSet_singleton 0).compl).inter ((measurableSet_le (a1.div d1).norm (measurable_const (a := R))).inter
    (MeasurableSet.iInter fun j => measurableSet_le ((u1 j).div d1).norm (measurable_const (a := R)))))
  convert m using 1
  ext w
  refine and_congr_right fun o => ?_
  simp [d2 w o, a2 w o, fun j => w780697 j w o]

theorem v044035 {k B ι : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Fintype ι] [DecidableEq ι] (z : ι → B) (g δ : B) {q m : ℕ} (u : Fin q → ι → B) (a : Fin q → B) (R : ℝ)
    (P : (ι → ℂ) → ℂ) (hδ : ∀ φ : B →ₐ[k] ℂ, P (fun j => φ (z j)) = φ δ)
    (w787435 : ∀ (D : ℕ → Set (ι → ℂ)) (u : ℕ → (ι → ℂ) → ι → ℂ), (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, AnalyticAt ℂ (u i) z ∧ u i z ∈ Metric.closedBall (0 : ι → ℂ) R) →
      (∀ w, {q : ℕ × (ι → ℂ) | q.2 ∈ D q.1 ∧ u q.1 q.2 = w}.encard ≤ m) →
        ∑' i, ∫⁻ z in D i, ‖(Matrix.of fun a b => fderiv ℂ (u i) z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ m * volume (Metric.closedBall (0 : ι → ℂ) R))
    (null : ∀ u : (ι → ℂ) → ι → ℂ, volume {z | AnalyticAt ℂ u z ∧ (Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det ≠ 0 ∧ P (u z) = 0} = 0)
    (cd : ∀ h (w : ι → ℂ), {φ : B →ₐ[k] ℂ | φ δ ≠ 0 ∧ ∀ i, φ (u h i) / φ δ = w i}.encard ≤ m)
    (fr : ∀ φ : B →ₐ[k] ℂ, φ δ ≠ 0 → (∃ h, ‖φ (a h) / φ δ‖ ≤ R ∧ ∀ i, ‖φ (u h i) / φ δ‖ ≤ R) ∧
      ∀ (h) (v : ι → B →ₗ[k] ℂ), (∀ i x x', v i (x * x') = φ x * v i x' + φ x' * v i x) →
        φ g * (Matrix.of fun i j => v i (z j)).det = φ (a h) / φ δ * (Matrix.of fun i j => (v i (u h j) * φ δ - φ (u h j) * v i δ) / φ δ ^ 2).det) :
    ∃ C : NNReal, ∀ (V : ℕ → Set (ι → ℂ)) (Θ : ℕ → (ι → ℂ) → B →ₐ[k] ℂ),
      (∀ i, MeasurableSet (V i) ∧ ∀ w ∈ V i, (∀ᶠ w' in 𝓝 w, ∀ x, AnalyticAt ℂ (fun w'' => Θ i w'' x) w') ∧ ∀ i', ∀ w' ∈ V i', Θ i' w' = Θ i w → i' = i ∧ w' = w) →
      ∑' i, ∫⁻ w in V i, ‖Θ i w g * (Matrix.of fun a b => fderiv ℂ (fun w' => Θ i w' (z b)) w (Pi.single a 1)).det‖ₑ ^ 2 ≤ C := by
  have hc : ENNReal.ofReal R ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have fin : ∑' _ : Fin q, ENNReal.ofReal R ^ 2 * (m * volume (Metric.closedBall (0 : ι → ℂ) R)) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨_, fun V Θ H => le_trans ?_ (ENNReal.coe_toNNReal fin).ge⟩
  have w464246 : ∀ i, ∀ w ∈ V i, ∀ x, AnalyticAt ℂ (fun w' => Θ i w' x) w := fun i w o => ((H i).2 w o).1.self_of_nhds
  have co : ∀ i x, ContinuousOn (fun w' => Θ i w' x) (V i) := fun i x w o => (w464246 i w o x).continuousAt.continuousWithinAt
  obtain ⟨W, hW⟩ : ∃ W : Fin q → ℕ → Set (ι → ℂ), ∀ h i, W h i =
      {w | w ∈ V i ∧ Θ i w δ ≠ 0 ∧ ‖Θ i w (a h) / Θ i w δ‖ ≤ R ∧ ∀ j, ‖Θ i w (u h j) / Θ i w δ‖ ≤ R} := ⟨_, fun _ _ => rfl⟩
  have w487940 : ∀ h i, MeasurableSet (W h i) := fun h i => by
    rw [hW]
    exact w245198 (H i).1 R (co i δ) (co i _) fun j => co i _
  have w990987 : ∀ h i w, w ∈ W h i ↔ w ∈ V i ∧ Θ i w δ ≠ 0 ∧ ‖Θ i w (a h) / Θ i w δ‖ ≤ R ∧ ∀ j, ‖Θ i w (u h j) / Θ i w δ‖ ≤ R := fun h i w => by
    rw [hW]
    rfl
  have pi : ∀ (f : ι → (ι → ℂ) → ℂ) (w : ι → ℂ), (∀ j, AnalyticAt ℂ (f j) w) →
      (Matrix.of fun s t => fderiv ℂ (fun w' j => f j w') w (Pi.single s 1) t) = Matrix.of fun s t => fderiv ℂ (f t) w (Pi.single s 1) := fun f w h => by
    rw [fderiv_pi fun j => (h j).differentiableAt]
    rfl
  have one : ∀ i, ∫⁻ w in V i, ‖Θ i w g * (Matrix.of fun s t => fderiv ℂ (fun w' => Θ i w' (z t)) w (Pi.single s 1)).det‖ₑ ^ 2 ≤ ∑' h, ENNReal.ofReal R ^ 2 *
      ∫⁻ w in W h i, ‖(Matrix.of fun s t => fderiv ℂ (fun w' j => Θ i w' (u h j) / Θ i w' δ) w (Pi.single s 1) t).det‖ₑ ^ 2 := fun i => by
    refine w511153 volume hc (H i).1 (fun h => w487940 h i) (null fun w j => Θ i w (z j)) (fun w o n w085608 => ?_) fun h w o => ?_
    · have d0 : Θ i w δ ≠ 0 := fun e => n ⟨analyticAt_pi_iff.2 fun j => w464246 i w o _, fun e' => w085608 (by
        rw [pi _ w fun j => w464246 i w o (z j)] at e'
        simp [e']), (hδ _).trans e⟩
      exact (fr _ d0).1.imp fun h b => (w990987 h i w).2 ⟨o, d0, b⟩
    · obtain ⟨o, d0, b, -⟩ := (w990987 h i w).1 o
      choose v v1 v2 using fun s : ι => v821038 (Θ i) w (Pi.single s 1) fun x => (w464246 i w o x).differentiableAt
      have e := (fr _ d0).2 h v v2
      simp only [v1] at e
      rw [e, pi _ w fun j => (w464246 i w o (u h j)).fun_div (w464246 i w o δ) d0, enorm_mul, mul_pow]
      simp only [fun s j => w972899 (Pi.single s 1 : ι → ℂ) (w464246 i w o (u h j)).differentiableAt (w464246 i w o δ).differentiableAt d0]
      refine mul_le_mul' (pow_le_pow_left' ?_ 2) le_rfl
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal b
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun h => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (w787435 (W h) (fun i w j => Θ i w (u h j) / Θ i w δ) (fun i => ⟨w487940 h i, fun w o => ?_⟩) fun w => le_trans ?_ (cd h w))
  · obtain ⟨o, d0, b, b'⟩ := (w990987 h i w).1 o
    exact ⟨analyticAt_pi_iff.2 fun j => (w464246 i w o (u h j)).fun_div (w464246 i w o δ) d0,
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans b)).2 b')⟩
  · refine Set.encard_le_encard_of_injOn (f := fun s : ℕ × (ι → ℂ) => Θ s.1 s.2) (fun s o => ⟨((w990987 h _ _).1 o.1).2.1, congrFun o.2⟩) fun s o t o' e => ?_
    obtain ⟨e1, e2⟩ := ((H t.1).2 t.2 ((w990987 h _ _).1 o'.1).1).2 s.1 s.2 ((w990987 h _ _).1 o.1).1 e
    exact Prod.ext e1 e2

end w675311.w643346
