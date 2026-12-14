module
public import P.M93401
public import P.M41469
public import P.M14179

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open Filter Topology Function
open scoped Manifold ComplexConjugate

private lemma w264170 {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (l : ℕ) :
    (swap dslope c)^[l] f c = iteratedDeriv l f c / l.factorial := by
  obtain ⟨P, r, hP⟩ := hf
  rw [← (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope l ⟨r, hP⟩).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 l, nsmul_eq_mul,
    FormalMultilinearSeries.coeff]
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  field_simp
  rfl

private lemma w618943 {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ)
    (h : ∀ l < k, iteratedDeriv l f c = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c = iteratedDeriv k f c / k.factorial ∧
      ∀ z, f z = (z - c) ^ k * g z := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨(swap dslope c)^[k] f, ⟨_, hP.has_fpower_series_iterate_dslope_fslope k⟩,
    w264170 ⟨P, hP⟩ k, fun z => ?_⟩
  refine (pow_sub_smul_iterate_dslope_of_zero k (fun l hl => ?_) z).symm
  rw [w264170 ⟨P, hP⟩ l, h l hl, zero_div]

private lemma w234559 {f g : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : f =ᶠ[𝓝[≠] c] g) : f c = g c :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

private lemma w256234 {f : ℍ → ℂ} (hf : MDiff f) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) c :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma w839654 {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, 0 < z.im :=
  nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma w916919 {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.im}) {w : ℂ} (hw : 0 < w.im) (hfw : f w ≠ 0) {c : ℂ}
    (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  exact hfw (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hc (h.mono fun z hz => not_not.mp hz) hw)

private lemma w634238 {D : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, D (ofComplex z) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hD0
  exact w916919 (fun z hz => w256234 hD hz)
    τ.im_pos (by rwa [ofComplex_apply]) hc

private lemma w778411 (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul]

private lemma w351262 (τ : ℍ) : ModularGroup.S • ModularGroup.S • τ = τ := by
  ext
  rw [w778411, w778411]
  simp

private lemma w030192 (hL : w286646) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (w868476 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (w707638 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ))
    {τ : ℍ} (hτ : D τ ≠ 0) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : G (-X) τ = G X τ := by
  have h1 := w707638 X (ModularGroup.S • τ) ((w868476 τ).1 hτ)
  rw [w351262, w778411] at h1
  simp only [w707638 _ τ hτ] at h1
  have key := (hL p).1 (fun Z => G (-Z) τ) (-X)
  simp only [neg_neg] at key
  rw [← key, h1]
  have w551961 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hadj : ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod p), (-Y).adjugate = -Y.adjugate := fun Y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  have hinner : ∀ Y, ∑ Z, ZMod.stdAddChar (w624301 (-X) Y) * ZMod.stdAddChar (w624301 Y Z) *
      G (-Z) τ = ∑ Z, ZMod.stdAddChar (-w624301 X Y) * ZMod.stdAddChar (-w624301 Y Z) * G Z τ := by
    intro Y
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun Z => by simp [w624301, hadj]
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => by field_simp

private lemma w083821 {ι : Type*} [Fintype ι] {c : ℂ} {N : ℕ} {φ ψ A : ℂ → ℂ}
    {B : ι → ι → ℂ} {Gc g : ι → ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c) (w363611 : ψ c ≠ 0)
    (hφc : ContinuousAt φ c) (hA : ContinuousAt A c) (hg : ∀ X, ContinuousAt (g X) c)
    (w048693 : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z)
    (w451795 : ∀ X, ∀ᶠ z in 𝓝[≠] c, Gc X (φ z) = A z * ∑ Y, B X Y * Gc Y z) (X : ι) :
    g X c = ψ c ^ N * A c * ∑ Y, B X Y * g Y c := by
  have w702656 : φ c = c := by simpa [sub_eq_zero] using hφ.self_of_nhds
  have w713276 : ∀ᶠ z in 𝓝[≠] c, φ z ≠ c := by
    filter_upwards [nhdsWithin_le_nhds hφ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hψ.eventually_ne w363611)] with z h1 h2 h3 h
    rw [h, sub_self] at h1
    exact mul_ne_zero (sub_ne_zero.2 h2) h3 h1.symm
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [w702656] using hφc.tendsto : Tendsto φ (𝓝 c) (𝓝 c)).mono_left nhdsWithin_le_nhds)
      w713276
  have hcomp : ∀ᶠ z in 𝓝[≠] c, (g X ∘ φ) z = ψ z ^ N * A z * ∑ Y, B X Y * g Y z := by
    filter_upwards [htend.eventually (w048693 X), w451795 X, nhdsWithin_le_nhds hφ,
      Filter.eventually_all.2 w048693] with z h1 h2 h3 h5
    rw [Function.comp_apply, h1, h3, h2, mul_pow]
    simp only [h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have := w234559 ((hg X).comp_of_eq hφc w702656) (by fun_prop) hcomp
  simpa [w702656] using this

private lemma w013885 {ι : Type*} [Fintype ι] {c : ℂ} {N k : ℕ} (hk : k < N)
    {Gc g F : ι → ℂ → ℂ} {H : ℂ → ℂ} {v : ι → ℂ} (hg : ∀ X, AnalyticAt ℂ (g X) c)
    (w048693 : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z) (hF : ∀ X, AnalyticAt ℂ (F X) c)
    (hF0 : ∀ X, ∀ l < k, iteratedDeriv l (F X) c = 0) (w612022 : ∀ X, iteratedDeriv k (F X) c = v X)
    (hH : AnalyticAt ℂ H c) (w286148 : ∀ᶠ z in 𝓝[≠] c, ∑ X, F X z * Gc X z = H z) :
    ∑ X, v X * g X c = 0 := by
  choose f hf hfc hFf using fun X => w618943 (hF X) k (hF0 X)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : ∀ᶠ z in 𝓝[≠] c, ∑ X, f X z * g X z = (z - c) ^ (m + 1) * H z := by
    filter_upwards [w286148, self_mem_nhdsWithin, Filter.eventually_all.2 w048693] with z h1 h2 h3
    apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.2 h2))
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [h3 X, hFf X z]
    ring
  have hc := w234559 (by fun_prop) (by fun_prop) h1
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, hfc, w612022] at hc
  have w532320 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have : ∑ X, v X * g X c = k.factorial * ∑ X, v X / k.factorial * g X c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by field_simp
  rw [this, hc, mul_zero]

private lemma w450850 (hO : w828645) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => w949631 (ofComplex z)) c := by
  have h := hO (ofComplex c)
  rw [show ((ofComplex c : ℍ) : ℂ) = c by rw [ofComplex_apply_of_im_pos hc]] at h
  have ha : AnalyticAt ℂ (fun z => w949631 (ofComplex z) - w949631 (ofComplex c)) c := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at h
    split_ifs at h <;> norm_num at h
  exact (ha.add (analyticAt_const (v := w949631 (ofComplex c)))).congr (.of_forall fun z => by simp)

private lemma w256671 (hO : w828645) (P : Polynomial ℂ) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => w404567 P (ofComplex z)) c := by
  have hf : AnalyticAt ℂ (fun z : ℂ => P.eval (w949631 (ofComplex z))) c := by
    simpa using (w450850 hO hc).aeval_polynomial P
  refine ((analyticAt_const (v := (2 * π * Complex.I)⁻¹)).mul hf.deriv).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hc] with z hz
  simp only [w404567]
  rw [ofComplex_apply_of_im_pos hz]
  rfl

private lemma w935269.w634477 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : w935269 F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : MDiff (F X) :=
  (hF.1.1.choose_spec.choose_spec X).1.1

private def w335522 (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (n : ℕ) (c : ℂ) : Prop :=
  ∀ X, ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝[≠] c, h z = (z - c) ^ n * G X (ofComplex z)

private lemma w620861 {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    {c : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => M z i j) c) :
    AnalyticAt ℂ (fun z => (M z).det) c := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private lemma w949688 (hL : w286646) (hW : w341627) (hE : w032589)
    (hG : w673922) (hS : w786731) (w513829 : w207341) (hO : w828645) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (w868476 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (w707638 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ))
    (w286148 : ∀ F, w935269 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = w404567 P τ) {τ₂ : ℍ} (h0 : w949631 τ₂ ≠ 0) (h1 : w949631 τ₂ ≠ 1728)
    {c : ℂ} (hc : 0 < c.im) : ∃ n, w335522 G n c ∧ (c = τ₂ → n = 0) := by
  classical
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
    fun X₀ X => (if X = X₀ then 1 else 0) + (if X = -X₀ then 1 else 0)
  have w573381 : ∀ X₀ X, v X₀ (-X) = v X₀ X := by
    intro X₀ X
    simp only [v, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]
  choose n F a hF w599514 using fun X₀ =>
    w017363 hW hE hG hS w513829 h0 h1 (v X₀) (w573381 X₀)
  choose P hP using fun X₀ i => w286148 (F X₀ i) (hF X₀ i)
  let M : ℂ → Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) ℂ :=
    fun z X₀ X => ∑ i, a X₀ i * F X₀ i X (ofComplex z) +
      ((if X = X₀ then 1 else 0) - (if X = -X₀ then 1 else 0))
  let Hc : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ → ℂ :=
    fun X₀ z => ∑ i, a X₀ i * w404567 (P X₀ i) (ofComplex z)
  have w515705 : ∀ w : ℂ, 0 < w.im → ∀ X₀ X, AnalyticAt ℂ (fun z => M z X₀ X) w := fun w hw X₀ X =>
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (w256234 ((hF X₀ i).w634477 X) hw)).add analyticAt_const
  have w627908 : ∀ X₀, AnalyticAt ℂ (Hc X₀) c := fun X₀ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (w256671 hO _ hc)
  have w317217 : ∀ z : ℂ, D (ofComplex z) ≠ 0 → ∀ X,
      (M z).det * G X (ofComplex z) = ((M z).updateCol X fun X₀ => Hc X₀ z).det := by
    intro z hDz X
    have hmul : (M z) *ᵥ (fun X => G X (ofComplex z)) = fun X₀ => Hc X₀ z := by
      ext X₀
      simp only [Matrix.mulVec, dotProduct, M, Hc, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, w030192 hL w868476 w707638 hDz, sub_self, add_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP X₀ i _ hDz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    have h2 := congrArg (fun w => (M z).adjugate *ᵥ w) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    have h3 := congrFun h2 X
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at h3
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h3
  have w271065 : (M τ₂).det ≠ 0 := by
    have : M τ₂ = (2 : ℂ) • 1 := by
      ext X₀ X
      simp only [M, ofComplex_apply, w599514, v, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases eq_or_ne X X₀ with rfl | h
      · simp only [ite_true]
        ring
      · simp only [h, Ne.symm h, ite_false]
        ring
    rw [this, Matrix.det_smul, Matrix.det_one]
    simp
  have hδ : AnalyticOnNhd ℂ (fun z => (M z).det) {z | 0 < z.im} := fun w hw =>
    w620861 (w515705 w hw)
  have w713276 := w916919 hδ τ₂.im_pos w271065 hc
  obtain ⟨k, w, hw, hwc, w252856⟩ := (hδ c hc).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    fun h => (h.filter_mono nhdsWithin_le_nhds).and w713276 |>.exists.elim fun z hz => hz.2 hz.1
  refine ⟨k, fun X => ⟨fun z => ((M z).updateCol X fun X₀ => Hc X₀ z).det / w z, ?_, ?_⟩, ?_⟩
  · refine (w620861 fun i j => ?_).div hw hwc
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact w627908 i
    · exact w515705 c hc i j
  · filter_upwards [nhdsWithin_le_nhds w252856, w634238 hD hD0 hc,
      nhdsWithin_le_nhds (hw.continuousAt.eventually_ne hwc)] with z h1 h3 h4
    rw [← w317217 z h3 X, h1, smul_eq_mul]
    field_simp
  · rintro rfl
    by_contra hk
    have := w252856.self_of_nhds
    simp only [sub_self, zero_pow hk, zero_smul] at this
    exact w271065 this

private lemma w251713 (hL : w286646) (hO : w828645) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (w868476 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (w707638 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ))
    (w286148 : ∀ F, w935269 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = w404567 P τ) {c : ℂ} (hc : 0 < c.im) {N k : ℕ} (hk : k < N + 1)
    {φ ψ A : ℂ → ℂ} {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {lam : ℂ} (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c)
    (w363611 : ψ c ≠ 0) (hφc : ContinuousAt φ c) (hA : ContinuousAt A c)
    (w605702 : lam * conj (ψ c ^ (N + 1) * A c) = 1)
    (w451795 : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex (φ z)) = A z * ∑ Y, B X Y * G Y (ofComplex z))
    (w560890 : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ, (∀ X, v (-X) = v X) →
      (∀ X, ∑ Y, conj (B X Y) * v Y = lam * v X) →
      ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
        (∀ i, w935269 (F i)) ∧
        ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) c = 0) ∧
          iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) c = v X)
    (hN : w335522 G (N + 1) c) : w335522 G N c := by
  choose g hg w048693 using hN
  have w564942 := w634238 hD hD0 hc
  have hlead := w083821 (Gc := fun X z => G X (ofComplex z)) hφ hψ w363611 hφc hA
    (fun X => (hg X).continuousAt) w048693 w451795
  have heven : ∀ X, g (-X) c = g X c := fun X =>
    w234559 (hg _).continuousAt (hg X).continuousAt (by
      filter_upwards [w048693 (-X), w048693 X, w564942] with z h1 h2 h3
      rw [h1, h2, w030192 hL w868476 w707638 h3])
  have hconj : ∀ X, ∑ Y, conj (B X Y) * conj (g Y c) = lam * conj (g X c) := by
    intro X
    have h := congrArg conj (hlead X)
    simp only [map_mul, map_pow, map_sum] at h w605702
    rw [h]
    linear_combination -(∑ Y, conj (B X Y) * conj (g Y c)) * w605702
  obtain ⟨n, F, a, hF, w394977⟩ := w560890 (fun X => conj (g X c)) (fun X => by simp [heven]) hconj
  choose P hP using fun i => w286148 (F i) (hF i)
  have w118788 := w013885 hk (Gc := fun X z => G X (ofComplex z)) hg w048693
    (F := fun X z => ∑ i, a i * F i X (ofComplex z))
    (fun X => Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (w256234 ((hF i).w634477 X) hc))
    (fun X => (w394977 X).1) (fun X => (w394977 X).2)
    (H := fun z => ∑ i, a i * w404567 (P i) (ofComplex z))
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (w256671 hO _ hc))
    (by
      filter_upwards [w564942] with z hz
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP i _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by ring)
  have hγ : ∀ X, g X c = 0 := by
    have h1 : ((∑ X, ‖g X c‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← w118788]
      push_cast
      exact Finset.sum_congr rfl fun X _ => by rw [Complex.conj_mul']
    rw [Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg _] at h1
    simpa using h1
  intro X
  obtain ⟨Q, hQ⟩ := hg X
  refine ⟨dslope (g X) c, ⟨_, hQ.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [w048693 X, self_mem_nhdsWithin] with z h1 h2
  rw [dslope_of_ne _ h2, slope_def_field, hγ, h1, div_eq_iff (sub_ne_zero.2 h2)]
  ring

private lemma w432667 {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-z)⁻¹ = ModularGroup.S • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.S • ofComplex z), w778411, ofComplex_apply_of_im_pos hz]

private lemma w652204 (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

private lemma w115851 {z : ℂ} (hz : 0 < z.im) :
    ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.T • ofComplex z), w652204, ofComplex_apply_of_im_pos hz]

private lemma w598050 {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {c : ℂ} {φ A : ℂ → ℂ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hφ : AnalyticAt ℂ φ c) (hinj : Injective φ) (hA : AnalyticAt ℂ A c)
    (w451795 : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex z) = A z * ∑ Y, B X Y * G Y (ofComplex (φ z)))
    (h : w335522 G 0 (φ c)) : w335522 G 0 c := by
  choose g hg w048693 using h
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] (φ c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun z hz h => hz (hinj h))
  refine fun X => ⟨fun z => A z * ∑ Y, B X Y * g Y (φ z),
    hA.mul (Finset.analyticAt_fun_sum _ fun Y _ => analyticAt_const.mul ((hg Y).comp hφ)), ?_⟩
  filter_upwards [w451795 X, htend.eventually (Filter.eventually_all.2 w048693)] with z h1 h2
  simp [h1, h2]

private lemma w560295 {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (w868476 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (w432260 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (w707638 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ))
    (w232560 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (g : SL(2, ℤ)) : ∀ τ : ℍ, w335522 G 0 (g • τ : ℍ) ↔ w335522 G 0 τ := by
  classical
  have hS : ∀ τ : ℍ, w335522 G 0 (ModularGroup.S • τ : ℍ) → w335522 G 0 τ := fun τ h => by
    rw [w778411] at h
    have hφ : AnalyticAt ℂ (fun z : ℂ => (-z)⁻¹) τ :=
      analyticAt_id.neg.inv (neg_ne_zero.2 τ.ne_zero)
    refine w598050 (φ := fun z => (-z)⁻¹) (A := fun z => (-z)⁻¹ ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-w624301 X Y)) hφ
      (inv_injective.comp neg_injective) (hφ.pow 2) (fun X => ?_) h
    filter_upwards [w839654 τ.im_pos, w634238 hD hD0 τ.im_pos]
      with z hz hDz
    have h1 := w707638 X _ ((w868476 _).1 hDz)
    rw [w351262, w778411, ← w432667 hz] at h1
    rw [h1, ofComplex_apply_of_im_pos hz, Finset.mul_sum]
    simp only [mul_assoc]
  have hT : ∀ τ : ℍ, w335522 G 0 (ModularGroup.T • τ : ℍ) ↔ w335522 G 0 τ := fun τ => by
    rw [w652204]
    refine ⟨fun h => w598050 (φ := fun z => z + 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then (ZMod.stdAddChar X.det)⁻¹ else 0) (by fun_prop)
      (add_left_injective 1) analyticAt_const (fun X => ?_) h, fun h =>
      w598050 (φ := fun z => z - 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then ZMod.stdAddChar X.det else 0) (by fun_prop)
      sub_left_injective analyticAt_const (fun X => ?_) (by simpa using h)⟩
    · filter_upwards [w839654 τ.im_pos, w634238 hD hD0 τ.im_pos]
        with z hz hDz
      have w713276 : ZMod.stdAddChar X.det ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
      simp [-ModularGroup.sl_moeb, w115851 hz, w232560 X _ hDz, w713276]
    · have hc : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
      filter_upwards [w839654 hc,           w634238 hD hD0 hc] with z hz hDz
      have h1 := w115851 (z := z -          1) (by simpa using hz)
      rw [sub_add_cancel] at h1
      rw [h1] at hDz
      simp [-ModularGroup.sl_moeb, h1, w232560 X _ ((w432260 _).2 hDz)]
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun τ => ⟨hS τ, fun h => hS _ (by rwa [w351262])⟩
    · exact hT
  | one => simp
  | mul x y _ _ hx hy => exact fun τ => by rw [mul_smul, hx, hy]
  | inv x _ hx => exact fun τ => by rw [← hx, smul_inv_smul]

private lemma w752770 (hO : w828645) (τ : ℍ) {φ ψ : ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (τ : ℂ), φ z - τ = (z - τ) * ψ z) (hψ : ContinuousAt ψ τ) (w363611 : ψ τ ≠ 0)
    (hφc : ContinuousAt φ τ)
    (hj : ∀ z : ℂ, 0 < z.im → w949631 (ofComplex (φ z)) = w949631 (ofComplex z)) :
    ψ τ ^ (if w949631 τ = 0 then 3 else if w949631 τ = 1728 then 2 else 1) = 1 := by
  have h := hO τ
  set n : ℕ := if w949631 τ = 0 then 3 else if w949631 τ = 1728 then 2 else 1 with hn
  have w472461 : analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - w949631 τ) τ = n := by
    rw [h, hn]
    split_ifs <;> rfl
  obtain ⟨g, hg, w783857, hfg⟩ :=
    ((w450850 hO τ.im_pos).sub analyticAt_const).analyticOrderAt_eq_natCast.1 w472461
  have key := w083821 (ι := Unit) (N := n) (A := fun _ => 1) (B := fun _ _ => 1)
    (Gc := fun _ z => (w949631 (ofComplex z) - w949631 τ)⁻¹) (g := fun _ z => (g z)⁻¹) hφ hψ w363611 hφc
    continuousAt_const (fun _ => hg.continuousAt.inv₀ w783857) (fun _ => by
      filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z h1 h2
      have h3 : (z - τ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h2)
      simp only [Pi.sub_apply, smul_eq_mul] at h1
      rw [h1, mul_inv, mul_inv_cancel_left₀ h3])
    (fun _ => (w839654 τ.im_pos).mono fun z hz => by simp [hj z hz]) ()
  simpa [w783857] using key.symm

open scoped Manifold in
theorem w788613 (hL : w286646) (hW : w341627) (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341) (hR : w964972) (w725057 : w871048) (hO : w828645) (hp : 1000 ≤ p) {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D)
    (hD0 : ∃ τ, D τ ≠ 0) (w378007 : ∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ)
    (w868476 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (w432260 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (w707638 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ))
    (w232560 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (w286148 : ∀ F, w935269 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = w404567 P τ) :
    ∃ G' : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, (∀ X, MDiff (G' X)) ∧ ∀ X τ, D τ ≠ 0 → G' X τ = G X τ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Complex.exp (2 * π * Complex.I / 3) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ρ 3 := by
    simpa [hρ] using Complex.isPrimitiveRoot_exp 3 three_ne_zero
  have w600184 : ρ ^ 3 = 1 := hprim.pow_eq_one
  have w337119 : ρ ^ 2 + ρ + 1 = 0 := by
    rw [← hprim.geom_sum_eq_zero (by norm_num)]
    simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  have w314571 : 0 < ρ.im := by
    rw [hρ, show 2 * π * Complex.I / 3 = (2 * π / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have w653026 : ρ + 1 ≠ 0 := fun h => by simp [eq_neg_of_add_eq_zero_left h] at w314571
  have w975063 : -ρ / (ρ + 1) = ρ ^ 2 := by
    rw [div_eq_iff w653026]
    linear_combination -w600184 - w337119
  have w582034 : conj ρ = ρ ^ 2 := by
    rw [← Complex.inv_eq_conj (hprim.norm'_eq_one three_ne_zero)]
    exact inv_eq_of_mul_eq_one_right (by linear_combination w600184)
  have hI : 0 < Complex.I.im := by simp
  have w683984 : ∀ᶠ z in 𝓝 Complex.I, (-z)⁻¹ - Complex.I = (z - Complex.I) * (-Complex.I / z) := by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with z hz
    field_simp
    linear_combination -Complex.I_sq
  have w972214 : ContinuousAt (fun z => -Complex.I / z) Complex.I :=
    continuousAt_const.div continuousAt_id Complex.I_ne_zero
  have w906234 : ContinuousAt (fun z : ℂ => (-z)⁻¹) Complex.I :=
    continuousAt_id.neg.inv₀ (neg_ne_zero.2 Complex.I_ne_zero)
  have w072958 : -Complex.I / Complex.I = -1 := by rw [neg_div, div_self Complex.I_ne_zero]
  have w133902 : ∀ᶠ z in 𝓝 ρ, (-(z + 1))⁻¹ - ρ = (z - ρ) * (-ρ / (z + 1)) := by
    filter_upwards [(by fun_prop : ContinuousAt (· + 1) ρ).eventually_ne w653026] with z hz
    field_simp
    linear_combination -w337119
  have w148321 : ContinuousAt (fun z => -ρ / (z + 1)) ρ := continuousAt_const.div (by fun_prop) w653026
  have w549761 : ContinuousAt (fun z : ℂ => (-(z + 1))⁻¹) ρ :=
    ContinuousAt.inv₀ (by fun_prop) (neg_ne_zero.2 w653026)
  have w401770 : ρ ^ 2 ≠ 0 := pow_ne_zero _ (hprim.ne_zero three_ne_zero)
  have hST : ∀ z : ℂ, 0 < z.im →
      ofComplex (-(z + 1))⁻¹ = ModularGroup.S • ModularGroup.T • ofComplex z := fun z hz => by
    rw [w432667 (by simpa using hz), w115851 hz]
  have w940972 : ∀ (g : SL(2, ℤ)) τ, w949631 (g • τ) = w949631 τ := fun g τ =>
    ((w725057.2 τ _).2 ⟨g, rfl⟩).symm
  have w187398 : w949631 ⟨_, hI⟩ = 1728 := by
    have := w752770 hO ⟨_, hI⟩ w683984 w972214 (by simp [w072958]) w906234 fun z hz => by
      rw [w432667 hz, w940972]
    simp only [w072958] at this
    by_contra h1
    rw [ite_eq_right h1] at this
    split_ifs at this <;> norm_num at this
  have w501033 : w949631 ⟨_, w314571⟩ = 0 := by
    have := w752770 hO ⟨_, w314571⟩ w133902 w148321 (w975063 ▸ w401770) w549761 fun z hz => by
      rw [hST z hz, w940972, w940972]
    simp only [w975063] at this
    by_contra h1
    rw [ite_eq_right h1, ← pow_mul, hprim.pow_eq_one_iff_dvd] at this
    split_ifs at this <;> norm_num at this
  obtain ⟨τ₂, hτ₂⟩ := w725057.1 1
  have hdesc : ∀ c : ℂ, 0 < c.im → (∀ N, w335522 G (N + 1) c → w335522 G N c) → w335522 G 0 c := by
    intro c hc h
    obtain ⟨n, hn, -⟩ := w949688 hL hW hE hG hS w513829 hO hD hD0 w868476 w707638 w286148 (τ₂ := τ₂)
      (by simp [hτ₂]) (by norm_num [hτ₂]) hc
    exact Nat.decreasingInduction (fun N _ => h N) hn n.zero_le
  have w661988 : w335522 G 0 Complex.I := by
    refine hdesc _ hI fun N => w251713 hL hO hD hD0 w868476 w707638 w286148 hI (k := N % 2)
      (Nat.lt_succ_of_le (Nat.mod_le N 2)) (A := fun z => z ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-w624301 X Y)) (lam := (-1) ^ (N % 2))
      w683984 w972214 (by simp [w072958]) w906234 (by fun_prop) ?_ (fun X => ?_) fun v w573381 hU =>
        w768294 hW hE hG hS w513829 hR hO hp _ (Nat.mod_lt N two_pos) v w573381
          fun X => ?_
    · rw [w072958, Complex.I_sq, ← neg_one_pow_eq_pow_mod_two, pow_succ]
      simp [← mul_pow]
    · filter_upwards [w839654 hI, w634238 hD hD0 hI] with z hz hDz
      rw [w432667 hz, w707638 X _ hDz, Finset.mul_sum, ofComplex_apply_of_im_pos hz]
      simp only [mul_assoc]
    · rw [← hU X, w390277, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have w843600 : w335522 G 0 ρ := by
    refine hdesc _ w314571 fun N => w251713 hL hO hD hD0 w868476 w707638 w286148 w314571 (k := N % 3)
      (Nat.lt_succ_of_le (Nat.mod_le N 3)) (A := fun z => (z + 1) ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-w624301 X Y) * ZMod.stdAddChar Y.det)
      (lam := ρ ^ (2 * (N % 3))) w133902 w148321 (w975063 ▸ w401770) w549761 (by fun_prop) ?_ (fun X => ?_)
      fun v w573381 hU => hρ ▸ w279968 hW hE hG hS w513829 hR hO hp _
        (Nat.mod_lt N three_pos) v w573381 fun X => ?_
    · have h1 : ρ + 1 = -ρ ^ 2 := by linear_combination w337119
      rw [w975063, h1, neg_sq, map_mul, map_pow, map_pow, map_pow, map_pow, w582034]
      simp only [← pow_mul, ← pow_add]
      rw [hprim.pow_eq_one_iff_dvd]
      omega
    · filter_upwards [w839654 w314571, w634238 hD hD0 w314571]
        with z hz hDz
      rw [hST z hz, w707638 X _ ((w432260 _).1 hDz), Finset.mul_sum, w652204]
      simp only [w232560 _ _ hDz, mul_assoc]
      rw [ofComplex_apply_of_im_pos hz]
    · rw [← hρ, ← hU X, w390277, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have w264725 : ∀ τ : ℍ, w335522 G 0 τ := fun τ => by
    by_cases h0 : w949631 τ = 0
    · obtain ⟨g, rfl⟩ := (w725057.2 _ τ).1 (w501033.trans h0.symm)
      exact (w560295 hD hD0 w868476 w432260 w707638 w232560 g _).2 w843600
    by_cases h1 : w949631 τ = 1728
    · obtain ⟨g, rfl⟩ := (w725057.2 _ τ).1 (w187398.trans h1.symm)
      exact (w560295 hD hD0 w868476 w432260 w707638 w232560 g _).2 w661988
    obtain ⟨n, hn, w143865⟩ := w949688 hL hW hE hG hS w513829 hO hD hD0 w868476 w707638 w286148 h0 h1 τ.im_pos
    exact w143865 rfl ▸ hn
  choose h hh w739744 using w264725
  simp only [pow_zero, one_mul] at w739744
  have heq : ∀ X τ, D τ ≠ 0 → h τ X τ = G X τ := fun X τ hτ => by
    simpa using w234559 (hh τ X).continuousAt
      (UpperHalfPlane.mdifferentiableAt_iff.1 (w378007 X τ hτ)).continuousAt (w739744 τ X)
  refine ⟨fun X τ => h τ X τ, fun X τ => UpperHalfPlane.mdifferentiableAt_iff.2 ?_, heq⟩
  refine (hh τ X).differentiableAt.congr_of_eventuallyEq ?_
  rw [← nhdsNE_sup_pure]
  refine eventually_sup.2 ⟨?_, by simp⟩
  filter_upwards [w739744 τ X, w634238 hD hD0 τ.im_pos] with z h1 h2
  rw [h1, Function.comp_apply, heq X _ h2]

end w387988
