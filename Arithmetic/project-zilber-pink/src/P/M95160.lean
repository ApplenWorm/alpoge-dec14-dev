import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w580911

open scoped NNReal ENNReal Topology
open Filter w211692.B

noncomputable section

theorem w292912 {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem w618743 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (w081924 : ∀ x y, L (x + y) = L x + L y) (w239453 : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := w081924, map_smul' := w239453 } : E →ₗ[ℂ] F)).analyticAt x

theorem w828480 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (w081924 : ∀ x y, L (x + y) = L x + L y) (w239453 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using w239453 0 0
  have := (w618743 L w081924 w239453 0).continuousAt.tendsto
  rwa [h0] at this

theorem w097514 {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem w224329 (w306269 : w888116) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ w636764 σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, w982518 (fun _ => δ') (F i) < ⊤ := by
  simp only [w636764, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := w097514 (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' w472162 i => lt_of_le_of_lt
    (w306269 σ _ _ (fun j => w472162.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem w831070 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : w982518 (fun _ => δ) f < ⊤) : f ∈ w636764 σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem w210013 (w123217 : w760026) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ w697864 ρ) (hg : g ∈ w697864 ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • w595827 y α) (ev f y) ∧
      ‖ev f y‖ ≤ (w982518 ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  w123217 σ ℂ (by simp) ρ y hy f hf g hg

theorem v863023 (w987393 : w494149) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ w697864 ρ) (hg : g ∈ w697864 ρ) : f + g ∈ w697864 ρ :=
  lt_of_le_of_lt (w987393 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem v981480 (w987393 : w494149) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ w697864 ρ) : c • f ∈ w697864 ρ := by
  show w982518 ρ (c • f) < ⊤
  rw [(w987393 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem w054416 {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem v609111 (w987393 : w494149) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ w697864 ρ) (hg : g ∈ w697864 ρ) : f - g ∈ w697864 ρ := by
  rw [w054416]; exact v863023 w987393 hf (v981480 w987393 _ hg)

theorem v617376 (w273578 : w371885) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ w697864 ρ) (hg : g ∈ w697864 ρ) : f * g ∈ w697864 ρ :=
  lt_of_le_of_lt (w273578 σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem v450447 (w987393 : w494149) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ w697864 ρ) : ∑ i ∈ s, F i ∈ w697864 ρ := by
  refine Finset.sum_induction F (fun g => g ∈ w697864 ρ) (fun a b ha hb => v863023 w987393 ha hb) ?_ h
  show w982518 ρ 0 < ⊤
  rw [w113202]; exact ENNReal.zero_lt_top

theorem w156287 (w987393 : w494149) (w123217 : w760026) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ w697864 ρ) (hg : g ∈ w697864 ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [w054416, (w210013 w123217 hy hf (v981480 w987393 (-1) hg)).2.2.1, (w210013 w123217 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem w578064 (w987393 : w494149) (w123217 : w760026) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ w697864 ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev w588466; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (w210013 w123217 hy (h a (Finset.mem_insert_self a s))
        (v450447 w987393 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem w204197 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    w595827 (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold w595827
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem w662242 {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev w588466
  rw [tsum_eq_single 0]
  · simp [w204197]
  · intro b hb; simp [w204197, hb]

theorem w886437 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = w595827 y α := by
  classical
  unfold ev w588466
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem w910043 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    w982518 ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold w982518
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem w354640 (w895873 : w078233) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ w636764 σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (w895873 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem w329168 {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem w727013 {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem w961188 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem w827479 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem w640119 {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem w184332 (w784561 : w429064) : w211692.F.w652590 := by
  intro M r h hh w159613 hrk
  have w083319 : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (v511422 h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [v511422, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := w784561 (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ w557112 => by
      rw [w083319] at w557112
      filter_upwards [w159613 k e₁ e₂ w557112] with x hx
      rw [w083319]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (v511422 h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank v511422
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def w285984 {Λ w373012 I : Type} (v : Λ ⊕ (w373012 ⊕ I) → ℂ) : (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def w082866 {Λ w373012 I : Type} (w : (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ)) : Λ ⊕ (w373012 ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem w692483 {Λ w373012 I : Type} [Fintype Λ] [Fintype w373012] [Fintype I] :
    Tendsto (w082866 (Λ := Λ) (w373012 := w373012) (I := I)) (𝓝 0) (𝓝 0) :=
  w828480 _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def w228932 {w373012 I : Type} [Fintype w373012] [Fintype I] {n : ℕ} (α : I → Fin n) : w373012 ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem w325986 {w373012 I : Type} [Fintype w373012] [Fintype I] {n : ℕ} (α : I → Fin n) (k : w373012 ⊕ I) :
    w228932 α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def w612121 (w373012 I : Type) [Fintype I] : Finset (w373012 ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem w654994 (w373012 I : Type) [Fintype w373012] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (w373012 ⊕ I) ℂ) (ν : w373012 → ℂ) (t : I → ℂ) :
    ev (w130215 (w612121 w373012 I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (w228932 α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have w246726 : Function.Injective (w228932 (w373012 := w373012) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [w325986, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : w373012 ⊕ I →₀ ℕ, ∑ k ∈ w612121 w373012 I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [w612121, Finset.sum_map]
  unfold ev w588466
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image w228932)]
  · rw [Finset.sum_image (fun a _ b _ h => w246726 h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have w500537 : (∑ k ∈ w612121 w373012 I, (w228932 α) k) < n ∧ ∀ k, k ∉ w612121 w373012 I → (w228932 α) k = 0 := by
        refine ⟨by rw [hS]; simpa [w325986] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [w612121]) hk
      simp only [w292912, w130215]
      rw [if_pos w500537]
      simp [w595827, Fintype.prod_sum_type, w325986, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [w292912, w130215]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ w612121 w373012 I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [w612121])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [w325986]; exact (hc.2 (Sum.inl j) (by simp [w612121])).symm
        · rfl
    · simp

theorem w807376 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : w982518 ρ (w130215 S n f) ≤ w982518 ρ f := by
  unfold w982518
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [w292912, w130215]
  split_ifs <;> simp

def w097754 {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem w154890 (w987393 : w494149) (w306269 : w888116) (w123217 : w760026) (w895873 : w078233) (w263003 : w827510) (w645917 : w525363)
    (w731385 : w370010) : w211692.F.w604587 := by
  intro Λ w373012 I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (w285984 v)) 0 :=
    AnalyticAt.comp (g := φ) (f := w285984) (x := 0) hφ
      (w618743 (w285984 (Λ := Λ) (w373012 := w373012) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, w596599, hfe⟩ := (w895873 _ _).mp hφ'
  obtain ⟨ρ₀, w150613, w067040⟩ := w224329 w306269 (fun _ : Unit => fs) (fun _ => w596599)
  have hW : w982518 (fun _ => ρ₀) fs < ⊤ := w067040 ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : w373012 ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : w982518 (fun _ => ρ₀) fs =
      ∑' β : w373012 ⊕ I →₀ ℕ, w982518 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := w645917 Λ (w373012 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have w721173 : ∀ β : w373012 ⊕ I →₀ ℕ, w982518 (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : w982518 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ w982518 (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => w982518 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact w640119 (lt_of_le_of_lt h1 hW) (w961188 w150613 β)
  set W₀ : ℝ := (w982518 (fun _ => ρ₀) fs).toReal with w783065
  set w189078 : ℝ := ∑ α : I → Fin n', (w982518 (fun _ : Λ => ρ₀) (slice fs (w228932 (w373012 := w373012) α))).toReal
    with w190810
  have w800889 : 0 ≤ w189078 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have w547309 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨w189078 + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (w228932 (w373012 := w373012) α)),
    fun α => w354640 w895873 (w831070 w150613 (w721173 _)), ?_⟩
  have w000881 : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ)), φ w = ev fs (w082866 w) :=
    w692483.eventually hfe
  filter_upwards [w000881, w329168 (E := (Λ → ℂ) × (w373012 → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast w150613)] with w hw w387345
  rcases w with ⟨lam, ν, t⟩
  have w912840 : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) w387345
  have w359384 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) w387345
  have w187204 : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) w387345
  have w605702 : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans w912840.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans w359384.le
    · exact (norm_le_pi_norm t i).trans w187204.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (w228932 (w373012 := w373012) α)) lam‖ ≤ w189078 := by
    intro α
    refine ((w210013 w123217 (ρ := fun _ => ρ₀) w605702 (w721173 (w228932 α)) (w721173 (w228932 α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (w982518 (fun _ : Λ => ρ₀) (slice fs (w228932 (w373012 := w373012) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (w373012 ⊕ I) ℂ := w097754 fs lam with hg
  have w053551 : w982518 (fun _ => ρ₀) g ≤ w982518 (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold w982518
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact w727013 (w721173 β).ne
      (w210013 w123217 (ρ := fun _ => ρ₀) w605702 (w721173 β) (w721173 β)).2.1
  have w890107 : w982518 (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt w053551 hW
  have w520554 : w982518 (Sum.elim (fun _ : Λ => ρ₀) (fun _ : w373012 ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have w735067 : ev g (Sum.elim ν t) = ev fs (w082866 (lam, ν, t)) :=
    (w731385.1 Λ (w373012 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs w520554 lam (Sum.elim ν t) w605702 hx).tsum_eq
  have w800715 : w130215 (w612121 w373012 I) n' g ∈ w697864 (fun _ => ρ₀) :=
    lt_of_le_of_lt (w807376 _ _ _ _) w890107
  have hsub := w156287 w987393 w123217 hx (show g ∈ w697864 (fun _ => ρ₀) from w890107) w800715
  have w159769 := w654994 w373012 I n' g ν t
  have hB := w263003 (w373012 ⊕ I) (w612121 w373012 I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) w150613
    (by exact_mod_cast w187204.le) (by exact_mod_cast w359384.le) w890107
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [w612121])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [w612121]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (w228932 (w373012 := w373012) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - w130215 (w612121 w373012 I) n' g) (Sum.elim ν t) := by
    rw [hsub, w159769, w735067, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have w948687 : (w982518 (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne w053551
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have w367731 : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right w948687 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg w547309 (mul_nonneg (pow_nonneg hq n') w367731),
    mul_nonneg w547309 (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg w800889 (add_nonneg (pow_nonneg hr1 n') w367731),
    mul_nonneg w547309 (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg w547309 (mul_nonneg hq w367731)]

def w450806 {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def w893803 {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def w453429 {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (w893803 k)

theorem w102774 {Y : Type} : Function.Injective (w893803 (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [w893803] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem w350781 {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    w595827 (w450806 (Y := Y) u) (w893803 k) = u ^ (k ()) := by
  simp [w595827, Fintype.prod_option, w450806, w893803, Finsupp.single_apply]

theorem w931309 (v : Unit → ℂ) (k : Unit →₀ ℕ) : w595827 v k = v () ^ (k ()) := by
  simp [w595827]

theorem w860641 {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (w450806 u) = ev (w453429 P) (fun _ => u) := by
  unfold ev w588466
  rw [← (w102774 (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • w595827 (w450806 u) α)]
  · refine tsum_congr fun k => ?_
    simp only [w292912, w453429, w350781, w931309]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : w595827 (w450806 u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold w595827
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [w450806, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [w893803]
    · simp [w893803, hz y]

theorem w213235 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (w893803 k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, w893803, Finsupp.single_apply]

theorem w931744 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    w982518 (fun _ => ρ) (w453429 P) ≤ w982518 (fun _ => ρ) P := by
  unfold w982518
  have := ENNReal.tsum_comp_le_tsum_of_injective (w102774 (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [w213235] at this
  exact this

theorem w559404 (w273578 : w371885) (w306269 : w888116) (w123217 : w760026) (w895873 : w078233) (w313823 : w004209)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ w636764 (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (w472461 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have w745081 : Tendsto (w450806 (Y := Y)) (𝓝 0) (𝓝 0) :=
    w828480 _ (fun x y => by funext o; rcases o with _ | y <;> simp [w450806])
      (fun c x => by funext o; rcases o with _ | y <;> simp [w450806])
  have w577635 : AnalyticAt ℂ (fun u : ℂ => P (w450806 u)) 0 :=
    AnalyticAt.comp (g := P) (f := w450806) (x := 0)
      (by have h0 : w450806 (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (w618743 _ (fun x y => by funext o; rcases o with _ | y <;> simp [w450806])
        (fun c x => by funext o; rcases o with _ | y <;> simp [w450806]) 0)
  obtain ⟨g, hg, hg0, w112245⟩ := (w577635.analyticOrderAt_eq_natCast).mp w472461
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    w828480 _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (w618743 _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, w961053⟩ := (w895873 Unit _).mp hG
  obtain ⟨ρ₁, w784983, w045124⟩ := w224329 w306269 (fun _ : Unit => gt) (fun _ => hgt)
  have w676054 : gt ∈ w697864 (fun _ : Unit => ρ₁) := w045124 ρ₁ le_rfl ()
  set w855402 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with w419022
  have hXB : w855402 ∈ w697864 (fun _ : Unit => ρ₁) := by
    show w982518 _ w855402 < ⊤
    rw [w419022, w910043]; exact lt_top_iff_ne_top.mpr (w827479 _ _)
  have w285732 := v617376 w273578 hXB w676054
  have hq : w453429 Ps ∈ w636764 Unit := by
    obtain ⟨ρ₂, w885717, w310396⟩ := w224329 w306269 (fun _ : Unit => Ps) (fun _ => hPs)
    exact w831070 w885717 (lt_of_le_of_lt (w931744 ρ₂ Ps) (w310396 ρ₂ le_rfl ()))
  have heq : w453429 Ps = w855402 * gt := by
    refine w313823 _ hq _ (w831070 w784983 w285732) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (w450806 (v ())) = ev Ps (w450806 (v ())) :=
      (w745081.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (w450806 (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually w112245
    filter_upwards [h1, h2, w961053, w329168 (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast w784983)]
      with v hv1 w291978 w677075 w085552
    have w920957 : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans w085552.le
    rw [(w210013 w123217 hy hXB w676054).2.2.2.1, w419022, w886437, w931309, ← w920957, ← w860641, ← hv1, w291978]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [w920957, ← w677075]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (w855402 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (w893803 (Finsupp.single () k))
    simp [w893803]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, w419022, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, w419022, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← w662242, ← w961053.self_of_nhds]
    exact hg0

def w071377 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem w311653 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    w071377 γ i o = o.elim i fun y => γ y := rfl

def w749423 {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (w071377 γ i)

theorem w425107 {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => w071377 γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [w311653] using DFunLike.congr_fun h (some y)

theorem w969423 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (w071377 γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, w311653]

theorem w376633 {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    w595827 w (w071377 γ i) = w none ^ i * w595827 (fun y => w (some y)) γ := by
  simp [w595827, Fintype.prod_option, w311653]

theorem w958971 {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ w697864 (fun _ => ρ)) (i : ℕ) : w749423 R i ∈ w697864 (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * w982518 (fun _ => ρ) (w749423 R i) ≤ w982518 (fun _ => ρ) R := by
    unfold w982518
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (w425107 (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [w969423] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [w292912, w749423]; ring
  have h2 : w982518 (fun _ => ρ) (w749423 R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact w640119 h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem w315312 {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (w749423 R i) • w595827 (fun y => w (some y)) γ)
      (ev (w749423 R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (w749423 R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • w595827 w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (w749423 R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (w425107 (Y := Y) i).hasSum_iff]
    · have w990265 : (F i ∘ fun γ => w071377 γ i) = fun γ =>
          (MvPowerSeries.coeff γ (w749423 R i) • w595827 (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, w311653, Option.elim_none, if_true, w292912, w749423,
          w376633, smul_eq_mul]
        ring
      rw [w990265]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [w311653, h]⟩ hα
      · rfl
  have w264725 := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev w588466 at *
  rw [← w264725.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem w085436 (w987393 : w494149) (w273578 : w371885) (w306269 : w888116) (w123217 : w760026) (w895873 : w078233) (w313823 : w004209)
    (w726416 : w073053) : w211692.F.w283145 := by
  intro Y _ P μ hP w472461 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (w895873 _ P).mp hP
  obtain ⟨fs, w596599, hfe⟩ := (w895873 _ f).mp hf
  obtain ⟨hk, hμ⟩ := w559404 w273578 w306269 w123217 w895873 w313823 P μ Ps hPs hPe hP w472461
  obtain ⟨h, hh, hR⟩ := w726416 Y Ps μ hPs hk hμ fs w596599
  obtain ⟨ρ, hρ, w067040⟩ := w224329 w306269 ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have w982678 : Ps ∈ w697864 (fun _ => ρ) := by show w982518 _ _ < ⊤; simpa using w067040 ρ le_rfl 0
  have hfB : fs ∈ w697864 (fun _ => ρ) := by show w982518 _ _ < ⊤; simpa using w067040 ρ le_rfl 1
  have w659220 : h ∈ w697864 (fun _ => ρ) := by show w982518 _ _ < ⊤; simpa using w067040 ρ le_rfl 2
  set R := fs - h * Ps with w726349
  have w002306 : h * Ps ∈ w697864 (fun _ => ρ) := v617376 w273578 w659220 w982678
  have w544230 : R ∈ w697864 (fun _ => ρ) := v609111 w987393 hfB w002306
  refine ⟨ev h, fun i => ev (w749423 R i), w354640 w895873 hh,
    fun i => w354640 w895873 (w831070 hρ (w958971 hρ R w544230 i)), ?_⟩
  filter_upwards [hPe, hfe, w329168 (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 w503105 w466624
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans w466624.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have w554030 := w315312 μ R hR w
    (fun i => (w210013 w123217 hy' (w958971 hρ R w544230 i) (w958971 hρ R w544230 i)).1)
  have w022506 : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [w503105, w022506, (w210013 w123217 hy w544230 w002306).2.2.1, (w210013 w123217 hy w659220 w982678).2.2.2.1, w554030, hw1]
  ring

theorem w892270 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (w081924 : ∀ x y, L (x + y) = L x + L y) (w239453 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using w239453 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (w618743 L w081924 w239453 0)

theorem w694395 (w645917 : w525363) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : w982518 (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    w982518 (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := w645917 Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : w982518 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ w982518 (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => w982518 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact w640119 (lt_of_le_of_lt h1 hf) (w961188 hδ β)

theorem w095755 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    w380442 γ β (Sum.inl a) = γ a := by
  simp [w380442, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem w966250 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    w380442 γ β (Sum.inr x) = β x := by
  simp [w380442, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem w413203 {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem w782122 {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem w843561 {Y R w373012 : Type} (γ : Y ⊕ (R ⊕ w373012) →₀ ℕ) (j : w373012) :
    w028931 γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [w028931, w782122]

open Classical in
theorem w085411 {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (w639974 (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, w639974, w380442, w292912, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem w538010 (w645917 : w525363) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : w982518 (fun _ => δ) (w639974 (X := X) a) = w982518 (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := w645917 Λ X (fun _ => δ) (fun _ => δ) (w639974 (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [w085411, wt]
  · intro b hb; simp [w085411, hb, w113202]

theorem w296418 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : w211692.F.mono v α = w595827 v α := by
  unfold w211692.F.mono w595827
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem w743808 {I w373012 : Type} [Fintype I] [Fintype w373012] (t : I → ℂ) (ν : w373012 → ℂ)
    (β : I ⊕ w373012 →₀ ℕ) :
    w595827 (Sum.elim t ν) β = w211692.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      w211692.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [w296418, w296418]
  simp only [w595827, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, w413203, w782122]

theorem w427686 {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (w045681 (Λ := Λ) β) (Sum.elim l x) = w595827 x β := by
  unfold w045681
  rw [w886437]
  simp [w595827, Fintype.prod_sum_type, w095755, w966250]

theorem w946398 {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    w982518 (fun _ => δ) (w045681 (Λ := Λ) β) < ⊤ := by
  unfold w045681
  rw [w910043]; exact lt_top_iff_ne_top.mpr (w827479 _ _)

theorem w684887 {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem w728799 {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem w302343 {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : w982518 (fun _ => δ) (w699407 e f) = w982518 (fun _ => δ) f := by
  unfold w982518
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, w728799]
  simp only [w292912, w699407, w684887]

def w473471 (Λ I R w373012 : Type) : (Λ ⊕ I) ⊕ (R ⊕ w373012) ≃ (Λ ⊕ R) ⊕ (I ⊕ w373012) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def w074208 {Λ R I w373012 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (w373012 → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ w373012) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def w690060 {Λ I w373012 : Type} (v : (Λ ⊕ I) ⊕ w373012 → ℂ) : (Λ → ℂ) × (I → ℂ) × (w373012 → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def v804937 {Λ R I w373012 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (w373012 → ℂ)) : (Λ ⊕ I) ⊕ w373012 → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem w195358 (w987393 : w494149) (w273578 : w371885) (w306269 : w888116) (w123217 : w760026) (w895873 : w078233) (w645917 : w525363)
    (w731385 : w370010) (w122810 : w442963) (w853627 : w455145) : w211692.F.w104877 := by
  intro Λ I w373012 _ _ _ ℓ lt hlt w081924 h0 κ
  classical
  obtain ⟨r, β, β', hββ', w700430⟩ := w853627 (Λ ⊕ I) w373012 ℓ lt hlt w081924 h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have w763155 : AnalyticAt ℂ (fun v => Φ (w690060 v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := w690060) (x := 0) hΦ
      (w618743 (w690060 (Λ := Λ) (I := I) (w373012 := w373012)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨w617519, hΦs, w282888⟩ := (w895873 _ _).mp w763155
  obtain ⟨w418848, w851040, w983973, w487653, w672200, w860482, w182288, heval⟩ := w700430 w617519 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ w373012)) ℂ := w699407 (w473471 Λ I (Fin r) w373012) w418848 with hΨ
  have w490662 : Ψ ∈ w636764 _ := by
    obtain ⟨δ, hδ, w424388⟩ := w224329 w306269 (fun _ : Unit => w418848) (fun _ => w851040)
    exact w831070 hδ (by rw [hΨ, w302343]; exact w424388 δ le_rfl ())
  obtain ⟨A, U, hA, hU, w554030⟩ := w122810 (Λ ⊕ Fin r) (I ⊕ w373012) Ψ w490662
  obtain ⟨δ, hδ, w424388⟩ := w224329 w306269
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact w490662
      · exact (hU b.1 b.2).1)
  have w156728 : Ψ ∈ w697864 (fun _ => δ) := w424388 δ le_rfl none
  have w109544 : ∀ b ∈ A, U b ∈ w697864 (fun _ => δ) := fun b hb => w424388 δ le_rfl (some ⟨b, hb⟩)
  have w707768 : ∀ b, slice Ψ b ∈ w697864 (fun _ => δ) := fun b => w694395 w645917 hδ Ψ w156728 b
  have w852710 : ∀ b, w639974 (X := I ⊕ w373012) (slice Ψ b) ∈ w697864 (fun _ => δ) := fun b => by
    show w982518 _ _ < ⊤; rw [w538010 w645917]; exact w707768 b
  have w808262 : ∀ b : I ⊕ w373012 →₀ ℕ, w045681 (Λ := Λ ⊕ Fin r) b ∈ w697864 (fun _ => δ) :=
    fun b => w946398 δ b
  have w188098 : ∀ b ∈ A, w639974 (X := I ⊕ w373012) (slice Ψ b) * w045681 b * U b ∈ w697864 (fun _ => δ) :=
    fun b hb => v617376 w273578 (v617376 w273578 (w852710 b) (w808262 b)) (w109544 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (w074208 w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨w087246, w094685, rfl⟩ := hx
    obtain ⟨w105579, w423175, rfl⟩ := hy
    obtain ⟨w747348, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp w094685)
    obtain ⟨w583709, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp w423175)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ w373012) →₀ ℕ, MvPowerSeries.coeff γ w418848 ≠ 0 ∧
        w028931 γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have w713276 := hA b hb
      obtain ⟨w331914, w528902⟩ : ∃ w331914, slice Ψ b w331914 ≠ 0 := by
        by_contra hc; push Not at hc; exact w713276 (funext hc)
      refine ⟨Finsupp.equivMapDomain (w473471 Λ I (Fin r) w373012).symm (w380442 w331914 b), w528902, ?_⟩
      ext j
      rw [w843561, w782122, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact w966250 w331914 b (Sum.inr j)
    obtain ⟨w674276, h1, e1⟩ := hnz w747348 hb1
    obtain ⟨w780643, h2, e2⟩ := hnz w583709 hb2
    rw [← e1, ← e2] at hxy ⊢
    exact w983973 w674276 w780643 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨w892270 (w354640 w895873 (w831070 hδ (w707768 b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      w892270 (w354640 w895873 (hU b hb).1) w074208
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : w074208 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (w373012 → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (w074208 0) = 1
    rw [hc0, w662242]
    have h1 : MvPowerSeries.coeff (w380442 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ w373012)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : w380442 (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ w373012 →₀ ℕ) = 0 := by simp [w380442]
    rw [hs0] at h1
    rw [h1]; simp
  · have w831488 : Tendsto (v804937 (Λ := Λ) (R := Fin r) (I := I) (w373012 := w373012)) (𝓝 0) (𝓝 0) :=
      w828480 _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have w039659 := w831488.eventually w282888
    have hε : 0 < min (min (w487653 : ℝ) ((w487653 : ℝ) ^ w182288)) (δ : ℝ) := by
      have : (0 : ℝ) < w487653 := by exact_mod_cast w672200
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [w039659, w329168 (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (w373012 → ℂ)) _ hε]
      with w hw1 w503105 hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have w570428 : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have w074350 : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have w809400 : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < w487653 :=
      lt_of_lt_of_le w503105 ((min_le_left _ _).trans (min_le_left _ _))
    have w304552 : ‖(a, l, t, ν)‖ < (w487653 : ℝ) ^ w182288 :=
      lt_of_lt_of_le w503105 ((min_le_left _ _).trans (min_le_right _ _))
    have w078760 : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le w503105 (min_le_right _ _)
    have w376869 := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans w074350) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans w809400) hm1)
      (fun i => ((norm_le_pi_norm l i).trans w570428).trans w304552.le)
      (fun i => by rw [← w296418, ← w296418]; exact hrel i)
    have w865262 : ∀ k, ‖w074208 (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans w078760.le
      · exact ((norm_le_pi_norm l i).trans w570428).trans w078760.le
      · exact ((norm_le_pi_norm t i).trans w074350).trans w078760.le
      · exact ((norm_le_pi_norm ν i).trans w809400).trans w078760.le
    have w846554 : ev Ψ (w074208 (a, l, t, ν)) = ev w418848 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, w731385.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have w955078 : ev Ψ (w074208 (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        w595827 (Sum.elim t ν) b * ev (U b) (w074208 (a, l, t, ν)) := by
      conv_lhs => rw [w554030]
      rw [w578064 w987393 w123217 w865262 A (fun b => w639974 (X := I ⊕ w373012) (slice Ψ b) * w045681 b * U b)
        w188098]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(w210013 w123217 w865262 (v617376 w273578 (w852710 b) (w808262 b)) (w109544 b hb)).2.2.2.1,
        (w210013 w123217 w865262 (w852710 b) (w808262 b)).2.2.2.1]
      congr 2
      · exact w731385.2.1 (Λ ⊕ Fin r) (I ⊕ w373012) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact w427686 b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have w121965 : Φ (a, t, ν) = ev w617519 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [w121965, ← w376869, ← w846554, w955078]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, w743808]
    ring

end

end w211692.B.w580911

namespace w211692.B

theorem w035878 : w211692.B.w817985 := by
  intro w987393 w273578 w306269 w232369 w123217 w895873 w313823 w263003 w645917 w318874 w731385 w566872 w699769 w726416 w311651 w504147 w122810 w853627
    w728527 w684078
  exact ⟨w580911.w085436 w987393 w273578 w306269 w123217 w895873 w313823 w726416,
    w580911.w195358 w987393 w273578 w306269 w123217 w895873 w645917 w731385 w122810 w853627,
    w580911.w154890 w987393 w306269 w123217 w895873 w263003 w645917 w731385, w580911.w184332 w728527, w684078⟩

end w211692.B
