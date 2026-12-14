import P.M96740

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w823593
open _root_.w439130.w705092.Order

variable {P B G : Type} [TopologicalSpace P] [Group G] {K : B → B → G}

private lemma v339536.v972620 {x : P → B} {f : P → G} (hf : v339536 K x f) (c : G) :
    v339536 K x (fun p => f p * c) := fun p =>
  (hf p).mono fun p' hp' => by simp only [hp', mul_assoc]

private lemma v339536.comp {Q : Type} [TopologicalSpace Q] {x : P → B} {f : P → G}
    (hf : v339536 K x f) {φ : Q → P} (hφ : Continuous φ) : v339536 K (x ∘ φ) (f ∘ φ) :=
  fun q => hφ.continuousAt.eventually (hf (φ q))

private lemma v339536.v354897 [PreconnectedSpace P] {x : P → B} {f f' : P → G}
    (hf : v339536 K x f) (hf' : v339536 K x f') {p₀ : P} (h₀ : f p₀ = f' p₀) : f = f' := by
  have hopen : IsOpen {p | f p = f' p} := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2, hp]
  have hclosed : IsOpen {p | f p = f' p}ᶜ := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_compl_iff, mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2]
      exact fun h' => hp (mul_left_cancel h')
  have huniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ {p | f p = f' p} := huniv ▸ mem_univ p
  exact hp

private lemma v339536.w093246 [TopologicalSpace B] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : w290987) (hK : w538774 K) {x : P → B} (hx : Continuous x) (p₀ : P) :
    ∃ f : P → G, v339536 K x f ∧ f p₀ = 1 := by
  obtain ⟨t, w511153, hnhds⟩ := hcov B G G K hK
  let := t
  obtain ⟨F, ⟨hF₀, w644548⟩, -⟩ := w511153.existsUnique_continuousMap_lifts ⟨x, hx⟩ p₀ (x p₀, 1) rfl
  have hfst : ∀ p, (F p).1 = x p := fun p => congrFun w644548 p
  refine ⟨fun p => (F p).2, fun p => ?_, by simp [hF₀]⟩
  have h : Tendsto F (𝓝 p) (map (fun x' => (x', K (F p).1 x' • (F p).2)) (𝓝 (F p).1)) := by
    rw [← hnhds]
    exact F.continuous.continuousAt
  filter_upwards [h range_mem_map] with p' hp'
  obtain ⟨x', hx'⟩ := hp'
  have h1 : x' = x p' := by rw [← hfst p', ← hx']
  have h2 : (F p').2 = K (F p).1 x' • (F p).2 := by rw [← hx']
  rw [h2, h1, hfst p, smul_eq_mul]

private lemma w750543.v633342 {x : ℝ → B} {g g' : G} (h : w750543 K x g) (h' : w750543 K x g') : g = g' := by
  obtain ⟨f, hf, w029106, rfl⟩ := h
  obtain ⟨f', hf', w260546, rfl⟩ := h'
  rw [hf.v354897 hf' (p₀ := 0) (w029106.trans w260546.symm)]

private lemma v339536.w777975 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi)) {f : ℝ → G}
    (hf : v339536 K x f) (w029106 : f 0 = 1) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ * f (2 * Real.pi) := by
  have h := hf.comp (continuous_add_const (2 * Real.pi))
  rw [show (x ∘ fun θ => θ + 2 * Real.pi) = x from funext hx] at h
  have := h.v354897 (hf.v972620 (f (2 * Real.pi))) (p₀ := 0) (by simp [w029106])
  exact congrFun this θ

private lemma v339536.w446815 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi))
    {f : ℝ → G} (hf : v339536 K x f) (w029106 : f 0 = 1) (n : ℤ) :
    f (n * (2 * Real.pi)) = f (2 * Real.pi) ^ n := by
  refine Int.induction_on n (by simp [w029106]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf.w777975 hx w029106, ih, zpow_add_one]
  · have h := hf.w777975 hx w029106 (((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem w357027 : w417373 := by
  intro hcov B G _ _ K hK
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, w029106⟩ := v339536.w093246 hcov hK hx (0 : ℝ)
    exact ⟨f (2 * Real.pi), ⟨f, hf, w029106, rfl⟩, fun g' h' => h'.v633342 ⟨f, hf, w029106, rfl⟩⟩
  · rintro g hper ⟨f, hf, w029106, rfl⟩ n
    exact ⟨fun θ => f (n * θ), hf.comp (continuous_const_mul _), by simp [w029106],
      hf.w446815 hper w029106 n⟩
  · rintro x g g' hx hp1 hp2 ⟨f1, hf1, w471167, rfl⟩ ⟨f2, hf2, w782566, rfl⟩
    obtain ⟨φ, hφ, w018247⟩ := v339536.w093246 hcov hK hx ((0, 0) : ℝ × ℝ)
    have r1 : φ (2 * Real.pi, 0) = f1 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_id.prodMk continuous_const : Continuous fun θ : ℝ => (θ, (0 : ℝ)))).v354897
        hf1 (p₀ := 0) (by simp [w018247, w471167])) _
    have r2 : φ (0, 2 * Real.pi) = f2 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_const.prodMk continuous_id : Continuous fun θ : ℝ => ((0 : ℝ), θ))).v354897
        hf2 (p₀ := 0) (by simp [w018247, w782566])) _
    have shift : ∀ c : ℝ × ℝ, Function.Periodic x c → ∀ q, φ (q + c) = φ q * φ c := by
      intro c hc q
      have h := hφ.comp (continuous_add_const c)
      rw [show (x ∘ fun q => q + c) = x from funext hc] at h
      exact congrFun (h.v354897 (hφ.v972620 (φ c)) (p₀ := 0) (by simp; exact w018247)) q
    have d1 : φ (2 * Real.pi, 2 * Real.pi) = f2 (2 * Real.pi) * f1 (2 * Real.pi) := by
      have := shift _ hp1 (0, 2 * Real.pi)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    have d2 : φ (2 * Real.pi, 2 * Real.pi) = f1 (2 * Real.pi) * f2 (2 * Real.pi) := by
      have := shift _ hp2 (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    refine ⟨d2.symm.trans d1, fun θ => φ (θ, θ),
      hφ.comp (continuous_id.prodMk continuous_id : Continuous fun θ : ℝ => (θ, θ)), ?_, d1⟩
    exact w018247

end w439130.w705092.w823593
