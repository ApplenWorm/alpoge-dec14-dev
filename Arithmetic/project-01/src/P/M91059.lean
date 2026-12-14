import P.M62199

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185.w468266
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : w289150 n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev v881710 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def w293545 (G : w451715 n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def w900565 (F : (E n → V) → E n → V) : Prop := ∀ A f, v359570 A f → (∃ A', v359570 A' (F f)) ∧
  ∀ A' f' (a : ℂ), v359570 A' f' → F (a • f + f') = a • F f + F f'

theorem w082931 {M : ℝ} (h : w689088 F M) : w900565 F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem w917440 (h : v359570 A χ) : v359570 A (v881710 V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [v881710, h.2.2 y hy, zero_smul]⟩
theorem w040329 (h : v359570 A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem w608834 (h : v359570 A χ) : v359570 A (w293545 G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (w040329 h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [w293545, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem w203891 (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem w039035 (h : v359570 A α) (hf : ContDiff ℝ ∞ f) : v359570 A fun y => α y (f y) :=
  ⟨h.1, w203891 h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem w928722 (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem w713165 (h : v359570 A α) (h' : ContDiff ℝ ∞ β) : (v359570 A fun y => α y * β y) ∧ v359570 A fun y => β y * α y :=
  ⟨⟨h.1, w928722 h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, w928722 h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem w834654 (h : v359570 A f) (h' : v359570 A' f') : v359570 (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem w650196 (h : v359570 A f) (h' : v359570 A' f') (a : ℂ) : G.w544493 (a • f + f') = a • G.w544493 f + G.w544493 f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, w044465 j (a • f + f') y = a • w044465 j f y + w044465 j f' y := fun j => by
    simp only [w044465, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, v024928 j (a • f + f') y = a • v024928 j f y + v024928 j f' y := fun j => by
    simp only [v024928, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem w124465 (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [w451715.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [w451715.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem w908129 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    w238708 G c α F β u = w238708 G c α F₁ β u + w238708 G c α F₂ β u := by
  unfold w238708
  rw [h, ← w124465]
  simp only [Pi.add_apply, map_add]
theorem w707809 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    w238708 G c α F β u = w238708 G c α F₁ β u := by
  unfold w238708
  rw [h]
theorem v874003 (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem w895380 {a C : ℝ} (h : a ≤ C * w079641 f) : a ≤ |C| * w079641 f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : v285448) (K : v827334 G Z)
include H

theorem w643560 (h : v359570 A f) : v359570 A (G.w544493 f) := by
  obtain ⟨κ, hκ⟩ := H.w248003.1 n
  obtain ⟨C, h5⟩ := H.w248003.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem w855976 {C : ℝ} (hF : w900565 F) (h : ∀ A f, v359570 A f → w079641 (G.w544493 (F f)) ≤ C * w079641 f) : w689088 (fun f => G.w544493 (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, w643560 H hB⟩, w895380 (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.w544493 (F (a • f + f')) = a • G.w544493 (F f) + G.w544493 (F f')
  rw [e A' f' a hf', w650196 hB hB']
theorem w081638 (G : w451715 n V) {κ : E n → ℝ} (hκ : w163219 κ) {ε : ℝ} (hε : ε > 0) : w689088 (w228493 κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.w248003.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem w376582 (h : v359570 A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.w544493 (fun z => v881710 V χ z (f z)) y = v881710 V χ y (G.w544493 f y) + w293545 G χ y (f y) :=
  ((H.w926895 n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (w040329 h).contDiffAt).1
theorem w950066 (w942729 : w091285 c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.w544493 (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c w942729 y hy
theorem w471416 (w942729 : w091285 c) (sub : A ⊆ c.target) (h : v359570 A β) (s : K.S) : v359570 A fun z => β z (G.rep (K.ι s) c z) :=
  (H.w799655.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (w950066 H K w942729 s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem w121122 (w942729 : w091285 c) (sub : A ⊆ c.target) (h : v359570 A χ) (hβ : v359570 A β) (hF : w900565 F) {s w : K.S}
    (e : K.ι w = w238708 G c (v881710 V χ) F β (K.ι s)) :
    K.ι (K.d w) = w238708 G c (v881710 V χ) (fun f => G.w544493 (F f)) β (K.ι s) + w238708 G c (w293545 G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (w471416 H K w942729 sub hβ s)
  rw [K.d_eq, e]
  unfold w238708
  rw [((H.D2 n V G Z).2.2.2 c A _ w942729 sub (w039035 (w917440 h) hB.2.1)).2.2, ← w124465]
  exact congrArg _ (funext fun y => w376582 H h hB.2.1.contDiffAt)
theorem w904813 (w942729 : w091285 c) (sub : A ⊆ c.target) (h : v359570 A χ) (hF : w900565 F) (s : K.S) :
    w238708 G c α (fun f => F (G.w544493 f)) (v881710 V χ) (K.ι s) = w238708 G c α F (v881710 V χ) (K.ι (K.d s)) + w238708 G c α F (w293545 G χ) (K.ι s) := by
  have t0 := w471416 H K w942729 sub (w917440 h) s
  have t1 := w471416 H K w942729 sub (w917440 h) (K.d s)
  have t2 := w471416 H K w942729 sub (w608834 (G := G) h) s
  have e : (G.w544493 fun z => v881710 V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => v881710 V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => w293545 G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := w950066 H K w942729 s (sub hy)
      rw [w376582 H h r.1, ← r.2]
      rfl
    · rw [(w643560 H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold w238708
  rw [← w124465]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.w544493 fun z => v881710 V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem w524077 {m : ℕ} {c : Fin m → w289150 n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (w513829 : w660249 K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = w238708 G (c l) (v881710 V (χ l)) (w228493 κ (1 / ((k : ℝ) + 1))) (v881710 V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [w513829, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end w675311.w776185.w468266
