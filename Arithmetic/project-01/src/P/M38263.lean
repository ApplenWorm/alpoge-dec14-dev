import P.M61239

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace w675311.w776185.w673923

variable {n : ℕ}

theorem w874362 (y : E n) : w473444 n y = I • y := by first | rfl | simp [w473444]

theorem w375811 (X : E n →L[ℝ] E n) (y : E n) : v034485 X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + w473444 n (X (w473444 n y))) = _
  rw [w874362, w874362]

theorem w336226 {P : E n →L[ℝ] E n} (h : w368574 P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem w513264 (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : v034485 (a • X + Y) y = a • v034485 X y + v034485 Y y := by
  rw [w375811, w375811, w375811]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem w215329 {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : w368574 Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : v034485 (a • X₁ + X₂) = v034485 (P ∘L M ∘L Q)) (h₁ : v034485 X₁ = v034485 (P ∘L M₁ ∘L Q)) (h₂ : v034485 X₂ = v034485 (P ∘L M₂ ∘L Q)) :
    v034485 M = a • v034485 M₁ + v034485 M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, v034485 X = v034485 (P ∘L M ∘L Q) → ∀ y, v034485 M y = Q (v034485 X (P y)) := fun h y => by
    rw [h, w375811, w375811]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← w336226 hQ, ← map_add, w513264]

theorem w962982 {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem v308409 (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have w902915 := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem w902915 eq
  have cf := hf.contDiffAt w902915
  have w144888 := hu.contDiffAt w902915
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), w144888.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((w144888.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem w955998 (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem w503089 (w942729 : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  w942729.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem w106667 (hD : IsOpen D) (w942729 : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((w942729.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem w236873 (hD : IsOpen D) (w942729 : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have w902915 := (w955998 hD t).mem_nhds hy
  have d := fun v => (((w106667 hD w942729 t v).contDiffAt w902915).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem w902915 fun z hz => ?_)).fderiv
  have h1 := ((w942729.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem v073241 {Z₀ Z : w990568 n} (Ψ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) (x : Z₀.M) : x ∈ (v037707 Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [v037707]

variable {O : Set B} {Z : B → w990568 n} {Z₀ : w990568 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : w289150 n Z₀.M} {c : ∀ t : O, w289150 n (Z t).M} (L : v547350 O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem w646030 : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem v379560 (v : B) : ∃ W, v113175 (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := w646030 L t hx hD
  have h := v308409 (c₀.symm.trans (v037707 (Φ t) (c t))) (w955998 L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (w503089 L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (w106667 L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (v073241 _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (v037707 (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.w499379 t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, w838305⟩ := L.w219778 t _ v hy.1
  rw [hy.2.2.2 X w838305, x1]
  exact congrArg (fun z => v034485 (w225892 (μ t v) (c t) z)) hy.2.1.symm

theorem v957874 (hQ : w368574 (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L w255332 (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    v034485 (μ t (a • v + w) (Φ t x)) = a • v034485 (μ t v (Φ t x)) + v034485 (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := w646030 L t hx hD
  choose X x1 w838305 using fun v => L.w219778 t _ v hD
  have k : ∀ v, v034485 (X v) = v034485 (w255332 (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, w225892, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := w962982 (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, w838305, w838305, w838305]
    exact w236873 L.isOpen L.smooth L.holo hD a v w)
  exact w215329 hQ id (e ▸ k _) (k v) (k w)

theorem w301269 {c' : w289150 n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (v159054 (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (v037707 (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (v159054 c₀ (v037707 (Φ t) c') (c₀ x)).det := by
  rw [(w646030 L t hx hD).2] at h1 h2
  have w902915 := (w955998 L.isOpen t.1).mem_nhds hD
  have cf := (w503089 L.smooth t.1).contDiffAt w902915
  have ev : v037707 (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem w902915 fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [v159054, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end w675311.w776185.w673923
