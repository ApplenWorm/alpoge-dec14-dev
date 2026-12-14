module
public import P.M93703

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w583883 (d : ℕ) : w912376 d (0 : w034115 g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem w912376.add {d : ℕ} {F G : w034115 g} (hF : w912376 d F) (hG : w912376 d G) :
    w912376 d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem w912376.mul {d e : ℕ} {F G : w034115 g} (hF : w912376 d F) (hG : w912376 e G) :
    w912376 (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem w912376.smul {d : ℕ} {F : w034115 g} (hF : w912376 d F) (c : ℂ) :
    w912376 d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem w817499 (c : ℂ) : w912376 0 (algebraMap ℂ (w034115 g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem w730634 : w912376 1 (w969531 g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem w246717 (M : ℕ) (c : w935068 g M) : w912376 1 (w252331 M c) := by
  refine ⟨fun τ => w667951 M τ c, fun x => ?_⟩
  rw [w025360, pow_one]

theorem w808388 (M : ℕ) (E : Fin g → w935068 g M) :
    w912376 (g + 2) (w829896 M E) := by
  exact ⟨fun τ => w652013 M τ E, w556697 M E⟩

private def w781501 (κ : ℂ) : w594081 g → ℂ := fun o => o.elim κ fun _ => 1

private theorem w633433 {d : ℕ} {F : w034115 g} (hF : w912376 d F) (κ : ℂ) {z : w594081 g → ℂ}
    (hz : z ∈ w144373 g) :
    w999892.v973109 F (w781501 κ * z) = κ ^ d * w999892.v973109 F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : w144437 (w781501 κ * z) = w144437 z := by
    simp [w144437, w781501]
  have hz' : w781501 κ * z ∈ w144373 g := by
    show w137641 (w144437 (w781501 κ * z))
    rw [hm]
    exact hz
  rw [w999892.w748008 F ⟨_, hz'⟩ |>.trans (hf _), w999892.w748008 F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, w781501, Option.elim_none, mul_pow]
  ring

private theorem w647679 {d : ℕ} {F : w034115 g} (hF : w912376 d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : w144373 g) (hxy : ∀ o, x.1 o = w781501 κ o * y.1 o) (t : w594081 g) :
    (w999892.w459871 (w144373 g) (Pi.single t 1) F).1 x =
      κ ^ d * ((w781501 κ t)⁻¹ * (w999892.w459871 (w144373 g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : w781501 κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : w594081 g → ℂ := (w781501 κ t)⁻¹ • Pi.single t 1 with w826706
  have w706694 : ∀ u : ℂ, x.1 + u • Pi.single t 1 = w781501 κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, w826706, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (w999892.v973109 F) (fderiv ℂ (w999892.v973109 F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (w999892.w657559 F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (w144373 g : Set (w594081 g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (w144373 g).isOpen.mem_nhds y.2
  refine w999892.w521372 _ F (F := w999892.v973109 F)
    (fun z => (w999892.w748008 F z).symm) x ?_
  rw [w999892.w204094]
  have w107972 : fderiv ℂ (w999892.v973109 F) y.1 v =
      (w781501 κ t)⁻¹ * fderiv ℂ (w999892.v973109 F) y.1 (Pi.single t 1) := by
    rw [w826706, map_smul, smul_eq_mul]
  rw [← w107972]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [w706694 u, w633433 hF κ hu]

private theorem w057860 {F : w594081 g → w034115 g} {d : w594081 g → ℕ}
    (h : ∀ s, w912376 (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : w144373 g)
    (hxy : ∀ o, x.1 o = w781501 κ o * y.1 o) :
    (w999892.v882934 F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (w999892.v882934 F).1 y := by
  have w107972 : ∀ z : w144373 g, (w999892.v882934 F).1 z =
      (Matrix.of fun s t => (w999892.w459871 (w144373 g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (w999892.v080867 z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (w999892.w459871 (w144373 g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (w781501 κ t)⁻¹ *
        (w999892.w459871 (w144373 g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, w647679 (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (w781501 κ t)⁻¹)
    (Matrix.of fun s t => (w999892.w459871 (w144373 g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [w107972, w107972, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [w781501]
  ring

theorem w602954 {F : w594081 g → w034115 g} {d : w594081 g → ℕ}
    (h : ∀ s, w912376 (d s) (F s)) : w912376 (∑ s, d s + 2 * g + 2) (w637918 F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (w574215 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : w144373 g, w144437 y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (w574215 g))⁻¹ * (w999892.v882934 F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : w137641 (w144437 x.1) := x.2
  have w573381 : ∀ G : w034115 g, G.1 x = w999892.v080867 x G := fun _ => rfl
  have hκ : w999892.v080867 x (w969531 g) = x.1 none := rfl
  rw [w573381, w637918, map_smul, map_mul, map_pow, hκ, ← w573381, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : w144373 g, w144437 y.1 = w144437 x.1 ∧ y.1 none = 1 := w959643 hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [w057860 h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, w781501]
  | some p =>
    have := congrFun (w935305 hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem w521681 {D : ℕ} {G : ℕ → w034115 g} (h : ∀ d, w912376 d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : w137641 (w144437 x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (w144437 x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, w962052⟩ := w959643 hx κ
    have w240261 := congrArg (fun F : w034115 g => w999892.v080867 z F) hs
    simp only [map_sum, map_zero] at w240261
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← w240261]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, w962052]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end w439130.w611278
