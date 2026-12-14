module
public import P.M27442
public import P.M93453
public import P.M09846

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) {f : w962455 s.σ.g → X.K}

theorem w623970 (hT : w177396) {Q : ℝ} {lam : w962455 s.σ.g → ℝ}
    (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
      ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.w215121 hT).v922057 (X.w404988 4) 4, ∃ c : Fin (w406514 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : w559672 s, ∀ (A : ℕ) (w775520 : w962455 s.σ.g → X.F) (w389306 : X.F) pivot,
      C.w054021 f t (t.v563462 A w775520 w389306) ((s.σ.w095456 * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.w095456 * s.β.d) *
        r ^ (s.σ.w095456 * s.β.d - 1)) pivot l := by
  classical
  have w835404 : ∀ i, f i ∈ X.w404988 i.1.1 := fun i => w979426.w501385 ((hf i.1).mem i.2)
  have hat : (C.w215121 hT).w931462 l = w467293 (C.w129725 l) := by
    simp [w433795.w215121, hl]
  have hb := hf (v413650.v715385 s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, w573381⟩ := w979426.w809334 (C.w728106 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, w926297, w750111, w706694, hidx, w734427⟩ := w559672.w304049 (s := s) false false
    (L := w467293 (C.w129725 l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.w168852.1
  refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
  have w890153 : ∀ a, t.v563462 A w775520 w389306 (s.w158312 a) = 1 := fun a => by simp [w559672.v563462, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [w750111] at hη
    rcases c' with i' | _ | _
    · simp only [w559672.v563462, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (w979426.v888220.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [w559672.v563462, w926297, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [w559672.v563462, one_smul]
      exact C.w362013 hη
  obtain ⟨N, hN1, hNM⟩ := C.w431803 w835404 t (sc := t.v563462 A w775520 w389306) (fun a => by rw [w890153]; exact one_ne_zero) (M := M) (by
    have w841431 : (Matrix.of fun e a => ((C.v761929 (t.line e)).w021049
        ((C.v761929 (t.line e)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.v563462 A w775520 w389306 c • C.w116414 f (t.line e) c) ^ (t.w986759 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.w215121 hT).frame (c e)).w475886 4 (fun a => f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [w734427 X.K (fun c => t.v563462 A w775520 w389306 c • C.w116414 f (t.line e) c) e]
      simp only [w890153, one_smul, hidx, w706694, Frame.w475886]
      rfl
    rw [w841431]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [w890153, one_mul] at h
  rw [w890153, mul_one, h]
  exact w573381 pivot j

private theorem w431697 (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem w054021.v731108 {t : w559672 s} {sc : w852238 s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (w406514 s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.w054021 f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.w054021 f t sc (w * z) pivot l := by
  obtain ⟨N, hN, w573381⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (w573381 j)⟩

private theorem w755424 {J : ℝ} (he : X.v162710 J e) (hT : w177396) {Q : ℝ}
    {lam : w962455 s.σ.g → ℝ}
    (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
      ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.w215121 hT).v922057 (X.w404988 4) 4, ∃ c : Fin (w406514 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : w559672 s, ∀ (A : ℕ) (w775520 : w962455 s.σ.g → X.F) (w389306 : X.F) pivot,
      C.w054021 f t (t.v563462 A w775520 w389306) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.w114624 := .inl (C.pair l).1 with hc₀
  have hat : (C.w215121 hT).w931462 l = {c₀} := by simp [w433795.w215121, hl, c₀]
  have hW := C.w228863 he hl
  have hb := hf (v413650.v715385 s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, w573381⟩ := w979426.w677176 (C.w728106 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.w534505 c₀)
  obtain ⟨t, hinf, w926297, w750111, w706694, hidx, w734427⟩ := w559672.w638511 (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.w947196 c₀))
    (i := i) fun e => (hji e).2.trans s.w168852.2.1
  refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
  have w890153 : ∀ c, t.v563462 A w775520 w389306 c = 1 := by
    rintro (c | _ | _) <;> simp [w559672.v563462, hinf, w926297]
  have w835404 : ∀ i, f i ∈ X.w404988 i.1.1 := fun i => w979426.w501385 ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [w750111, Set.mem_singleton_iff] at hη
    subst hη
    rw [w890153, one_smul]
    rcases c' with i' | _ | _
    · exact (w979426.v888220.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.w898148
    · exact C.w265656 he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.w431803 w835404 t (sc := t.v563462 A w775520 w389306)
    (fun a => by rw [w890153]; exact one_ne_zero) (M := M) (by
    have w841431 : (Matrix.of fun e a => ((C.v761929 (t.line e)).w021049
        ((C.v761929 (t.line e)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.v563462 A w775520 w389306 c • C.w116414 f (t.line e) c) ^ (t.w986759 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.w215121 hT).frame c₀).w021049 (((C.w215121 hT).frame c₀).triv 4
          (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) * C.w225255 (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [w734427 X.K (fun c => t.v563462 A w775520 w389306 c • C.w116414 f (t.line e) c) e]
      simp only [w890153, one_smul, hidx, w706694]
      rfl
    rw [w841431]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [w890153, one_mul] at h
  rw [w890153, mul_one, h]
  exact w573381 pivot j

theorem w310186 {J : ℝ} (he : X.v162710 J e) (hT : w177396) {Q : ℝ} {lam : w962455 s.σ.g → ℝ}
    (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
      ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.w215121 hT).v922057 (X.w404988 4) 4, ∃ c : Fin (w406514 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : w559672 s, ∀ (A : ℕ) (w775520 : w962455 s.σ.g → X.F) (w389306 : X.F) pivot,
      C.w054021 f t (t.v563462 A w775520 w389306) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', w681756, -, hN'⟩ := (hf (v413650.v715385 s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.w755424 he hT hf w681756.ne' hN' hl
    refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
    convert (ht A w775520 w389306 pivot).v731108 C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.w755424 he hT hf hN₀ hN hl
    refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
    convert (ht A w775520 w389306 pivot).v731108 C (w431697 l n) using 1
    push_cast
    rfl

private theorem w247271 (s : w119141) : 1 ≤ s.σ.w095456 * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.w095456 := by unfold v088177.w095456; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem w878557 (X : w194980 s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have w713276 : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have w099030 : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod w713276]
  simp only [w194980.size, w969218, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem w166473 {J : ℝ} (he : X.v162710 J e) (hT : w177396) {Q : ℝ} {lam : w962455 s.σ.g → ℝ}
    (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
      ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.w095456 * s.β.d).factorial +
        (s.σ.w095456 * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : w559672 s, ∀ (A : ℕ) (w775520 : w962455 s.σ.g → X.F) (w389306 : X.F) pivot,
        C.w054021 f t (t.v563462 A w775520 w389306) U pivot l := by
  classical
  have hb := hf (v413650.v715385 s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, w091945, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.w095456 * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (w247271 s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.w095456 * s.β.d).factorial * N₀ ^ (s.σ.w095456 * s.β.d) * r ^ (s.σ.w095456 * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have w587115 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) w091945
    have w661078 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have w418901 : Real.log r ≤ d * X.size := w878557 X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have w573582 : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 w573582
    obtain ⟨t, ht⟩ := C.w623970 hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
    convert ht A w775520 w389306 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.w310186 he hT hf hN hl
      ((s.σ.w095456 * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A w775520 w389306 pivot => ?_⟩
    convert ht A w775520 w389306 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end w433795

end w439130.w250134
