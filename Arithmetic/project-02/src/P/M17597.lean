module
public import P.M19878
public import P.M19839
public import P.M53249
public import P.M67968

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

omit [IsAlgClosed k] [IsAlgClosed w091031] in
private theorem w595652.w889886 {t : L} (ht : R.w595652 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (w573381 : R.v055553 f < 1) : R.v055553 (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | w029106
  · simp
  obtain ⟨c, hc⟩ := ht.w159451 w029106
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := w800039.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.v055553 (algebraMap k L c⁻¹) = R.v055553 f := by
    have h := congrArg R.v055553 e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have w641150 : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [w641150, Algebra.smul_def, map_mul, hvc]
  calc R.v055553 f * R.v055553 (d (c • f)) ≤ R.v055553 f * 1 :=
        mul_le_mul_of_nonneg_left (w800039.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed w091031] in
private theorem w595652.w449809 {t : L} (ht : R.w595652 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.v711957 f = R.v711957 g) :
    R.v711957 (d f) = R.v711957 (d g) := by
  have w573381 : R.v055553 (f - g) < 1 :=
    (v802981 (sub_mem hf hg)).1 (by rw [w423410 hf hg, hfg, sub_self])
  have h := ht.w889886 d hd w573381
  rw [map_sub] at h
  have h0 := (v802981 (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [w423410 (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed w091031] in
theorem w595652.w353009 {t : L} (ht : R.w595652 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ w271599 : Derivation w091031 w084172 w084172, ∀ f ∈ R.W, R.v711957 (d f) = w271599 (R.v711957 f) := by
  choose lift w327959 hlift using R.w337694
  have hφ : ∀ f ∈ R.W, R.v711957 (d (lift (R.v711957 f))) = R.v711957 (d f) :=
    fun f hf => ht.w449809 d hd (w327959 _) hf (hlift _)
  let φ : w084172 →ₗ[w091031] w084172 :=
    { toFun := fun b => R.v711957 (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.v711957 (lift b + lift c) := by
          rw [w484795 (w327959 b) (w327959 c), hlift, hlift]
        rw [e, hφ _ (add_mem (w327959 b) (w327959 c)), map_add,
          w484795 (hd _ (w327959 b)) (hd _ (w327959 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.w427117 a
        have hs := w544606 hα (w327959 b)
        have e : R.w593247 α • b = R.v711957 (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (w544606 hα (hd _ (w327959 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.v711957 (lift b * lift c) := by
      rw [w307955 (w327959 b) (w327959 c), hlift, hlift]
    have hb := hd _ (w327959 b)
    have hc := hd _ (w327959 c)
    show R.v711957 (d (lift (b * c))) = b • R.v711957 (d (lift c)) + c • R.v711957 (d (lift b))
    rw [e, hφ _ (mul_mem (w327959 b) (w327959 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      w484795 (mul_mem (w327959 b) hc) (mul_mem (w327959 c) hb), w307955 (w327959 b) hc,
      w307955 (w327959 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem w595652.v965016 {x : L} (hx : R.w595652 x) (hs : w903725 k x)
    (hs' : w903725 w091031 (R.v711957 x)) : R.v967289 x := by
  obtain ⟨y, hy, hfr⟩ := hx.w021604 hs'
  have hmem : ∀ f ∈ R.W, w093574 k x f ∈ R.W := fun f hf =>
    hfr.w771844 hy hs' (w093574 k x) (by rw [w853243 hs]; exact one_mem _) hf
  obtain ⟨w271599, hdb⟩ := hx.w353009 (w093574 k x) hmem
  have h1 : w271599 (R.v711957 x) = 1 := by rw [← hdb x hx.mem, w853243 hs, w434179]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, w980338 hs' w271599, Derivation.smul_apply, h1, one_smul]

private theorem v969560 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem v407544.w307333 (h : R.v407544) :
    ∃ x, R.w595652 x ∧ w903725 w091031 (R.v711957 x) := by
  classical
  obtain ⟨t, ht⟩ := h.w500693
  obtain ⟨Q, hQ⟩ := w141057 ht.transcendental (0 : w091031)
  have w717004 : Q.1 (R.v711957 t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := w141631 ht.transcendental w717004
  obtain ⟨m₁, hm₁⟩ := ht.w303769 h.w858492
  set m := max m₀ m₁
  obtain ⟨b, hbL, w055743, w959584, w418262⟩ := hm₀ m (le_max_left _ _) (w269440 w091031 (R.v711957 t))⁻.support
  obtain ⟨a, w073567, w437021, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have w841369 : Transcendental w091031 b := by
    rw [w148549]
    rintro ⟨c, rfl⟩
    rw [v921748.w621130] at w959584
    exact zero_ne_one w959584
  have hle : m • (w269440 w091031 (R.v711957 t))⁻ ≤ (w269440 w091031 b)⁻ := by
    intro P
    by_cases hP : P ∈ (w269440 w091031 (R.v711957 t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((w354703).2 w717004)
      have w472461 := w418262 P hP hPQ
      rw [← w042603] at w472461
      rw [negPart_def (w269440 w091031 b), Finsupp.sup_apply, Finsupp.neg_apply, w472461, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (w269440 w091031 b)) P
  refine ⟨a, w674479 (hab ▸ w841369) (nsmul_nonneg (negPart_nonneg _) m) w073567 ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.w852077, ← map_nsmul]
    exact v969560 hle
  · rw [hab]
    exact ⟨w841369, w811652 Q w959584⟩

theorem v407544.w408361 [CharZero k] (h : R.v407544) : ∃ x, R.v967289 x := by
  obtain ⟨x, hx, hs'⟩ := h.w307333
  have w592256 := w133170 hx.transcendental
  have := w275895 w592256
  exact ⟨x, hx.v965016 ⟨w592256, inferInstance⟩ hs'⟩

end v760493

end w439130.w250134
