module
public import P.M50325

@[expose] public section

noncomputable section

namespace w439130.w611278.w564651

open Topology Filter

section Closure

variable {L' M Γ : Type} [Field L'] [Field M] [Algebra L' M]
  [LinearOrderedCommGroupWithZero Γ] [w573381 : Valued M Γ]

theorem w816837 {z : M} (hz : z ≠ 0) :
    {y : M | Valued.v y < Valued.v z} ∈ 𝓝 (0 : M) := by
  rw [Valued.mem_nhds_zero]
  refine ⟨Units.mk0 ((Valued.v : Valuation M Γ).restrict z) (by simp [hz]), fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hy
  exact (Valued.v : Valuation M Γ).restrict_lt_iff.mp hy

theorem w310845 {s : Set M} (hs : s ∈ 𝓝 (0 : M)) :
    ∃ z : M, z ≠ 0 ∧ {y : M | Valued.v y < Valued.v z} ⊆ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨z, hz⟩ :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation M Γ)) γ.1
  refine ⟨z, ?_, fun y hy => hγ ?_⟩
  · rintro rfl
    exact γ.ne_zero (by rw [← hz]; simp)
  · show (Valued.v : Valuation M Γ).restrict y < γ.1
    rw [← hz, ← Valuation.restrict_def]
    exact (Valued.v : Valuation M Γ).restrict_lt_iff.mpr hy

theorem w033507 {S : Set M} {e : M} (he : e ∈ closure S)
    (he0 : e ≠ 0) : ∃ a ∈ S, Valued.v a = Valued.v e := by
  have h := Valued.locally_const (R := M) (x := e) (by simpa using he0)
  obtain ⟨a, ha, haS⟩ := mem_closure_iff_nhds.mp he _ h
  exact ⟨a, haS, ha⟩

include w573381 in
def w340212 (A : IntermediateField L' M) : IntermediateField L' M where
  toSubsemiring := A.toSubfield.toSubring.topologicalClosure.toSubsemiring
  algebraMap_mem' c := subset_closure (A.algebraMap_mem c)
  inv_mem' x hx := by
    change x⁻¹ ∈ closure (A : Set M)
    change x ∈ closure (A : Set M) at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]
      exact subset_closure A.zero_mem
    · have h := mem_closure_image (continuousAt_inv₀ hx0) hx
      refine closure_mono ?_ h
      rintro _ ⟨a, ha, rfl⟩
      exact A.inv_mem ha

include w573381 in
theorem w154558 (A : IntermediateField L' M) :
    (w340212 A : Set M) = closure (A : Set M) := rfl

include w573381 in
theorem w856239 (A : IntermediateField L' M) : A ≤ w340212 A := by
  intro x hx
  rw [← SetLike.mem_coe, w154558]
  exact subset_closure hx

theorem w843716 (A : IntermediateField L' M) {π : M}
    (w452736 : π ≠ 0) (w237831 : Valued.v π < 1)
    (w107972 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) {x : M}
    (hx : x ∈ w340212 A) (hx0 : x ≠ 0) (hx1 : Valued.v x ≤ 1) :
    ∃ n : ℕ, Valued.v x = Valued.v π ^ n := by
  rw [← SetLike.mem_coe, w154558] at hx
  obtain ⟨a, w772803, ha⟩ := w033507 hx hx0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at ha
    exact hx0 ha
  obtain ⟨n, hn⟩ := w107972 a w772803 ha0
  have w133449 : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 w452736
  have w143865 : 0 ≤ n := by
    by_contra h
    have h1 := one_lt_zpow_of_neg₀ w133449 w237831 (not_le.1 h)
    rw [← hn, ha] at h1
    exact absurd hx1 (not_le.2 h1)
  refine ⟨n.toNat, ?_⟩
  rw [← ha, hn, ← zpow_natCast, Int.toNat_of_nonneg w143865]

theorem w237666 (A : IntermediateField L' M) {π : M}
    (w793743 : π ∈ A) (w452736 : π ≠ 0) (w237831 : Valued.v π < 1)
    (w107972 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) :
    IsDiscreteValuationRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (w340212 A) M)) := by
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (w340212 A) M)
  have hcoe : ∀ r s : R, (((r * s : R) : w340212 A) : M) =
      ((r : w340212 A) : M) * ((s : w340212 A) : M) := fun _ _ => rfl
  have hle : ∀ r : R, Valued.v ((r : w340212 A) : M) ≤ 1 := fun r => r.2
  have hunit : ∀ r : R, Valued.v ((r : w340212 A) : M) = 1 → IsUnit r := by
    intro r hr
    have w514440 : (r : w340212 A) ≠ 0 := by
      intro h
      rw [h, ZeroMemClass.coe_zero, map_zero] at hr
      exact zero_ne_one hr
    let s : R := ⟨(r : w340212 A)⁻¹, by
      show Valued.v (((r : w340212 A)⁻¹ : w340212 A) : M) ≤ 1
      rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one]⟩
    refine IsUnit.of_mul_eq_one s ?_
    apply Subtype.ext
    exact mul_inv_cancel₀ w514440
  have w454381 : ∀ r : R, IsUnit r → Valued.v ((r : w340212 A) : M) = 1 := by
    rintro r ⟨u, rfl⟩
    have h1 := congrArg (fun t : R => Valued.v ((t : w340212 A) : M)) u.mul_inv
    simp only [hcoe, map_mul] at h1
    have h2 : Valued.v (((1 : R) : w340212 A) : M) = 1 := by
      show Valued.v (1 : M) = 1
      exact map_one _
    rw [h2] at h1
    refine le_antisymm (hle _) ?_
    by_contra h
    have h3 := mul_lt_one_of_lt_of_le (not_le.1 h) (hle ((u⁻¹ : Rˣ) : R))
    rw [h1] at h3
    exact lt_irrefl _ h3
  have w133449 : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 w452736
  have w462571 : ∀ r : R, r ≠ 0 →
      ∃ n : ℕ, Valued.v ((r : w340212 A) : M) = Valued.v π ^ n := by
    intro r hr
    refine w843716 A w452736 w237831 w107972 (r : w340212 A).2 ?_ (hle r)
    intro h
    exact hr (Subtype.ext (Subtype.ext h))
  let ϖ : R := ⟨⟨π, w856239 A w793743⟩, le_of_lt w237831⟩
  have hϖ : Irreducible ϖ := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · have := w454381 ϖ h
      exact (ne_of_lt w237831) this
    · have w573381 := congrArg (fun t : R => Valued.v ((t : w340212 A) : M)) hab
      simp only [hcoe, map_mul] at w573381
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hab
        exact w452736 (congrArg (fun t : R => ((t : w340212 A) : M)) hab)
      have w055743 : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        exact w452736 (congrArg (fun t : R => ((t : w340212 A) : M)) hab)
      obtain ⟨i, hi⟩ := w462571 a ha0
      obtain ⟨j, hj⟩ := w462571 b w055743
      rw [hi, hj, ← pow_add] at w573381
      have hij : 1 = i + j := (pow_right_strictAnti₀ w133449 w237831).injective (by simpa using w573381)
      rcases Nat.eq_zero_or_pos i with w802658 | w802658
      · left
        exact hunit a (by rw [hi, w802658, pow_zero])
      · right
        exact hunit b (by rw [hj, show j = 0 by omega, pow_zero])
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, hϖ, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := w462571 x hx
  have w725594 : π ^ n ≠ 0 := pow_ne_zero _ w452736
  let w087680 : w340212 A := (x : w340212 A) * (⟨π, w856239 A w793743⟩ ^ n)⁻¹
  have w281942 : ((w087680 : w340212 A) : M) = ((x : w340212 A) : M) * (π ^ n)⁻¹ := rfl
  have hvu : Valued.v ((w087680 : w340212 A) : M) = 1 := by
    rw [w281942, map_mul, map_inv₀, map_pow, hn, mul_inv_cancel₀]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w452736)
  let u : R := ⟨w087680, le_of_eq hvu⟩
  obtain ⟨U, hU⟩ := hunit u hvu
  refine ⟨n, U, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  show π ^ n * ((U : R) : w340212 A) = ((x : w340212 A) : M)
  rw [hU]
  show π ^ n * (((x : w340212 A) : M) * (π ^ n)⁻¹) = _
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ w725594, mul_one]

theorem w432509 [CompleteSpace M] (A : IntermediateField L' M)
    {π : M} (w793743 : π ∈ A) (w452736 : π ≠ 0) (w237831 : Valued.v π < 1)
    (w107972 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n)
    (w473490 : ∀ z : M, z ≠ 0 → ∃ n : ℕ, Valued.v π ^ n < Valued.v z) :
    HenselianLocalRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (w340212 A) M)) := by
  set E := w340212 A with hE
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap E M) with hR
  have w142592 : ∀ e : E, e ∈ R ↔ Valued.v (e : M) ≤ 1 := fun e => Iff.rfl
  have w346278 : π ∈ E := w856239 A w793743
  have w737661 : (0 : Γ) < Valued.v π := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact w452736
  have hdisc : ∀ e : E, Valued.v (e : M) < 1 → Valued.v (e : M) ≤ Valued.v π := by
    intro e he
    by_cases h0 : (e : M) = 0
    · rw [h0, map_zero]; exact zero_le
    have w005232 : (e : M) ∈ closure (A : Set M) := by rw [← w154558]; exact e.2
    obtain ⟨a, w772803, ha⟩ := w033507 w005232 h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Valuation.zero_iff] at ha
      exact h0 ha
    obtain ⟨n, hn⟩ := w107972 a w772803 ha0
    rw [← ha, hn] at he ⊢
    rcases n with k | k
    · rcases k with _ | k
      · simp at he
      · rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact pow_le_pow_right_of_le_one' w237831.le (by omega) |>.trans_eq (pow_one _)
    · exfalso
      rw [zpow_negSucc] at he
      have hp : 0 < Valued.v π ^ (k + 1) := pow_pos w737661 _
      exact absurd he (not_lt.2 ((one_le_inv₀ hp).2 (pow_le_one₀ w737661.le w237831.le)))
  have hunit : ∀ x : R, IsUnit x ↔ Valued.v ((x : E) : M) = 1 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Valued.v (((u : R) : E) : M) * Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) = 1 := by
        rw [← map_mul]
        have : ((u : R) : E) * (((u⁻¹ : Rˣ) : R) : E) = 1 := by
          rw [← Subring.coe_mul, u.mul_inv]; rfl
        rw [← IntermediateField.coe_mul, this, IntermediateField.coe_one, map_one]
      have ha : Valued.v (((u : R) : E) : M) ≤ 1 := ((w142592 _).1 (u : R).2)
      have hb : Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) ≤ 1 :=
        ((w142592 _).1 ((u⁻¹ : Rˣ) : R).2)
      by_contra w713276
      have hlt := lt_of_le_of_ne ha w713276
      have := mul_lt_one_of_lt_of_le hlt hb
      rw [h1] at this
      exact lt_irrefl _ this
    · intro h1
      have hx0 : (x : E) ≠ 0 := by
        intro h; rw [h, IntermediateField.coe_zero, map_zero] at h1; exact zero_ne_one h1
      have hinv : ((x : E)⁻¹) ∈ R := by
        rw [w142592, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
      exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : R) (Subtype.ext (mul_inv_cancel₀ hx0))
  let w155602 : R := ⟨⟨π, w346278⟩, (w142592 _).2 w237831.le⟩
  have hdvd : ∀ (n : ℕ) (x : R),
      w155602 ^ n ∣ x ↔ Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    constructor
    · rintro ⟨c, rfl⟩
      have hc : Valued.v ((c : E) : M) ≤ 1 := (w142592 _).1 c.2
      have : (((w155602 ^ n * c : R) : E) : M) = π ^ n * ((c : E) : M) := rfl
      rw [this, map_mul, map_pow]
      exact mul_le_of_le_one_right' hc
    · intro hx
      have w428071 : (π ^ n : M) ≠ 0 := pow_ne_zero _ w452736
      have w111299 : ((w155602 ^ n : R) : E) ≠ 0 := by
        intro h; apply w428071; exact congrArg (fun e : E => (e : M)) h
      have hc : ((x : E) / ((w155602 ^ n : R) : E)) ∈ R := by
        rw [w142592]
        have : (((x : E) / ((w155602 ^ n : R) : E) : E) : M) = ((x : E) : M) / π ^ n := rfl
        rw [this, map_div₀, map_pow]
        exact div_le_one_of_le₀ hx zero_le
      refine ⟨⟨_, hc⟩, ?_⟩
      apply Subtype.ext
      show (x : E) = ((w155602 ^ n : R) : E) * ((x : E) / ((w155602 ^ n : R) : E))
      rw [mul_div_cancel₀ _ w111299]
  set I : Ideal R := Ideal.span {w155602} with hI
  have hIn : ∀ (n : ℕ) (x : R), x ∈ (I ^ n • ⊤ : Submodule R R) ↔
      Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      hdvd]
  have w942753 : IsLocalRing.maximalIdeal R = I := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, hI, Ideal.mem_span_singleton,
      ← pow_one w155602, hdvd, pow_one]
    have hx1 : Valued.v ((x : E) : M) ≤ 1 := (w142592 _).1 x.2
    constructor
    · intro h; exact hdisc _ (lt_of_le_of_ne hx1 h)
    · intro h heq; rw [heq] at h; exact absurd w237831 (not_lt.2 h)
  have hclosed : ∀ c r : M, IsClosed {y : M | Valued.v (c - y) ≤ Valued.v r} := by
    intro c r
    have h := Valued.isClosed_closedBall M ((Valued.v : Valuation M Γ).restrict r)
    have heq : {y : M | Valued.v (c - y) ≤ Valued.v r} =
        (fun y => c - y) ⁻¹' {x | (Valued.v : Valuation M Γ).restrict x ≤
          (Valued.v : Valuation M Γ).restrict r} := by
      ext y; simp [Valuation.restrict_le_iff]
    rw [heq]
    exact h.preimage (continuous_const.sub continuous_id)
  have hcomplete : IsAdicComplete I R :=
    { toIsHausdorff := ⟨fun x hx => by
        have h : ∀ n : ℕ, Valued.v ((x : E) : M) ≤ Valued.v π ^ n := fun n =>
          (hIn n x).1 (by simpa using SModEq.sub_mem.1 (hx n))
        by_contra w713276
        have hx0 : ((x : E) : M) ≠ 0 := by
          intro h0; apply w713276; apply Subtype.ext; apply Subtype.ext; exact h0
        obtain ⟨n, hn⟩ := w473490 _ hx0
        exact absurd (h n) (not_le.2 hn)⟩
      toIsPrecomplete := ⟨fun f hf => by
        have hf' : ∀ m n, m ≤ n →
            Valued.v (((f m : E) : M) - ((f n : E) : M)) ≤ Valued.v π ^ m := by
          intro m n hmn
          exact (hIn m (f m - f n)).1 (SModEq.sub_mem.1 (hf hmn))
        set g : ℕ → M := fun n => ((f n : E) : M) with hg
        have w892588 : CauchySeq g := by
          rw [(Valued.hasBasis_uniformity M Γ).cauchySeq_iff]
          intro γ _
          obtain ⟨z, hz⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
            (.ofClass (Valued.v : Valuation M Γ)) γ.1
          have w333658 : z ≠ 0 := by
            rintro rfl
            rw [map_zero] at hz
            exact γ.ne_zero hz.symm
          obtain ⟨N, hN⟩ := w473490 z w333658
          refine ⟨N, fun m hm n hn => ?_⟩
          show (Valued.v : Valuation M Γ).restrict (g n - g m) < γ.1
          rw [← hz, ← Valuation.restrict_def, Valuation.restrict_lt_iff]
          rcases le_total m n with hmn | hnm
          · rw [← neg_sub, Valuation.map_neg]
            exact (hf' m n hmn).trans_lt
              ((pow_le_pow_right_of_le_one' w237831.le hm).trans_lt hN)
          · exact (hf' n m hnm).trans_lt
              ((pow_le_pow_right_of_le_one' w237831.le hn).trans_lt hN)
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete w892588
        have hLE : L ∈ E := by
          rw [← SetLike.mem_coe, w154558]
          refine isClosed_closure.mem_of_tendsto hL (Eventually.of_forall fun n => ?_)
          rw [← w154558]
          exact (f n : E).2
        have hball : ∀ n, Valued.v (g n - L) ≤ Valued.v π ^ n := by
          intro n
          have := (hclosed (g n) (π ^ n)).mem_of_tendsto hL
            (eventually_atTop.2 ⟨n, fun m hm => by
              simp only [Set.mem_ofPred_eq, map_pow]
              exact hf' n m hm⟩)
          simpa [map_pow] using this
        have w646408 : (⟨L, hLE⟩ : E) ∈ R := by
          rw [w142592]
          show Valued.v L ≤ 1
          have h0 := hball 0
          rw [pow_zero] at h0
          have hg0 : Valued.v (g 0) ≤ 1 := (w142592 _).1 (f 0).2
          calc Valued.v L = Valued.v (g 0 - (g 0 - L)) := by rw [sub_sub_cancel]
            _ ≤ max (Valued.v (g 0)) (Valued.v (g 0 - L)) := Valuation.map_sub _ _ _
            _ ≤ 1 := max_le hg0 h0
        refine ⟨⟨⟨L, hLE⟩, w646408⟩, fun n => ?_⟩
        rw [SModEq.sub_mem, hIn]
        exact hball n⟩ }
  have w804870 : HenselianRing R I := IsAdicComplete.henselianRing R I
  refine { is_henselian := fun p hp a₀ h₁ h₂ => ?_ }
  rw [w942753] at h₁ ⊢
  exact HenselianRing.is_henselian p hp a₀ h₁ (h₂.map _)

theorem w032186 {X : Type} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Valued.v (f x) ≤ Valued.v (g x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hfx : f x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact not_lt_zero hx
  have h1 : {y : M | Valued.v y = Valued.v (f x)} ∈ 𝓝 (f x) :=
    Valued.locally_const (by simpa using hfx)
  have h2 : {y : M | Valued.v (y - g x) < Valued.v (f x)} ∈ 𝓝 (g x) :=
    ((continuous_id.sub continuous_const).tendsto' (g x) 0 (sub_self _))
      (w816837 hfx)
  filter_upwards [hf.continuousAt h1, hg.continuousAt h2] with y hy1 hy2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage] at hy1 hy2 ⊢
  rw [hy1]
  have : g y = (g y - g x) + g x := by ring
  rw [this]
  exact Valuation.map_add_lt _ hy2 hx

theorem w750081 [CompleteSpace M] (A : IntermediateField L' M)
    (d : M → M) (w143579 : ∀ a ∈ A, d a ∈ A)
    (w081924 : ∀ a ∈ A, ∀ b ∈ A, d (a + b) = d a + d b)
    (hmul : ∀ a ∈ A, ∀ b ∈ A, d (a * b) = a * d b + b * d a)
    (w239453 : ∀ (c : L'), ∀ a ∈ A, d (algebraMap L' M c * a) = algebraMap L' M c * d a)
    (hbound : ∀ a ∈ A, Valued.v (d a) ≤ Valued.v a) :
    ∃ w939101 : Derivation L' (w340212 A) (w340212 A),
      (∀ a ∈ A, ∀ h : a ∈ w340212 A, ((w939101 ⟨a, h⟩ : w340212 A) : M) = d a) ∧
      ∀ e : w340212 A, Valued.v ((w939101 e : w340212 A) : M) ≤ Valued.v (e : M) := by
  set E := w340212 A with hE
  have w120795 : ∀ a ∈ A, a ∈ E := fun a ha => w856239 A ha
  have w579870 : d 0 = 0 := by
    have := w081924 0 A.zero_mem 0 A.zero_mem
    rw [add_zero] at this
    exact left_eq_add.mp this
  have w485261 : ∀ a ∈ A, ∀ b ∈ A, d (a - b) = d a - d b := by
    intro a ha b hb
    have := w081924 (a - b) (A.sub_mem ha hb) b hb
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have w131366 : IsClosed (E : Set M) := by rw [hE, w154558]; exact isClosed_closure
  have : CompleteSpace E := w131366.completeSpace_coe
  let e : A → E := fun a => ⟨a, w120795 a a.2⟩
  let f : A → E := fun a => ⟨d a, w120795 _ (w143579 a a.2)⟩
  have w183938 : IsUniformInducing (Subtype.val : E → M) := isUniformInducing_val (E : Set M)
  have w823260 : IsUniformInducing (Subtype.val : A → M) := isUniformInducing_val (A : Set M)
  have he : IsUniformInducing e := (w183938.of_comp_iff (f := e)).1 w823260
  have w692779 : DenseRange e := by
    intro x
    have hind : Topology.IsInducing (Subtype.val : E → M) := w183938.isInducing
    rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
    have : Subtype.val '' Set.range e = (A : Set M) := by
      ext y
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact a.2
      · intro hy
        exact ⟨e ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [this, ← w154558]
    exact x.2
  have hfu : UniformContinuous f := by
    rw [w183938.uniformContinuous_iff]
    show UniformContinuous fun a : A => d (a : M)
    change Tendsto _ _ _
    rw [uniformity_eq_comap_nhds_zero M, Filter.tendsto_comap_iff]
    intro s hs
    obtain ⟨z, hz, hzs⟩ := w310845 hs
    have hU : {p : A × A | Valued.v ((p.2 : M) - p.1) < Valued.v z} ∈ uniformity A := by
      rw [uniformity_subtype, uniformity_eq_comap_nhds_zero M, Filter.comap_comap]
      exact Filter.preimage_mem_comap (w816837 hz)
    refine Filter.mem_map.2 (Filter.mem_of_superset hU fun p hp => hzs ?_)
    simp only [Set.mem_ofPred_eq] at hp
    show Valued.v (d (p.2 : M) - d p.1) < Valued.v z
    rw [← w485261 _ p.2.2 _ p.1.2]
    exact lt_of_le_of_lt (hbound _ (A.sub_mem p.2.2 p.1.2)) hp
  let ψ : E → E := (he.isDenseInducing w692779).extend f
  have w313463 : ∀ a, ψ (e a) = f a := uniformly_extend_of_ind he w692779 hfu
  have w363611 : Continuous ψ := (uniformContinuous_uniformly_extend he w692779 hfu).continuous
  have w144612 : Continuous fun x : E => (x : M) := continuous_subtype_val
  have w183246 : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    refine isClosed_property2 w692779 (isClosed_eq ?_ ?_) ?_
    · exact w363611.comp (continuous_induced_rng.2
        ((w144612.comp continuous_fst).add (w144612.comp continuous_snd)))
    · exact continuous_induced_rng.2 ((w144612.comp (w363611.comp continuous_fst)).add
        (w144612.comp (w363611.comp continuous_snd)))
    · intro a b
      have : e a + e b = e (a + b) := rfl
      rw [this, w313463, w313463, w313463]
      exact Subtype.ext (w081924 _ a.2 _ b.2)
  have hmul' : ∀ x y : E, ψ (x * y) = x * ψ y + y * ψ x := by
    refine isClosed_property2 w692779 (isClosed_eq ?_ ?_) ?_
    · exact w363611.comp (continuous_induced_rng.2
        ((w144612.comp continuous_fst).mul (w144612.comp continuous_snd)))
    · exact continuous_induced_rng.2
        (((w144612.comp continuous_fst).mul (w144612.comp (w363611.comp continuous_snd))).add
          ((w144612.comp continuous_snd).mul (w144612.comp (w363611.comp continuous_fst))))
    · intro a b
      have : e a * e b = e (a * b) := rfl
      rw [this, w313463, w313463, w313463]
      exact Subtype.ext (hmul _ a.2 _ b.2)
  have w535556 : ∀ (c : L') (x : E), ψ (c • x) = c • ψ x := by
    intro c
    have w387345 : ∀ x : E, ((c • x : E) : M) = algebraMap L' M c * x :=
      fun x => Algebra.smul_def c (x : M)
    refine isClosed_property w692779 (isClosed_eq ?_ ?_) ?_
    · exact w363611.comp (continuous_induced_rng.2 (by
        simp only [Function.comp_def, w387345]
        exact continuous_const.mul w144612))
    · exact continuous_induced_rng.2 (by
        simp only [Function.comp_def, w387345]
        exact continuous_const.mul (w144612.comp w363611))
    · intro a
      have : c • e a = e (c • a) := rfl
      rw [this, w313463, w313463]
      apply Subtype.ext
      rw [w387345]
      exact (congrArg d (Algebra.smul_def c (a : M))).trans (w239453 c _ a.2)
  have w700477 : ∀ x : E, Valued.v ((ψ x : E) : M) ≤ Valued.v (x : M) := by
    refine isClosed_property w692779 (w032186 (w144612.comp w363611) w144612) ?_
    intro a
    rw [w313463]
    exact hbound _ a.2
  let ℓ : E →ₗ[L'] E :=
    { toFun := ψ
      map_add' := w183246
      map_smul' := w535556 }
  refine ⟨Derivation.mk' ℓ fun x y => ?_, fun a ha h => ?_, fun x => w700477 x⟩
  · simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact hmul' x y
  · have : (⟨a, h⟩ : E) = e ⟨a, ha⟩ := rfl
    change ((ψ (⟨a, h⟩ : E) : E) : M) = d a
    rw [this, w313463]

end Closure

end w439130.w611278.w564651
