import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical

namespace w816080

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem w156939 (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem w690845 {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [w156939, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem v044886 {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem w154774 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (w702225 Ω F ρ))

theorem w501799 : ((w410163 (d.image (w702225.w942729 c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (w410163 d : Set (Fin ρ → Ω)) := by
  simp only [w410163, Finset.coe_image, Set.image_image]
  rfl

theorem w992298 : ((w648733 (d.image (w702225.w942729 c)) : Finset (w467740 F ρ)) : Set (w467740 F ρ)) =
    (algebraMap Ω F c • ·) '' (w648733 d : Set (w467740 F ρ)) := by
  simp only [w648733, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem w944705 (V : ValuationSubring F) :
    w592866 (d.image (w702225.w942729 c)) V = V.valuation (algebraMap Ω F c) * w592866 d V := by
  unfold w592866
  rw [Finset.sup_image, ← v044886]
  congr 1
  funext i
  simp [w702225.w942729, Algebra.smul_def]

theorem w549965 (V : ValuationSubring F) :
    v458770 (d.image (w702225.w942729 c)) V = V.valuation (algebraMap Ω F c) * v458770 d V := by
  unfold v458770
  rw [Finset.sup_image, ← v044886]
  congr 1
  funext i
  simp [w702225.w942729, Algebra.smul_def]

variable {d}

theorem w382998 (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : v142819 b (d.image (w702225.w942729 c)) = v142819 b d := by
  ext v
  simp only [v142819, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [w501799, w690845 hc, smul_smul]
  have h : c⁻¹ * (i.w942729 c).c = i.c := by simp [w702225.w942729, hc]
  rw [h]

theorem w248521 {E P : Set (Fin ρ → Ω)} {G : Set (w467740 F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : v088177 E P G V u x σ) :
    v088177 E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, w156939, w156939, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem w161053 (hc : c ≠ 0) (h : w668408 E n d) : w668408 E n (d.image (w702225.w942729 c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.w942729 c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [w501799, eq_top_iff]
    intro v _
    rw [w690845 hc, hs]
    trivial
  sec V hV := by
    have h1 := w154774 hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [w944705, h1, one_mul, h₁], by rw [w549965, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.w942729 c).g.1 j - (i.w942729 c).g.2 * E.v674267 V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.v674267 V j) := by
      simp only [w702225.w942729, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [w944705, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem w528603 (hc : c ≠ 0) {V : ValuationSubring F} (h : w514595 t E b d V) : w514595 t E b (d.image (w702225.w942729 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, w800729, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, w944705], hxV, ?_, ?_⟩
  · rw [w382998 b hc, w501799, w992298]
    exact w248521 hc w800729
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem w190307 (hc : c ≠ 0) {V : ValuationSubring F} (h : w411677 E d V) : w411677 E (d.image (w702225.w942729 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have w181343 : {ω | ∃ i' ∈ d.image (w702225.w942729 c), ∃ i'' ∈ d.image (w702225.w942729 c), ω = i'.s • v231836 E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • v231836 E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w674330, h1, rfl⟩, _, ⟨w399631, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨w674330, h1, w399631, h2, rfl⟩, by rw [show (w674330.w942729 c).s = algebraMap Ω F c * w674330.s from Algebra.smul_def c w674330.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨w674330, h1, w399631, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨w674330, h1, rfl⟩, _, ⟨w399631, h2, rfl⟩, by rw [show (w674330.w942729 c).s = algebraMap Ω F c * w674330.s from Algebra.smul_def c w674330.s, mul_smul]; rfl⟩
  have w712491 : w687699 E.κ (i.w942729 c).g = algebraMap Ω F c • w687699 E.κ i.g := by
    rw [← w584171, ← w584171, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [w181343, w690845 hC, w712491, inv_smul_smul₀ hC]
  exact h i hi

theorem w572906 {μ : w877358 Ω F → ℝ} (h : v148612 t E b d μ) : v148612 t E b (d.image (w702225.w942729 c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [w944705, w549965]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem w648295 [w030724 Ω F] (hM : w458836) (hC : w620385) (X : Frame Ω F) (μ : w877358 Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : w218967 X μ m (a • q) = w218967 X μ m q := by
  have : v964276 Ω (a • q) = v964276 Ω q := by
    unfold v964276
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.w107207 hM hC ha q
  rw [w218967, w218967, this]

theorem w479583 [w030724 Ω F] (hM : w458836) (hO : w620385) (hc : c ≠ 0) {μ : w877358 Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : v028199 t E n b d μ 𝒱 z) :
    v028199 t E n b (d.image (w702225.w942729 c)) μ 𝒱 z where
  w765667 := h.w765667
  depth := w572906 h.depth
  top q hq w190203 w573381 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) w190203
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, w573381 V hV, w549965, ← mul_assoc, e, one_mul]
    rwa [w648295 hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq w190203 w573381 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) w190203
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, w573381 V hV, w944705, ← mul_assoc, e, one_mul]
    rwa [w648295 hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem w787159 (hc : c ≠ 0) (h : w042895 L t E n b d) : w042895 L t E n b (d.image (w702225.w942729 c)) where
  adm := w161053 hc h.adm
  w253013 V hV := w528603 hc (h.w253013 V hV)
  log V hV := w190307 hc (h.log V hV)
  w422886 := by
    rw [w382998 b hc]
    exact h.w422886

theorem w885711 (hc : c ≠ 0) {z y : ℝ} (h : w711897 E b d z y) : w711897 E b (d.image (w702225.w942729 c)) z y := by
  unfold w711897 at h ⊢
  rw [w382998 b hc]
  exact h

end w816080

open w816080 in
theorem w514930 : w245073 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨w787159 hc hF, z, μ, 𝒱, w885711 hc hP, w479583 k.w482450.w633397 k.w482450.w041664 hc hC⟩

end w439130.w893729.v024315
