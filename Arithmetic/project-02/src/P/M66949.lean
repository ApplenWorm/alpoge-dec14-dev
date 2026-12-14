import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace Span

theorem w626910 {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem v066753 {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra w713276
  simp only [not_exists, not_and] at w713276
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (w713276 i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem v511322 {k K : Type} [Field k] [Field K] [Algebra k K] (P : w877358 k K) : P.v121985 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.w600707 0 = 0 := by
    unfold w877358.w600707
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [w877358.v121985, h0, hn]

theorem w314579 {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hC : w325526)
    (Φ : Frame k K) (P : w877358 k K) {z : K} (hz : P.v121985 z = 1) :
    Φ.D z ≠ 0 ∧ P.v121985 (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.w381394 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, v511322] at hz
      exact absurd hz (by norm_num)
    · rw [hC.w041664 k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.w348956 k K z hnc
  have hD := hC.w302471 k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem w679490 : w556550 := by
  intro hK hLK w285893 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : w325526 := hK.w482450
  obtain ⟨-, -, -, w114966, -, w119982⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (w169090 Ω (w157548 M G)) := hC.w581873 Ω F (w157548 M G)
  obtain ⟨r, e, w477261, w041700⟩ := w119982 (w169090 Ω (w157548 M G)) inferInstance
  have he : ∀ k, e k ∈ w210261 M G := fun k => by
    rw [w114966]
    refine ⟨by rw [← w477261]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := w041700 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have w639332 : ∀ φ ∈ w210261 M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [w114966] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [w477261]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := w041700 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have w497236 := hLK.w649625 L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, w774521, -, w298347⟩ := hR β
  have hO : ∀ f ∈ w210261 M G, f / G β ∈ M.v129527 β := fun f hf => hf β
  have w619113 : ∀ a ∈ M.v129527 β, M.ev β a ≠ 0 → (w143334 M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((w298347 a ha).2.2.2).1 h
    exact (Span.w626910 _ (w298347 a ha).1).1 ⟨h0, (w298347 a⁻¹ hi).1⟩
  have w135333 : ∀ a ∈ M.v129527 β, (w143334 M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.v129527 β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.w626910 _ (w298347 a ha).1).2 h
    exact ⟨h0, (w298347 a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, w000881⟩ := (w497236 β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, w388551⟩ := w639332 φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← w388551, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have w196696 := w619113 _ (hO φ hφ) (by rw [w000881]; exact one_ne_zero)
  rw [hsum] at w196696
  obtain ⟨k, -, hk⟩ := Span.v066753 (w143334 M β) Finset.univ _ _ (fun j _ => w774521 _ (hc j))
    (fun j _ => (w298347 _ (hO _ (he j))).1) w196696
  obtain ⟨w532320, w629873⟩ := w135333 _ (hO _ (he k)) hk
  have w789554 : e k ≠ 0 := (div_ne_zero_iff.1 w532320).1
  rw [inv_div] at w629873
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), w789554, w629873, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have w018566 : ∀ x ∈ M.v129527 β, ∀ y ∈ M.v129527 β, x * y ∈ M.v129527 β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have w526433 : ∀ f ∈ w210261 M G, f / e k ∈ M.v129527 β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact w018566 _ (hO f hf) _ w629873
  have w028350 : ∀ o ∈ M.v129527 β, M.gen X β * X.D o ∈ M.v129527 β := fun o ho =>
    (((w285893 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, w472461, -⟩ := (w497236 β).2 hd
  obtain ⟨c₂, hc₂, w974319⟩ := w639332 φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.v129527 β := w526433 _ hφ₂
  have w322930 : M.gen X β * X.D (φ₂ / e k) ∈ M.v129527 β := w028350 _ hψ
  have hw : (w143334 M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.tow398337
    have w484628 := hM.par β
    obtain ⟨-, w137131, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have w173606 := ((hK.loc.w672110 L Ω F t hB X b).1 _ _ w137131).2
    have hrd := hK.loc.w753029 L Ω F t hB X b S M hM
    have w112245 : ∀ a ∈ M.v129527 β, β.2.v494659 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (w298347 a ha).1).2
    have w755446 : M.red β.1 1 = 1 := by simpa using hV.w369072 β.1 1
    have hu : e k / G β ∈ M.v129527 β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.w574632 _ _ _ w629873.2.1 hu.2.1, h1, w755446]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have w065186 : β.2.v121985 (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.w633397 L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.v121985 (1 : S.K β.1) = 0 := by
        simpa using hC.w041664 L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (w112245 _ w629873).resolve_left hx0
      have h4 := (w112245 _ hu).resolve_left hy0
      omega
    have w018247 : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.v511322] at w472461
      exact absurd w472461 (by norm_num)
    have w649882 : β.2.v121985 (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.w574632 _ _ _ (hO _ hφ₂).2.1 w629873.2.1, hC.w633397 L (S.K β.1) β.2 _ _ w018247 hx0, w472461,
        w065186, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (w173606 _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (w173606 _).trans w484628.1.2.1
    have w207605 : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [w289150.w785338] using hrd β.1 _ hψ.2.1
    have w294697 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [w289150.w785338] using hrd β.1 _ w484628.1.2.1
    obtain ⟨w433746, w811506⟩ := Span.w314579 hC (S.X β.1) β.2 w649882
    obtain ⟨w773883, w238492⟩ := Span.w314579 hC (S.X β.1) β.2 w484628.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => w773883 (by
      rw [← w294697, h, zero_div]
      exact (hV.w156057 _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [w289150.gen, hβ]
    have w088162 : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have w418967 : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← w207605, ← w294697, w088162]
      exact hV.w574632 _ _ _ w322930.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => w433746 (by rw [w418967, h, zero_mul])
    have w593241 : β.2.v121985 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.w633397 L (S.K β.1) β.2 _ _ hw0 w773883
      rw [← w418967] at h1
      omega
    refine w619113 _ w322930 fun h0 => ?_
    have h1 := hC.w701526 L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have w211822 : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← w974319, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [w211822] at hw
  obtain ⟨j, -, hj⟩ := Span.v066753 (w143334 M β) Finset.univ _ _ (fun j _ => w774521 _ (hc₂ j))
    (fun j _ => (w298347 _ (w028350 _ (w526433 _ (he j)))).1) hw
  obtain ⟨hj0, w781174⟩ := w135333 _ (w028350 _ (w526433 _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    w028350 _ (w526433 _ (he j)), w781174⟩

end w439130.w893729.v024315
