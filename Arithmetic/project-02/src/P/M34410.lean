import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section w124567

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [w030724 Ω F] [w030724 Ω F'] [Fintype ι] {t : Ω}

theorem w452440 (k : w032377) (Q : w877358 Ω F') {f : F} (hf : f ≠ 0) :
    Q.v121985 (algebraMap F F' f) = Q.w444202 F * (Q.v746011 F).v121985 f := k.w482450.w565501 Ω F F' Q f hf

theorem w962853 (k : w032377) (Q : w877358 Ω F') : 0 < Q.w444202 F := by
  have hC := k.w482450
  have hp := (Q.v746011 F).w211839 hC.w477299
  have h1 := w452440 k Q hp
  rw [(Q.v746011 F).w768506 hC.w477299, mul_one] at h1
  by_contra h0
  have he : Q.w444202 F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.v746011 F).v901826 ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.v121985 (algebraMap F F' (Q.v746011 F).v901826⁻¹) = 0 := by
    rw [map_inv₀, Q.w926864 hC.w633397 hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.v746011 F).v901826⁻¹ ∈ Q.R := (hC.w130204 Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.v746011 F).v901826⁻¹ ∈ (Q.v746011 F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.w130204 Ω F (Q.v746011 F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.v746011 F).w926864 hC.w633397 hp, (Q.v746011 F).w768506 hC.w477299] at h5
    omega

theorem w967364 (k : w032377) (Q : w877358 Ω F') {n : ℤ} {f : F} (hf : (Q.v746011 F).v494659 n f) :
    Q.v494659 (Q.w444202 F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [w452440 k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem w454407 (k : w032377) (Q : w877358 Ω F') {f : F} (hf : (Q.v746011 F).v494659 0 f) :
    Q.val (algebraMap F F' f) = (Q.v746011 F).val f := by
  have hC := k.w482450
  apply Q.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
  have h1 := (Q.v746011 F).w086193 hC.w701526 hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := w967364 k Q h1
  have h3 : (1 : ℤ) ≤ (Q.w444202 F : ℤ) := by exact_mod_cast w962853 k Q
  exact Q.w826404 (by linarith) h2

theorem w510759 (k : w032377) (w002935 : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (Q : w877358 Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.w444202 F * low s (Q.v746011 F) := by
  obtain ⟨-, w112245, ⟨i, hi, e⟩, -⟩ := (w002935 L Ω F t ht ι s hs).1 (Q.v746011 F)
  obtain ⟨-, w718143, ⟨i', hi', e'⟩, -⟩ := (w002935 L Ω F' t ht ι _ (w182019 (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.w444202 F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (w718143 i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, w452440 k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, w452440 k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((w112245 i').resolve_left hi'0) hr

theorem w131957 (k : w032377) (w002935 : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (Q : w877358 Ω F') :
    w574403 Ω (algebraMap F F' ∘ s) Q = Q.w444202 F * w574403 Ω s (Q.v746011 F) := by
  rw [((w002935 L Ω F' t ht ι _ (w182019 (algebraMap F F') hs)).1 Q).1, ((w002935 L Ω F t ht ι s hs).1 (Q.v746011 F)).1,
    w510759 k w002935 ht hs Q]
  ring

theorem w180540 (k : w032377) (w002935 : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : w877358 Ω F') :
    w095070 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.w444202 F * w095070 Ω s σ (Q.v746011 F) := by
  have hh := ((w002935 L Ω F t ht ι s hs).1 (Q.v746011 F)).1
  have hh' := ((w002935 L Ω F' t ht ι _ (w182019 (algebraMap F F') hs)).1 Q).1
  simp only [w095070, Finsupp.coe_add, Pi.add_apply, hh, hh', w902588.v432712 k.w482450.w907986 hσ,
    w902588.v432712 k.w482450.w907986 ((map_ne_zero (algebraMap F F')).2 hσ), w452440 k Q hσ,
    w510759 k w002935 ht hs Q]
  ring

theorem w662801 (k : w032377) (w002935 : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (Q : w877358 Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, v807956 (algebraMap F F' ∘ s) Q b = b c * v807956 s (Q.v746011 F) b := by
  have hC := k.w482450
  obtain ⟨-, w112245, -⟩ := (w002935 L Ω F t ht ι s hs).1 (Q.v746011 F)
  have hp := (Q.v746011 F).w211839 hC.w477299
  have hq := Q.w211839 hC.w477299
  have w136777 : algebraMap F F' (Q.v746011 F).v901826 ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, w428303⟩ : ∃ u, u = algebraMap F F' (Q.v746011 F).v901826 / Q.v901826 ^ (Q.w444202 F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [w428303]; exact div_ne_zero w136777 (zpow_ne_zero _ hq)
  have hu : Q.v121985 u = 0 := by
    rw [w428303, Q.w620740 hC.w633397 w136777 (zpow_ne_zero _ hq), w452440 k Q hp, (Q.v746011 F).w768506 hC.w477299,
      Q.w674486 hC.w633397 hq, Q.w768506 hC.w477299]
    ring
  have hum : Q.v121985 (u ^ low s (Q.v746011 F)) = 0 := by rw [Q.w674486 hC.w633397 hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.v746011 F)),
    (Q.v385516 hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold v807956
  rw [w510759 k w002935 ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.v746011 F).v494659 0 (s i / (Q.v746011 F).v901826 ^ low s (Q.v746011 F)) := by
    rcases w112245 i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.v746011 F).w620740 hC.w633397 h0 (zpow_ne_zero _ hp), (Q.v746011 F).w674486 hC.w633397 hp,
          (Q.v746011 F).w768506 hC.w477299]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.v901826 ^ ((Q.w444202 F : ℤ) * low s (Q.v746011 F)) =
      algebraMap F F' (s i / (Q.v746011 F).v901826 ^ low s (Q.v746011 F)) * u ^ low s (Q.v746011 F) := by
    rw [w428303, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.v494659 0 (algebraMap F F' (s i / (Q.v746011 F).v901826 ^ low s (Q.v746011 F))) := by
    simpa using w967364 k Q hsi
  rw [key, Q.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hg (Or.inr hum.ge), w454407 k Q hsi, map_mul]
  exact mul_comm _ _

theorem w919713 (k : w032377) (w002935 : w889322) (ht : v696127 L t) {s : ι → F} (hs : s ≠ 0) (Q : w877358 Ω F') :
    v818239 L (algebraMap F F' ∘ s) t Q = v818239 L s t (Q.v746011 F) := by
  obtain ⟨c, hc, hl⟩ := w662801 k w002935 ht hs Q
  obtain ⟨-, -, -, w713276, w817391, -⟩ := (w002935 L Ω F t ht ι s hs).1 (Q.v746011 F)
  have hm := k.w453110 ht
  have hp := hm.product c hc
  unfold v818239
  have e : (fun b : w267866 L t => w553964 (v807956 (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : w267866 L t => w553964 (b.1 c)) + fun b : w267866 L t => w553964 (v807956 s (Q.v746011 F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, w309752 ((map_ne_zero b.1).2 hc) (w713276 b)]
  rw [e, hm.w327158.add _ _ hp.1 w817391, hp.2, zero_add]

theorem w735716 (ly : w702376) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    w162444 (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = w162444 s n b σ := by
  unfold w162444
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have w914330 : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' w914330
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have w120835 : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have w673217 : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have w986238 : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [w986238]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem w803914 (k : w032377) {R : Type} [CommRing R] (D : v211053 Ω F) (D' : v211053 Ω F')
    (hD : ∀ Q, D' Q = Q.w444202 F * D (Q.v746011 F)) (g : w877358 Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.v746011 F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : w877358 Ω F => k.w482450.w923216 Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.v746011 F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.v746011 F) = (Q.w444202 F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ w713276
    exact Finset.disjoint_left.2 fun Q h1 h2 => w713276 (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem w598931 (k : w032377) (w002935 : w889322) (ly : w702376) (ht : v696127 L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    v952775 L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * v952775 L t s' s σ := by
  have h1 : (w095070 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * v818239 L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (w095070 Ω s σ).sum (fun P n => (n : ℝ) * v818239 L s' t P) := by
    rw [← w803914 k (w095070 Ω s σ) (w095070 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (w180540 k w002935 ht hs hσ)
      (v818239 L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [w919713 k w002935 ht hs' Q]
  have h2 : (w574403 Ω (algebraMap F F' ∘ s')).v957260 = finrank F F' * (w574403 Ω s').v957260 := by
    have := w803914 k (R := ℤ) (w574403 Ω s') (w574403 Ω (algebraMap F F' ∘ s')) (w131957 k w002935 ht hs') fun _ => 1
    simpa [v211053.v957260] using this
  have h3 : w525959 (fun b : w267866 L t => w162444 (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      w525959 (fun b : w267866 L t => w162444 s 1 b.1) σ := by
    unfold w525959
    congr 1
    funext b
    exact congrArg w553964 (w735716 ly 1 b.1 hσ)
  unfold v952775
  rw [h1, h2, h3]
  push_cast
  ring

end w124567

theorem w812641 : w623913 := by
  intro k w002935 ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.w482450
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have w235821 : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.w438562 Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.w438562 Ω F' (j y) w235821).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.v746011 F, w919713 k w002935 ht hs Q⟩,
    fun κ _ s' σ hs' hσ => w598931 k w002935 ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w428092 : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq w428092)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end w439130.w893729.Inter
