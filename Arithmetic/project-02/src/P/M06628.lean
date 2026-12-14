import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev w345367 (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def w549235 (w : Valuation F ℝ≥0) (f : F) : w345367 w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def w031252 (b : Valuation Ω ℝ≥0) (hb : w338792 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.v159485 c

noncomputable def w257951 (b : Valuation Ω ℝ≥0) (hb : w338792 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (w345367 w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (w031252 b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem w904683 (a : w.valuationSubring) : w549235 w a = IsLocalRing.residue _ a := by
  rw [w549235, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem w361684 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem w410165 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    w549235 w (f + f') = w549235 w f + w549235 w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [w549235, w549235, w549235, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem w637486 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    w549235 w (f * f') = w549235 w f * w549235 w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [w549235, w549235, w549235, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem w118918 {f : F} (hf : w f ≤ 1) : w549235 w f = 0 ↔ w f < 1 := by
  rw [w549235, dif_pos hf, IsLocalRing.residue_eq_zero_iff, w361684]

theorem w488584 : w549235 w 0 = 0 :=
  (w118918 w (by simp)).mpr (by simp)

theorem w073420 (y : w345367 w) : ∃ f, w f ≤ 1 ∧ w549235 w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, w904683 w a⟩

theorem w379861 (b : Valuation Ω ℝ≥0) (hb : w338792 L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    w549235 w (algebraMap Ω F c) = IsLocalRing.residue _ (w031252 b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.w105734 h
  rw [w549235, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, w361684]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem w594119 (b : Valuation Ω ℝ≥0) (hb : w338792 L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : w184750 L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : w781595 b P p') :
    w549235 w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (w031252 b hb w hw)) (w549235 w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have w795580 : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra w713276
    rw [hb.const _ w713276] at h0
    exact lt_irrefl _ h0
  rw [h1, w904683, map_sum, eval₂_eq_sum_range' _ w795580,
    show w549235 w z = IsLocalRing.residue _ ⟨z, hz⟩ from w904683 w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← w904683 w ⟨_, hc k⟩]
  exact congrArg (· * _) (w379861 w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem w950502 {z : F} (hw : w549286 b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem w764060 (hC : w325526) (hP : w184750 L b) (w282145 : w133420) (hb : w338792 L b) [w030724 Ω F]
    (z : F) (hw : w549286 b w z) :
    letI := w257951 b hb w (fun c => (hw c).1)
    w030724 L (w345367 w) ∧ Transcendental L (w549235 w z) := by
  letI := w257951 b hb w (fun c => (hw c).1)
  have w855606 : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := w950502 w hw
  obtain ⟨w842655, w059995, w068074⟩ := w282145 L Ω F b hb w z hw
  have w789970 : ∀ p' : Polynomial L, aeval (w549235 w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (w031252 b hb w w855606)) (w549235 w z) p' := fun p' => rfl
  have w592256 : Transcendental L (w549235 w z) := by
    intro halg
    obtain ⟨p', w543900, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : w902116 b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => w543900 (hs.2.mpr h))
    have h1 := w842655 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := w594119 w b hb w855606 hP hz _ _ hr
    rw [← w789970, hp'] at h2
    have h3 := (w118918 w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => w059995 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.w438562 Ω F z hnc).1
  have hind : ∀ s : Finset (w345367 w),
      LinearIndependent L⟮w549235 w z⟯ (fun i : s => (i : w345367 w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y w722820 w594193 using fun y : s => w073420 w (y : w345367 w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg w271445
    by_contra hj0
    haveI : Nonempty s := ⟨w271445⟩
    obtain ⟨p, q, hq, hpq⟩ := w068074 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p w271445 ≠ 0 := by
      intro h
      apply hj0
      have := (hpq w271445).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨w630743, hj1⟩ := Finite.exists_max fun j => w902116 b (p j)
    obtain ⟨k, hk⟩ := hP.w571671 (p w630743)
    have hc0 : (p w630743).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc w902116 b (p w271445) ≤ w902116 b (p w630743) := hj1 w271445
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p w630743).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p w630743).coeff k)⁻¹ * p j
    have w220496 : ∀ j, w902116 b (P j) = (b ((p w630743).coeff k))⁻¹ * w902116 b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, w902116 b (P j) ≤ 1 := fun j => by
      rw [w220496]
      calc (b ((p w630743).coeff k))⁻¹ * w902116 b (p j) ≤ (b ((p w630743).coeff k))⁻¹ * b ((p w630743).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have w699248 : w902116 b (P w630743) = 1 := by rw [w220496, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have w964233 : p' w630743 ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' w630743)).2.mp h
      rw [w699248] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p w630743).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [w842655]; exact hP1 j
    have w418967 : ∑ j, eval₂ ((IsLocalRing.residue _).comp (w031252 b hb w w855606)) (w549235 w z) (p' j) *
        (j : w345367 w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, w722820 j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (w549235 w) hsum'
      rw [e1, w904683, map_sum, w488584] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← w904683 w ⟨aeval z (P j), hwP j⟩, ← w904683 w ⟨Y j, w722820 j⟩]
      exact congrArg₂ (· * ·) (w594119 w b hb w855606 hP hz _ _ (hp' j)).symm (w594193 j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (w549235 w z)) (p' j)) (by
      rw [← w418967]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) w630743
    apply w592256
    refine ⟨p' w630743, w964233, ?_⟩
    have := congrArg (algebraMap L⟮w549235 w z⟯ (w345367 w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮w549235 w z⟯ (w345367 w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮w549235 w z⟯ (w345367 w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.w861047, hb.char, ⟨_, w592256, inferInstance⟩⟩, w592256⟩

theorem w096786 (hC : w325526) (hP : w184750 L b) (w282145 : w133420) (hb : w338792 L b) [w030724 Ω F]
    (z : F) (hw : w549286 b w z) :
    letI := w257951 b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (w345367 w) (w345367 w), D (w549235 w z) = 1 := by
  letI := w257951 b hb w (fun c => (hw c).1)
  obtain ⟨w539097, w592256⟩ := w764060 w hC hP w282145 hb z hw
  exact hC.w348956 L (w345367 w) (w549235 w z) fun c h => w592256 (h ▸ isAlgebraic_algebraMap c)

noncomputable def w161609 (hC : w325526) (hP : w184750 L b) (w282145 : w133420) (hb : w338792 L b) [w030724 Ω F]
    (z : F) (hw : w549286 b w z) : @Frame L (w345367 w) _ _ (w257951 b hb w (fun c => (hw c).1)) :=
  letI := w257951 b hb w (fun c => (hw c).1)
  ⟨w549235 w z, Classical.choose (w096786 w hC hP w282145 hb z hw),
    Classical.choose_spec (w096786 w hC hP w282145 hb z hw)⟩

end

theorem w652028 : w265860 := by
  intro hC hP w669937 w282145 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have w855606 : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : w753444 L :=
    { ι := ι
      K := fun i => w345367 (v i)
      alg := fun i => w257951 b hb (v i) (fun c => (hg i c).1)
      w482450 := fun i => (w764060 (v i) hC hPK w282145 hb (z i) (hg i)).1
      X := fun i => w161609 (v i) hC hPK w282145 hb (z i) (hg i)
      w224517 := id
      pos := inferInstance
      w460929 := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => w549235 (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := w855606
      inj := hinj
      w315292 := fun i f f' hf hf' => w410165 (v i) hf hf'
      w574632 := fun i f f' hf hf' => w637486 (v i) hf hf'
      w369072 := fun i c => w904683 (v i) (w031252 b hb (v i) (w855606 i) c)
      w156057 := fun i f hf => w118918 (v i) hf
      w429765 := fun i y => w073420 (v i) y
      frame := fun i => ⟨w950502 (v i) (hg i), rfl⟩ }

end w439130.w902588.w984841
