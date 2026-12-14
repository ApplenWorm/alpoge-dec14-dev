import P.M83051

namespace w439130.w902588

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w137340 {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := w030724.w734117 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem w803618 {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem w951097 (hI : w619956) (hX : w470032)
    (hM : w458836) (hA : w290944) (hC : w620385) (hR : w420554) (hV : w424825)
    (P : w877358 k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.v494659 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have w375812 := w137340 (k := k) hx
  have w257526 : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have w784561 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let w779472 : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain w779472 := w375812
  have : IsFractionRing w779472 F := w257526
  let ψ : w779472 →+* P.R := (w779472.subtype).codRestrict P.R (fun g => w784561 g.1 g.2)
  let p : Ideal w779472 := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : w779472, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, w573381⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val w573381
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have w567796 : y ∈ w779472 := (hI k F x y hnc).2 fun Q hQ => Q.w305260 hM hA hQ (Q.w133803 hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.v121985 y := (P.w428718 hy0).1 (P.w086193 hV hxP)
    intro hbot
    have hyp : (⟨y, w567796⟩ : w779472) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have w358124 : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 w358124
    rw [mul_inv_cancel₀ hy0, P.v976526 hM] at h1
    have h2 : 0 ≤ P.v121985 y⁻¹ := (P.w428718 w358124).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime w779472 p
  have w198468 : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain w779472 hpne B.toSubring
  by_cases w029106 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [w029106]⟩
  obtain ⟨w586492, h0, w767044, hfe⟩ := IsFractionRing.div_surjective (A := w779472) f
  have w064842 : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, w767044⟩ (Subtype.ext h)
  have w311748 : f = (w586492 : F) / (h0 : F) := hfe.symm
  have w229887 : (w586492 : F) ≠ 0 := fun h => w029106 (by rw [w311748, h, zero_div])
  have hle := LocalSubring.le_ofPrime w779472 p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨w586492, hle w586492.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (w586492 : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := w803618 p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [w311748, inv_div]; field_simp; linear_combination hc'
    have w568271 : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero w029106 hcs
    have w782775 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases w322472 : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ w322472
    · exact ⟨s', s'.2, g', g'.2, w568271, hinv g' w322472, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = w586492 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := w803618 p c.2
    have hcf : (c : F) = f := by
      rw [w311748]; field_simp; linear_combination hc'
    have w782775 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, w782775, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem w510930 (hX : w470032) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := w030724.w734117 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have w617162 : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := w617162.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem w502052 : w184293 := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := w030724.w059386 (k := k) (F := F)
  have w947800 : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.v494659 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, w947800, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply w947800 c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := w510930 hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.v121985 (a y))).toNat : ℕ) : ℤ) with w312233
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.v494659 (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.v121985 (a y))).toNat) hy
      have h2 : (-(P.v121985 (a y))) ≤ ((-(P.v121985 (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.v121985 (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [w312233]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.v494659 0 g ∧ P.v494659 (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨w767044, w420040⟩
        refine ⟨by simpa using P.w058150 hM hg0 w767044, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.w058150 hM hg0 w420040
        · simpa using P.w058150 hM w767044 hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨w767044, w420040⟩
        exact ⟨hA k F P _ _ _ hg0 w767044, by rw [map_add]; exact hA k F P _ _ _ hg1 w420040⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.w133803 hC c, ?_⟩
        show P.v494659 (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.w826404 (by omega) (P.w133803 hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have w364377 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.v494659 (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, w767044, hhi, rfl⟩ :=
    w951097 hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have w036682 : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ w767044]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ w767044, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [w036682]
  have w168975 : P.v494659 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.w058150 hM (P.w305260 hM hA (w364377 g hg) (by simpa using P.w058150 hM hf (w364377 h hh))) w168975

end w439130.w902588
