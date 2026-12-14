import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w108146

open w439130.w705092.Field (w096939)

theorem w154774 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem w678573 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := w154774 W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem w006813 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem w595864 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra w713276
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, w154774 W hW _ (sub_ne_zero.mpr w713276)] at h
  exact lt_irrefl _ h

theorem w616411 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (w718680 : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ w718680 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end w108146

theorem w108146 : w513198 := by
  intro hB w886503 hV F _ _ C x j hx
  classical
  obtain ⟨w653367, -, hG, e0, he0⟩ := hB.words' F C
  have w498694 : v510282 F C.field := w653367.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.w160900 F C.field C.w236986 j hG ht).1
  obtain ⟨w253539, hy0, w346642⟩ := hB.w370232 F C.field C.w236986 j hG ht
  obtain ⟨n, hn, w143865⟩ : ∃ n : ℕ, (j w253539).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j w253539).order).toNat, by omega, by omega⟩
  obtain ⟨w592256, -, hA⟩ := w886503 F C.field C.w236986 j hG ht w253539 n hy0 hn w143865
  have w776756 := (hB.w238180 F C.field w498694 w253539 w592256).1.1
  have w960237 := hB.w380585 C.field (v911682 F w253539).toSubring w776756.w535623 w776756.fraction
  have w253639 : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.w096939 j f → j f ∈ w801563 j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : w801563 j), j f = a.1 → Field.w096939 j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [w253639 (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have w141248 : w253539 ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr w346642
  have w032191 : ∀ W ∈ w683356 F C.field, W ≠ ⊤ := by
    rintro W ⟨-, w390048⟩ rfl
    obtain ⟨c, hc⟩ := w390048 w253539 (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at w141248
      exact w141248 ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.w096939 j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.w096939 j s ∧ W.valuation s = 1 ∧ Field.w096939 j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (w960237.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have w107972 : ∀ (y : C.v294081) (χ : w801563 j →ₐ[F] F), w078688 j y χ ↔
      ∀ f (hf : Field.w096939 j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have w573381 := (hV F C y.v903378 (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (w573381 _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a w741467
      have hf := off f a w741467
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext w741467.symm
      exact (w573381 _).2 (h f hf)
  have w383021 : ∀ (y : C.v294081) (χ χ' : w801563 j →ₐ[F] F),
      w078688 j y χ → w078688 j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [w107972] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, w741467⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext w741467.symm
    exact w108146.w595864 _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have w741303 : ∀ (W W' : ValuationSubring C.field) (χ : w801563 j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.w096939 j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.w096939 j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => w108146.w006813 W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have w497691 := w108146.w678573 W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have w357145 : s * g ∈ W' := w108146.w006813 W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at w357145 ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, w497691, inv_one, mul_one]
    exact w357145
  let ψ : v911682 F w253539 →ₐ[F] w801563 j :=
    (j.comp (v911682 F w253539).val).codRestrict (w801563 j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have w022619 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (w253639 (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, w741467⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext w741467⟩
  let w294099 := AlgEquiv.ofBijective ψ w022619
  have w926895 : ∀ y : C.v294081, y ≠ x → ∃ χ, w078688 j y χ := by
    intro y hyx
    have w909655 : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have w615213 := (e0 y).2.2
    have w713276 : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have w734129 := ((hB.w885677 F C.field w498694).2.2.2 (e0 y).1 w909655).1 (w032191 _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => w032191 _ (e0 x).2 (w734129.2.2 _ (lt_of_le_of_ne h w713276))
    obtain ⟨z, w925840, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.w096939 j f → f ∈ (e0 y).1 := fun f hf => hf _ w909655 ⟨z, w925840, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W w909655
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := w615213 w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : v911682 F w253539 →+* W :=
      ((v911682 F w253539).val : v911682 F w253539 →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let w386454 : w801563 j →+* F := ρ.comp (inc.comp w294099.symm.toAlgHom.toRingHom)
    let χ : w801563 j →ₐ[F] F :=
      { w386454 with
        commutes' := fun c => by
          change ρ (inc (w294099.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (w107972 y χ).2 fun f hf => ?_⟩
    have e : w294099.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (w294099.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : w801563 j →ₐ[F] F, ∃ y : C.v294081, y ≠ x ∧ w078688 j y χ := by
    intro χ
    let w113164 : v911682 F w253539 →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, w102701⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (v911682 F w253539).toSubring) (RingHom.ker (w113164 : v911682 F w253539 →+* F))
      (RingHom.ker_ne_top _)
    have w020163 : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((v911682 F w253539).algebraMap_mem c)
    have w752278 : ∀ f (hf : Field.w096939 j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine w102701 ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (v911682 F w253539) (χ ⟨j f, mem f hf⟩) :
        v911682 F w253539), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change w113164 ⟨f, _⟩ - w113164 (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have w658474 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => w108146.w006813 B w020163 f _ (w752278 f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := w752278 s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, w108146.w616411 B w020163 s g _ _ ha hs1 (w752278 s hs) (w752278 _ hsg)⟩
    let y := e0.symm ⟨B, w020163, w658474⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (w107972 y χ).2 (by rw [hy]; exact w752278)⟩
    have : w253539 ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA w253539).2 hy0)
    exact w141248 this
  have w851666 : ∀ (y y' : C.v294081) (χ : w801563 j →ₐ[F] F),
      w078688 j y χ → w078688 j y' χ → y = y' := by
    intro y y' χ h h'
    rw [w107972] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (w741303 _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (w741303 _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd w319936 using fun y : {y : C.v294081 // y ≠ x} => w926895 y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (w851666 _ _ _ (w319936 a) (by rw [hab]; exact w319936 b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => w383021 _ _ _ h (w319936 y), fun h => by rw [h]; exact w319936 y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, w383021 _ _ _ (w319936 _) hy⟩

end w439130.w285463
