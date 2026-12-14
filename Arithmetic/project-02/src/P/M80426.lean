import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w431519
theorem v990423 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end w431519

theorem w431519 : w259980 := by
  classical
  intro b sd va F _ _ C x j I hj hI w062432
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨w253539, w866078, w466343⟩ := b.w370232 F C.field C.w236986 j hgen ht
  set n : ℕ := (-(j w253539).order).toNat with hn
  have w472461 : (j w253539).order = -(n : ℤ) := by omega
  have w143865 : 0 < n := by omega
  obtain ⟨w592256, hfin, w005232⟩ := sd F C.field C.w236986 j hgen ht w253539 n w866078 w472461 w143865
  have hfd : FiniteDimensional (IntermediateField.adjoin F {w253539}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, w673464, hden, -⟩ := b.closure F C.field w253539 w592256 hfd
  set A := integralClosure (Algebra.adjoin F {w253539}) C.field with w948971
  have hA : ∀ f, f ∈ A ↔ Field.w096939 j f := fun f => w005232 f
  have : IsDedekindDomain A := w673464
  have : FaithfulSMul A C.field := w431519.v990423 A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have w970366 : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {w253539}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, w970366⟩, ?_⟩
    change z = c * z / c
    field_simp
  have w947525 := (b.w160900 F C.field C.w236986 j hgen ht).1
  have w253186 : Function.Injective j := j.toRingHom.injective
  have w142592 : ∀ s : A, j s.1 ∈ w801563 j := fun s => (w947525 _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* w801563 j :=
    { toFun := fun s => ⟨j s.1, w142592 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : w801563 j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', w273197⟩ := (w947525 a.1).1 a.2
    have : f' = f := w253186 (w273197.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext w273197⟩
  set J : Ideal A := I.comap φ with w094489
  have w632629 : J ≠ ⊥ := by
    intro w513829
    apply hI
    rw [Submodule.eq_bot_iff] at w513829 ⊢
    intro a ha
    obtain ⟨f, hf, w741467⟩ := (w947525 a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a w741467
    have : s ∈ J := by rw [w094489, Ideal.mem_comap, hsa]; exact ha
    rw [w513829 s this, map_zero] at hsa
    exact hsa.symm
  have w036662 : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [w094489, Ideal.mem_comap] at hm ⊢
    exact w062432 ⟨m, by simpa [map_pow] using hm⟩
  have w846661 : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v w573381 => w573381 hs, fun H => w036662 ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨w271607, hp⟩
    have hp0 : p ≠ ⊥ := fun e => w632629 (le_bot_iff.1 (e ▸ w271607))
    exact H ⟨p, hp, hp0⟩ w271607
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors w632629
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have w712313 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have w257393 : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact w712313 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have w713667 : ∀ v, W v ≠ ⊤ := by
    intro v w573381
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have w936455 : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := w573381 ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ w936455] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.w878208 F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, w257393 v⟩
  have hloc : ∀ v, (W v).toSubring = w461946 (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have w307406 : ∀ v f, w593040 (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (w713667 v)
  have w713276 : ∀ v, z v ≠ x.v903378 := by
    intro v w573381
    have h1 : w253539 ∈ w461946 (z v) := by
      rw [← hloc v]
      exact w712313 v ⟨w253539, (hA _).2 w866078⟩
    rw [w573381, ← hj.2] at h1
    omega
  have w471838 : ∀ f (a : w801563 j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, w593040 y f) := by
    intro f a h
    obtain ⟨s, w827350, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [w094489, Ideal.mem_comap, hsa]
    rw [key, w846661, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, w307406, ← w827350]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, w471838⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, w573381⟩ := Finset.mem_image.1 hx
    exact w713276 v w573381

end w439130.w285463
