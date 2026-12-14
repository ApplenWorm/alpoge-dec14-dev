import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w155463

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def v926054 (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem v485645 (B : Subalgebra F K) (hB : w967832 B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (v926054 B W h)) ∧
      (RingHom.ker ((residue W).comp (v926054 B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (v926054 B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (v926054 B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.w535623
  set q := (residue W).comp (v926054 B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have w713276 : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal w713276
  refine ⟨?_, hmax, w713276, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, w827350⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, w827350⟩, ?_⟩
  have w751579 : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, w751579, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, w827350⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem w521518 (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (w441061 : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, w827350⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (w441061 ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, w827350⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem v714870 (B : Subalgebra F K) (hB : w967832 B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.w535623
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (v926054 B (W i) (h i))
  have hq := fun i => v485645 B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have w713276 : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact w521518 B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact w521518 B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (w713276 i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (v926054 B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end w155463

theorem w155463 : w219221 := by
  intro b w886503 hV F _ _ P j hj
  obtain ⟨w653367, -, hG, -⟩ := b.words' F P.C
  have w498694 : v510282 F P.C.field := w653367.1
  obtain ⟨φ, w213379, w273160⟩ := b.w370232 F P.C.field P.C.w236986 j hG hj.1
  obtain ⟨w806320, -, w236528⟩ := w886503 F P.C.field P.C.w236986 j hG hj.1 φ (-(j φ).order).toNat w213379
    (by omega) (by omega)
  have hB : w967832 (v911682 F φ) := (b.w238180 F P.C.field w498694 φ w806320).1.1
  have w387345 : Algebra.Smooth F (v911682 F φ) := (b.w957077 F P.C.field w498694 _ hB).1
  obtain ⟨hreg, w451795⟩ := b.w160900 F P.C.field P.C.w236986 j hG hj.1
  have w428092 : (v911682 F φ).map j = w801563 j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (w236528 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (w236528 f).2 hf, rfl⟩
  have w253186 : Function.Injective j := j.toRingHom.injective
  let eB : v911682 F φ ≃ₐ[F] w801563 j :=
    ((v911682 F φ).equivMapOfInjective j w253186).trans (Subalgebra.equivOfEq _ _ w428092)
  have heB : ∀ c, ((eB c : w801563 j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨w472461, w328243⟩, -⟩ := b.w658876 F P.C.field P.C.w236986 j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, w472461, w328243⟩, ?_⟩
  obtain ⟨-, eL, w842380⟩ := b.w878208 F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = w461946 y.1 := fun y => (w842380 y.1).1
  have w996341 : Function.Injective W := fun y y' w315725 =>
    Subtype.ext (eL.injective (Subtype.ext w315725))
  have w713667 : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : v911682 F φ), c.1 ∈ W y := by
    intro y c
    refine (w236528 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra w713276
    simp only [not_exists, not_and, not_lt] at w713276
    have hx : W y = (eL P.x.v903378).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(w842380 P.x.v903378).1]
      ext z
      change z ∈ W y ↔ z ∈ w461946 P.x.v903378
      rw [← hj.2 z]
      exact ⟨w713276 z, w451795 (W y) (eL y.1).2 w713276 z⟩
    have hyx : y.1 = P.x.v903378 := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ v911682 F φ, (W y).valuation s = 1 ∧ s * f ∈ v911682 F φ := by
    intro y
    have hO := b.w380585 P.C.field (v911682 F φ).toSubring hB.w535623 hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, w271331, hI₀, w713276, w062432, hfin, hρ⟩ :=
    w155463.v714870 (v911682 F φ) hB W w996341 w713667 hsub happ
  let I : Ideal (w801563 j) := Ideal.comap (eB.symm : w801563 j →+* v911682 F φ) I₀
  have w361376 : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have w379589 : I = Ideal.map (eB : v911682 F φ →+* w801563 j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : v911682 F φ →+* w801563 j) ((w361376 a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, w361376]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a w741467
    have hpre : (eB.symm a).1 = f := w253186 (by rw [← heB, AlgEquiv.apply_symm_apply, w741467])
    rw [w361376, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply w713276
    rw [eq_bot_iff]
    intro c hc
    have w906234 : eB c ∈ I := by
      rw [w361376, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at w906234
    rw [Ideal.mem_bot]
    exact eB.injective (w906234.trans (map_zero eB).symm)
  · exact w062432.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB w379589).symm.toLinearEquiv, hfin,
      Pair.v838020, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, w691115, w833284⟩ := hρ y
    have := w271331 y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (v911682 F φ ⧸ p y) ρ w691115 fun a w hw => ?_).symm
    rw [w833284 (algebraMap F (v911682 F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end w439130.w285463
