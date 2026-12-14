import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w709669

open Polynomial

theorem w191399 {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ v911682 R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, w000881⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact w000881
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem w772659 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ v911682 R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem v120212 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem v093008 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem w863021 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem w857460 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end w709669

open w709669 in
theorem w709669 : w623870 := by
  intro hB w886503 w825365 w736285 hV w121071 w282145 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, w513829, hfin, hunr⟩ := hW
  obtain ⟨w028350, hoff, w472461⟩ := hfoc
  have w709167 := hB.words' F P.C
  have hgen : w782387 F P.C.field P.C.w236986 := w709167.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have w018247 : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at w472461; exact lt_irrefl _ w472461
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨w592256, -, w986551⟩ := w886503 F P.C.field P.C.w236986 j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.w113344 (↥O) P.C.field φ w018247
  have w099518 := w825365 F P.C.field P.C.w236986 w O j hO hgen ht V φ w028350
  obtain ⟨hpr, w387345⟩ := hB.w387956 (↥O) P.C.field φ G w018247
  have w032796 := hpr fun ψ h => (w099518 ψ h).2
  have w627014 := w387345 fun ψ h => (w099518 ψ h).1
  obtain ⟨i, hpb, hgi⟩ := w121071 F P.C O φ G w592256
  obtain ⟨w416479, -, w269974, s, hs⟩ :=
    w736285 F P.C.field P.C.w236986 w O j hO hgen ht V φ ⟨w028350, hoff, w472461⟩
  obtain ⟨w330382, e, he⟩ := hB.w878208 F P.C
  have w179694 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = w461946 y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have w890153 : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => v093008 _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (v911682 O (φ : P.C.field) ⧸ J) := by
    have w796801 : Submodule.torsion O (v911682 O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, w513829]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [w513829] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [w179694 y Q hy] at h ⊢
      have h2 : ((a • b : v911682 O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (v911682 O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr w796801
    have : Module.Free O (v911682 O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (v911682 O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : v911682 O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [w857460 j w018247]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, w512847⟩ := hGE O P.C.field φ G J s w018247 hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, w627014, w032796, hpb, hz, hzt, ?_⟩
  set K := P.C.field with w423438
  have hx : ∀ f, f ∈ (e P.x.v903378).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.v903378).1]; exact Iff.rfl)).symm
  have w970075 : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have w947525 := hB.w160900 F K P.C.w236986 j hgen ht
  have w964064 : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.v903378 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact w947525.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have w162481 : ∀ y : P.C.X, y ≠ P.x.v903378 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (w964064 y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [w512847]
  have hgp := w282145 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, w271607, hyp⟩ | ⟨p, w217862, hyp⟩)
    · right
      obtain ⟨w514009, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (v911682 O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := w863021 _ _
          (fun f hf => w191399 _ (w970075 y') (w162481 y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ w271607
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [w513829]
        rintro Q ⟨y', hy', hQ⟩
        rw [w179694 y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.v903378 := fun h => P.off (h ▸ hy')
      have hφ' := w162481 y' hne'
      have hfd := (hB.w572472 F K w330382).1 φ w592256
      obtain ⟨-, w375812, hden, -, -⟩ := hB.closure F K φ w592256 hfd
      have w327622 : IsDedekindDomain (v911682 F (φ : K)).toSubring := w375812
      have w257526 : IsFractionRing (v911682 F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have w970366 : c ∈ v911682 F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, w970366⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have w794129 := (hB.w380585 K (v911682 F (φ : K)).toSubring w327622 w257526).2.2
      have w456188 : ((v911682 F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => w191399 _ (e y).2 w514009 hf
      have w442545 : ((v911682 F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => w191399 _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, w038255, htf⟩ := (w794129 (e y).1 w456188).1 f hf
        obtain ⟨a, ha0, hat⟩ := w269974 t htA
        have w485610 : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [w890153, map_mul, hvc y _ w485610, one_mul, w038255] at h3
          exact lt_irrefl _ h3
        rw [w890153, map_mul, hvc y' _ w485610, one_mul] at hnot
        have w846707 : t ≠ 0 := by rintro rfl; simp at w038255
        have w092233 : t ∈ (e y').1 := w442545 htA
        have w833424 : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr w092233) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, w833424, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact w442545 htf
      have w720624 : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have w339715 : (e y).1 ≠ ⊤ := fun h => w720624 (top_le_iff.mp (h ▸ hle))
      have w734129 := ((w794129 (e y).1 w456188).2 w339715).2
      have w012486 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact w720624 (w734129.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext w012486)]
      exact hy'
    · left
      obtain ⟨w514009, hpW⟩ := (hgp.2 p).mp hyp
      by_contra w713276
      have hb : (φ : K)⁻¹ ∈ v911682 O (φ : K)⁻¹ := w772659 _
      have h1 := (hpW ⟨_, hb⟩).mp (w217862 (hs0 ⟨_, hb⟩ rfl))
      rw [v120212 _ (inv_ne_zero w018247), inv_inv] at h1
      exact h1 (w162481 y w713276)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.v903378).1 := by
        rw [hx, w857460 j w018247]; omega
      obtain ⟨p, hp⟩ := w863021 _ _ (fun f hf => w191399 _ (w970075 _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases w055743 : (b : K) = 0
      · rw [w055743, map_zero]; exact zero_lt_one
      rw [v120212 _ w055743, hx, w857460 j w055743, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have w246939 : j b ≠ 0 := (map_ne_zero j).mpr w055743
        apply w246939
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have w713276 : y ≠ P.x.v903378 := fun h => P.off (h ▸ hy)
      have w514009 := w162481 y w713276
      obtain ⟨p, hp⟩ := w863021 _ _ (fun f hf => w191399 _ (w970075 y) w514009 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨w514009, hp⟩⟩
      intro f hf
      rw [hp]
      exact (w513829 f).mp hf _ ⟨y, hy, (he y).1⟩


end w439130.w285463
