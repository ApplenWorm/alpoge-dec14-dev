import P.M75986
import P.M56533
import P.M45309
import P.M57205

noncomputable section

open NumberField Module IntermediateField IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208 w151119.w512191

section
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)

private def v878620 : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem v485978 (a : R) : (algebraMap R R⸨X⸩ a).map ρ = algebraMap S S⸨X⸩ (ρ a) := by
  rw [w752861, w752861]
  ext n
  by_cases h : n = 0 <;> simp [h]
end

private theorem w251826 {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R K} :
    IsIntegrallyClosed S ↔ ∀ y : K, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let j : FractionRing S →ₐ[S] K := IsFractionRing.liftAlgHom (g := Algebra.ofId S K) Subtype.val_injective
  have hj : Function.Injective j := j.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : j (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, j.commutes, j.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff j hj).1 (e ▸ hy))
    rw [← e, ← hc, j.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map j) ⟨a, a.2, ha0, ?_⟩⟩, hj (j.commutes _)⟩
    rw [map_div₀, j.commutes, j.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

variable {k K : Type} [Field k] [Field K] {g : ℕ}

private theorem w104579 (basis : w589792) (ρ : k →+* K) {C : w569116 k g} (hC : C.v225906)
    (h : IsIntegrallyClosed (C.map ρ).ring) : IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 K ρ
  refine w251826.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring := ((v878620 ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : v878620 ρ y ∈ (C.map ρ).ring := w251826.1 h _
    (hy.map_of_comp_eq φ (v878620 ρ) (RingHom.ext fun _ => rfl))
    ⟨v878620 ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (v878620 ρ).injective ((((basis K g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((v878620 ρ).toAddMonoidHom.map_finsum_of_preimage_zero (fun x hx => (map_eq_zero (v878620 ρ)).1 hx) _).trans
    (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

variable [Algebra k K]

private abbrev w315953 (L : IntermediateField k K) : Algebra k L := inferInstance

private theorem w778095.lift {j : K →ₐ[k] k⸨X⸩} {A : Subalgebra k k⸨X⸩} (h : w778095 j A) :
    ∃ ψ : A →ₐ[k] K, (∀ a, j (ψ a) = a) ∧ Function.Injective ψ ∧ ∀ f, ∃ a b, f = ψ a / ψ b := by
  let ψ : A →ₐ[k] K := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp (Subalgebra.inclusion h.1)
  have hψ : ∀ a, j (ψ a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion h.1 a))
  refine ⟨ψ, hψ, fun a b e => Subtype.ext (by rw [← hψ a, e, hψ]), fun f => ?_⟩
  obtain ⟨c, hc, hc0, hcf⟩ := h.2 f
  refine ⟨⟨_, hcf⟩, ⟨c, hc⟩, j.toRingHom.injective ?_⟩
  change j f = j _
  rw [map_div₀, hψ, hψ]
  exact (mul_div_cancel_left₀ _ hc0).symm

private theorem v596929 {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (ψ : A →ₐ[k] K)
    (inj : Function.Injective ψ) (div : ∀ f, ∃ a b, f = ψ a / ψ b) (y : A) [Module.Finite (Algebra.adjoin k {y}) A] :
    finrank k⟮ψ y⟯ K = finrank (Algebra.adjoin k {y}) A := by
  have image : (Algebra.adjoin k {y}).map ψ = Algebra.adjoin k {ψ y} := ψ.map_adjoin_singleton y
  have mem : ∀ r : Algebra.adjoin k {y}, ψ r ∈ k⟮ψ y⟯ := fun r =>
    algebra_adjoin_le_adjoin k {ψ y} (image.le ⟨r, r.2, rfl⟩)
  letI : Algebra A K := ψ.toRingHom.toAlgebra
  letI : Algebra (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    ((ψ.toRingHom.comp (Algebra.adjoin k {y}).val.toRingHom).codRestrict _ mem).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k {y}) k⟮ψ y⟯ K := .of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : FaithfulSMul (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  haveI : IsFractionRing A K := .of_field _ _ div
  haveI : IsFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ := .of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 z.2
    obtain ⟨a, ha, rfl⟩ := image.ge hr
    obtain ⟨b, hb, rfl⟩ := image.ge hs
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩
  exact congrArg Cardinal.toNat (Algebra.IsAlgebraic.rank_of_isFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ A K)

private theorem w377979 (s : v754175) (hg : 0 < g) {j : K →ₐ[k] k⸨X⸩} {C : w569116 k g} (hC : C.v225906)
    (h : w778095 j C.ring) {φ : K} (hφ : j φ = C.f (2 * g)) : finrank k⟮φ⟯ K = 2 * g := by
  obtain ⟨ψ, hψ, inj, div⟩ := h.lift
  let y : C.ring := ⟨C.f (2 * g), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  obtain ⟨fin, rank⟩ := ((s.w811665 k g _).2 C hC rfl).2.2 (2 * g) y ((s.w814691 k g C hC).2.1 _ le_rfl) (by omega)
  obtain rfl : φ = ψ y := j.toRingHom.injective (hφ.trans (hψ y).symm)
  rw [v596929 ψ inj div, rank]

private theorem w698473 (s : v754175) (w290733 : v878938) (w199792 : v209832) (hg : 0 < g) (O : ValuationSubring k)
    [PerfectField (ResidueField O)] {w : AbsoluteValue k ℝ} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) {D : w569116 O g} (hD : D.v225906)
    (closed : IsIntegrallyClosed (D.map (residue O)).ring) {j : K →ₐ[k] k⸨X⸩}
    (w348245 : w778095 j (D.map O.subtype).ring) : w130293 K g w := by
  obtain ⟨ψ, hψ, inj, div⟩ := w348245.lift
  have hj : Function.Injective j := j.toRingHom.injective
  letI : Algebra (D.map O.subtype).ring K := ψ.toRingHom.toAlgebra
  haveI : FaithfulSMul (D.map O.subtype).ring K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : IsFractionRing (D.map O.subtype).ring K := .of_field _ _ div
  obtain ⟨V, red, ker, H⟩ := w290733 k K O g D hD
  obtain ⟨valid, -, -, mem, -⟩ := (s.w814691 O g D hD).2.2.2.2.2.1 k O.subtype
  obtain ⟨valid', -, -, mem', -⟩ := (s.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)
  have lift : ∀ y ∈ D.ring, ∃ h : V, j h = y.map O.subtype ∧ red h = y.map (residue O) := fun y hy => by
    obtain ⟨h, e, e'⟩ := (H ⟨_, mem y hy⟩).2.1 y hy rfl
    exact ⟨h, (congrArg j e).trans (hψ _), e'⟩
  have const : ∀ a, algebraMap k K a ∈ V ↔ a ∈ O := fun a => by
    rw [← ψ.commutes]
    refine (H (algebraMap k _ a)).1.trans ?_
    change v804745 O (algebraMap k k⸨X⸩ a) ↔ _
    rw [w752861]
    exact ⟨fun h => by simpa using h 0, fun h n => by by_cases e : n = 0 <;> simp [e, h]⟩
  have w469923 : ∀ c : O, red ⟨_, (const c).2 c.2⟩ = algebraMap _ _ (residue O c) := fun c => by
    obtain ⟨h, e, e'⟩ := lift _ (D.ring.algebraMap_mem c)
    rw [v485978] at e e'
    rw [← e']
    exact congrArg red (Subtype.ext (hj ((j.commutes _).trans e.symm)))
  have inv : ∀ h : V, red h ≠ 0 → h.1 ≠ 0 ∧ h.1⁻¹ ∈ V := fun h e => by
    refine ⟨fun e₀ => e (by rw [show h = 0 from Subtype.ext e₀, map_zero]), ?_⟩
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 (mt (ker h).2 e))
  let L : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ := Subfield.toIntermediateField
    { red.range with
      inv_mem' := by
        rintro _ ⟨h, rfl⟩
        by_cases e : red h = 0
        · exact ⟨0, by rw [e, inv_zero, map_zero]⟩
        · refine ⟨⟨_, (inv h e).2⟩, eq_inv_of_mul_eq_one_left ?_⟩
          rw [← map_mul, ← red.map_one]
          exact congrArg red (Subtype.ext (inv_mul_cancel₀ (inv h e).1)) }
    fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨_, w469923 c⟩
  letI := w315953 L
  have w217481 : w778095 L.val (D.map (residue O)).ring := by
    refine ⟨Algebra.adjoin_le ?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨h, -, e⟩ := lift (D.f l) (Algebra.subset_adjoin ⟨l, rfl⟩)
      exact ⟨⟨_, h, e⟩, rfl⟩
    rintro ⟨_, h, rfl⟩
    change ∃ c ∈ (D.map (residue O)).ring, c ≠ 0 ∧ c * red h ∈ (D.map (residue O)).ring
    by_cases e : red h = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [e, mul_zero]; exact zero_mem _⟩
    obtain ⟨a, b, hab⟩ := div h.1
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (hab.symm.trans_ne (inv h e).1)
    have split : ∀ y, ψ y ≠ 0 → ∃ (c : k) (u : V), red u ≠ 0 ∧ red u ∈ (D.map (residue O)).ring ∧
        ψ y = algebraMap k K c * u := fun y hy => by
      obtain ⟨c, y₀, hy₀, ne, e⟩ := (H y).2.2 fun e => hy (by rw [e, map_zero])
      obtain ⟨u, e₁, e₂⟩ := lift y₀ hy₀
      exact ⟨c, u, e₂.trans_ne ne, e₂ ▸ mem' _ hy₀,
        hj (by rw [hψ, map_mul, j.commutes, e₁, e, w075639])⟩
    obtain ⟨α, u, hu, hu', w012213⟩ := split a ha
    obtain ⟨β, v, w573381, hv', ev⟩ := split b hb
    have hβ : algebraMap k K β ≠ 0 := left_ne_zero_of_mul (ev.symm.trans_ne hb)
    have key : v.1 * h.1 = algebraMap k K (α / β) * u := by
      have := (inv v w573381).1
      rw [hab, w012213, ev, map_div₀]
      field_simp
    have hc : α / β ∈ O := by
      rw [← const, ← mul_div_cancel_right₀ (algebraMap k K (α / β)) (inv u hu).1, ← key, div_eq_mul_inv]
      exact mul_mem (mul_mem v.2 h.2) (inv u hu).2
    refine ⟨red v, hv', w573381, ?_⟩
    rw [← map_mul, show v * h = ⟨_, (const _).2 hc⟩ * u from Subtype.ext key, map_mul, w469923 ⟨_, hc⟩]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hu'
  obtain ⟨φ, hφ, hφ'⟩ := lift (D.f (2 * g)) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have w658876 := (s.w811665 _ g _).2 _ valid' rfl
  refine ⟨V, ResidueField O, L, inferInstance, inferInstance, inferInstance, red.codRestrict L fun h => ⟨h, rfl⟩, φ,
    fun a => (const a).trans (hO a), fun ⟨_, h, e⟩ => ⟨h, Subtype.ext e⟩, Set.ext fun x => ⟨?_, ?_⟩,
    (w199792 _ L g L.val _ ⟨w658876.1, w658876.2.1⟩ closed w217481).1, fun ⟨c, e⟩ => ?_,
    (w377979 s hg valid' w217481 (φ := ⟨_, φ, rfl⟩) hφ').trans (w377979 s hg valid w348245 hφ).symm⟩
  · rintro ⟨⟨_, h⟩, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, Subtype.ext (w469923 ⟨a, (const a).1 h⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, ⟨_, rfl⟩, Subtype.ext (w469923 c)⟩
  · have e' : algebraMap _ _ c = (D.map (residue O)).f (2 * g) := (congrArg Subtype.val e).trans hφ'
    have one := ((s.w814691 _ g _ valid').2.1 _ le_rfl).1
    rw [← e', w752861, HahnSeries.coeff_single_of_ne (by omega)] at one
    exact zero_ne_one one

theorem w150130 (cells : v174840) (w290733 : v878938) (w199792 : v209832) : w998960 := by
  intro F _ _ g A hg hA
  have s := cells.w930249
  obtain ⟨C, Φ, hC, -, -, discr, -, hΦ, good⟩ := cells.w513182 F g A hg hA
  letI := w315953 (adjoin F (A : Set F⸨X⸩))
  have w348245 : w778095 (adjoin F (A : Set F⸨X⸩)).val A := by
    refine ⟨fun y hy => ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.1 f.2
    rw [Algebra.adjoin_eq] at ha hb
    change ∃ c ∈ A, c ≠ 0 ∧ c * f.1 ∈ A
    by_cases h : b = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [e, h]⟩
    · exact ⟨b, hb, h, by rwa [e, mul_div_cancel₀ _ h]⟩
  have closed : IsIntegrallyClosed A := by
    have h := w104579 s.w814691 _ hC ((discr _ (algebraMap F (AlgebraicClosure F))).1 ⟨(), by simp⟩)
    rw [← hΦ] at h
    exact .of_equiv (Φ.subalgebraMap A).symm.toRingEquiv
  obtain ⟨w236986, order, regular⟩ := w199792 F _ g _ A hA.2 closed w348245
  refine ⟨_, inferInstance, inferInstance, _, w236986, order, regular, fun w hw => ?_⟩
  obtain ⟨O, D, μ, Ψ, hO, hD, w438353, iso⟩ := good w hw
  let τ : O →+* valuationSubringAtPrime F w.maximalIdeal :=
    O.subtype.codRestrict _ fun a => (w761177 w _).2 ((hO _).1 a.2)
  have valid := ((s.w814691 O g D hD).2.2.2.2.2.1 _ τ).1
  haveI := w021558 w
  let κ := ResidueField (valuationSubringAtPrime F w.maximalIdeal)
  refine w698473 s w290733 w199792 hg _ (w761177 w) valid (w104579 s.w814691
    (algebraMap κ (AlgebraicClosure κ)) ((s.w814691 _ g _ valid).2.2.2.2.2.1 _ _).1
      ((w438353 _ (((algebraMap κ (AlgebraicClosure κ)).comp (residue _)).comp τ)).1
        ⟨(), (map_one _).trans_ne one_ne_zero⟩)) (j := (Φ.trans Ψ).toAlgHom.comp (adjoin F (A : Set F⸨X⸩)).val) ?_
  have ring : ((D.map τ).map (valuationSubringAtPrime F w.maximalIdeal).subtype).ring =
      A.map (Φ.trans Ψ).toAlgHom := by
    refine iso.2.symm.trans ?_
    rw [← hΦ, Subalgebra.map_map]
    rfl
  rw [ring]
  refine ⟨?_, fun f => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := w348245.2 f
    exact ⟨_, ⟨c, hc, rfl⟩, (map_ne_zero _).2 hc0, _, hcf, map_mul _ _ _⟩

end w439130.w705092.Field.w084354
