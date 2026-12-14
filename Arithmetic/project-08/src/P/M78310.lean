import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w887033

open IsLocalRing Polynomial IntermediateField

variable {M : v827334} (Γ : w233111 M)

theorem w086245 (hC : w358198) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.w069986).1 f

theorem w429503 (hC : w358198) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← w086245 Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.v760515 Γ.L).injective,
    residue_eq_zero_iff]

theorem w732643 (hC : w358198) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (w429503 Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have w713276 : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ w713276, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section w289150

variable {C : Subalgebra M.O M.K} (w634210 : (C : Set M.K) ⊆ Γ.V)

def v926054 : C →+* Γ.V where
  toFun c := ⟨c.1, w634210 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def v113605 : Ideal C := (maximalIdeal Γ.V).comap (v926054 Γ w634210)

instance : (v113605 Γ w634210).IsPrime := Ideal.comap_isPrime _ _

theorem w482531 (c : C) : c ∈ v113605 Γ w634210 ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (v926054 Γ w634210 c)

theorem w134370 (hC : w358198) (c : C) :
    Γ.ρ (v926054 Γ w634210 c) = 0 ↔ c ∈ v113605 Γ w634210 := by
  rw [w086245 Γ hC, w482531]
  rfl

theorem w662996 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (v926054 Γ w634210 (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (v926054 Γ w634210)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem w888653 (hC : w358198) (s : (v113605 Γ w634210).primeCompl) :
    IsUnit ((Γ.ρ.comp (v926054 Γ w634210)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((w134370 Γ w634210 hC s).1 h)

def v040221 (hC : w358198) : Localization.AtPrime (v113605 Γ w634210) →+* Γ.L :=
  IsLocalization.lift (M := (v113605 Γ w634210).primeCompl) (w888653 Γ w634210 hC)

theorem w917254 (hC : w358198) (c : C) (s : (v113605 Γ w634210).primeCompl) :
    Γ.ρ (v926054 Γ w634210 c) =
      Γ.ρ (v926054 Γ w634210 s) * v040221 Γ w634210 hC (IsLocalization.mk' _ c s) := by
  unfold v040221
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (v113605 Γ w634210))
    (w888653 Γ w634210 hC) c _ s).1 rfl

theorem w208077 (hC : w358198) : IsLocalHom (v040221 Γ w634210 hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (v113605 Γ w634210).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := w917254 Γ w634210 hC c s
  rw [(w134370 Γ w634210 hC c).2 hc] at h
  have hs : Γ.ρ (v926054 Γ w634210 s) ≠ 0 := fun h0 => s.2 ((w134370 Γ w634210 hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def v163401 (hC : w358198) : (v113605 Γ w634210).ResidueField →+* Γ.L :=
  haveI := w208077 Γ w634210 hC
  IsLocalRing.ResidueField.lift (v040221 Γ w634210 hC)

theorem w894461 (hC : w358198) (x : Localization.AtPrime (v113605 Γ w634210)) :
    v163401 Γ w634210 hC (residue _ x) = v040221 Γ w634210 hC x := by
  have := w208077 Γ w634210 hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem w318696 (hC : w358198)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (v163401 Γ w634210 hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.w069986 y
  obtain ⟨s, hs, w573381, w827350⟩ := hloc f.1 f.2
  have w217862 : (⟨s, hs⟩ : C) ∈ (v113605 Γ w634210).primeCompl := by
    show ¬ _ ∈ v113605 Γ w634210
    rw [w482531]
    simp [w573381]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, w827350⟩ : C) ⟨⟨s, hs⟩, w217862⟩), ?_⟩
  rw [w894461]
  have h := w917254 Γ w634210 hC ⟨s * f.1, w827350⟩ ⟨⟨s, hs⟩, w217862⟩
  have h2 : v926054 Γ w634210 ⟨s * f.1, w827350⟩ = v926054 Γ w634210 ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (v926054 Γ w634210 ⟨s, hs⟩) ≠ 0 := fun h0 => w217862 ((w134370 Γ w634210 hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end w289150


section Finite

variable {C : Subalgebra M.O M.K} (w634210 : (C : Set M.K) ⊆ Γ.V)

theorem w766191 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (v926054 Γ w634210 (aeval (⟨w, hw⟩ : C) g)) ∈ M.v760515⟮Γ.ρ z⟯ := by
  rw [w662996 Γ w634210 hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.v760515 _ (aeval_mem_adjoin_singleton M.v760515 _)

set_option maxHeartbeats 800000 in
include w634210 in
theorem v327114 (hC : w358198) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.v760515⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := v113605 Γ w634210
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have w920755 : ∀ g : M.O[X], v163401 Γ w634210 hC (algebraMap M.O[X] q.ResidueField g) ∈ M.v760515⟮Γ.ρ z⟯ := by
    intro g
    change v163401 Γ w634210 hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [w894461]
    unfold v040221
    rw [IsLocalization.lift_eq]
    exact w766191 Γ w634210 hw z hz g
  have hg' : ∀ g : M.O[X], v163401 Γ w634210 hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.v760515⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact w920755 g
  have hbase : ∀ a : p'.ResidueField,
      v163401 Γ w634210 hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.v760515⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (v163401 Γ w634210 hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := w318696 Γ w634210 hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : v163401 Γ w634210 hC (a • x) =
        v163401 Γ w634210 hC (algebraMap p'.ResidueField q.ResidueField a) * v163401 Γ w634210 hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.v760515⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (w634210 : (C : Set M.K) ⊆ Γ.V)

include w634210 in
theorem v120212 (hC : w358198) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.v760515 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← w482531 Γ w634210, ← w134370 Γ w634210 hC, w662996 Γ w634210 hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include w634210 in
theorem w480494 (hC : w358198) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.v760515 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (v113605 Γ w634210)) =
      Ideal.span {algebraMap C (Localization.AtPrime (v113605 Γ w634210)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := v113605 Γ w634210
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← v120212 Γ w634210 hC hw z hz ht hπ g, ← w482531 Γ w634210]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (w634210 : (C : Set M.K) ⊆ Γ.V)

theorem w877633 (s : (v113605 Γ w634210).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (w634210 (s : C).2))
    (not_lt.1 fun h => s.2 ((w482531 Γ w634210 _).2 h))

theorem w367464 (s : (v113605 Γ w634210).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := w877633 Γ w634210 s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def v602423 : Localization.AtPrime (v113605 Γ w634210) →+* M.K :=
  IsLocalization.lift (M := (v113605 Γ w634210).primeCompl) (w367464 Γ w634210)

theorem w823649 (c : C) (s : (v113605 Γ w634210).primeCompl) :
    v602423 Γ w634210 (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold v602423
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (v113605 Γ w634210))
    (w367464 Γ w634210) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem w305125 (c : C) : v602423 Γ w634210 (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem w231805 (x : Localization.AtPrime (v113605 Γ w634210)) : Γ.V.valuation (v602423 Γ w634210 x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (v113605 Γ w634210).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (w823649 Γ w634210 c s)
  rw [map_mul, w877633, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (w634210 c.2)

theorem w407274 (x : Localization.AtPrime (v113605 Γ w634210)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (v602423 Γ w634210 x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (v113605 Γ w634210).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (w823649 Γ w634210 c s)
  rw [map_mul, w877633, mul_one] at h
  rw [h]
  exact (w482531 Γ w634210 c).1 (not_not.1 hx)

theorem w318430 [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (v113605 Γ w634210))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, v602423 Γ w634210 x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have w055743 : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (v113605 Γ w634210)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (v602423 Γ w634210) hc
    rw [map_mul, w305125, w305125] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact w055743 (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : v602423 Γ w634210 c ≠ 0 := by
      rintro h
      exact w055743 (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (v113605 Γ w634210))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := w407274 Γ w634210 c hu
      have w728137 : (algebraMap C M.K a / algebraMap C M.K b) * v602423 Γ w634210 c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation w728137
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (v602423 Γ w634210) hc
    rw [map_mul, w305125, w305125] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem w723812 {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem v075138 (hC : w358198) (w226095 : w617566) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.w961102) (w093242 : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.v760515 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.w667821 c hc
  have w298583 : IsNoetherianRing c.1 := (w226095 M.O M.K c.1 c.2 (M.atlas.w667821 c hc)).1
  let D := Localization.AtPrime (v113605 Γ w093242)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (v113605 Γ w093242).primeCompl D w298583
  have hmax := w480494 Γ w093242 hC hw het z hz ht hπ
  have w846707 : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (v113605 Γ w093242))
      (h.trans (map_zero _).symm)
    exact w723812 hπ.ne_zero (congrArg Subtype.val h')
  have w581550 : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact w846707
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D w581550).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := w318430 Γ w093242 (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (v113605 Γ w093242).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, w877633 Γ w093242 s, ?_⟩
    dsimp only
    rw [mul_comm, w823649]
    exact c'.2
  · let ψ : D →+* Γ.V := (v602423 Γ w093242).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (w231805 Γ w093242 x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : v602423 Γ w093242 x * v602423 Γ w093242 ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (w231805 Γ w093242 _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨v602423 Γ w093242 y, (Γ.V.valuation_le_one_iff _).1 (w231805 Γ w093242 y), ?_⟩
    rw [map_mul, w305125, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem v210651 (z y : Γ.V) (ht : Transcendental M.v760515 (Γ.ρ z))
    (h1 : FiniteDimensional M.v760515⟮Γ.ρ y⟯ Γ.L) : Transcendental M.v760515 (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.v760515 M.v760515⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.v760515 Γ.L := Module.Finite.trans M.v760515⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end w887033

theorem w887033 : w045873 := by
  intro w226095 _ hC M Γ
  obtain ⟨c, hc, w093242, z, hz, ht⟩ := Γ.w630204
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, w298583, hmax⟩ := w887033.v075138 Γ hC w226095 hc w093242 z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.w667821 c hc
  have w422071 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (w887033.w429503 Γ hC π).2 w422071
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have w845218 : ϖ ≠ 0 := fun h => w887033.w723812 hπ.ne_zero (congrArg Subtype.val h)
  have w455733 : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have w144299 : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, w455733, Ideal.span_singleton_eq_bot]
    exact w845218
  have w257657 : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V w144299).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 w455733
  have w462571 : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨w257657, ⟨Γ.ρ z, ht, w887033.v327114 Γ w093242 hC hw het hloc z hz⟩, fun f => ?_,
    w887033.w732643 Γ hC, fun c' hc' w786716 => ?_⟩
  · by_cases w029106 : f = 0
    · exact ⟨0, by simp [w029106]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := w462571 ⟨f, h⟩ fun h0 => w029106 (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := w462571 ⟨f⁻¹, h⟩ fun h0 => w029106 (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', w844652⟩ := M.atlas.w667821 c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc w786716 w093242
    have w503237 : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, w038255, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, w582563⟩ := hsep _ htf
      obtain ⟨s2, w344415, w291978, w390642⟩ := hsep _ w038255
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 w390642, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, w291978, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem w344415 w582563
    refine ⟨w503237, fun y hy => ?_⟩
    exact w887033.v210651 Γ z y ht (w887033.v327114 Γ w786716 hC hw' w844652 w503237 y hy)

end w439130.w285463
