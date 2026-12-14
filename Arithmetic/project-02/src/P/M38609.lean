import P.M58392

noncomputable section

namespace w439130.w285463

open w705092


namespace w019917
open w705092.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w233286 (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem w724181 {g₁ g₂ : ℕ} (h₁ : w782387 F K g₁) (h₂ : w782387 F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem w458831 {g : ℕ} (hK : w782387 F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [w233286] at hu
  exact lt_irrefl _ hu

theorem w814644 [PerfectField F] (hO : w654132) (hS : w508443)
    (hK : v510282 F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : w096939 j f) : f ∈ v911682 F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (v911682 F u).toSubring hcov.1.w535623 hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have w257393 : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W w257393 ⟨u, (hW W w257393).1 hW', hu⟩

theorem w370779 [PerfectField F] (b : w625153) (w406982 : w478951) (w653367 : w199692 F K)
    {g : ℕ} (hg : w782387 F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : w782387 F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] w801563 j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := w458831 hg j ho
  obtain ⟨h0, w005232⟩ := (w406982 F K).1 u ht hu
  have hoff : w096939 j u := (((w406982 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : w801563 j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have w107972 : ∀ p, ((aeval a p : w801563 j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] w801563 j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [w107972, w107972] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] w801563 j) := by
    have hle : w801563 j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        w005232 ▸ w814644 b.w380585 b.w238180 w653367.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((w107972 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => w107972 p⟩

end

theorem w780261 {F : Type} [Field F] [PerfectField F] (w755951 : w405187) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : w877088 P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] w801563 j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, w593040 y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.v838020 := by
  obtain ⟨-, I, hI, hI0, w062432, w795580⟩ := w755951 F P j hj
  have w477261 : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have w428092 : I = (Ideal.span {f}).map e := by
    rw [w477261, Ideal.map_comap_of_surjective _ e.surjective]
  have w029106 : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [w428092, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have w513829 : (Ideal.span {f}).IsRadical := w477261 ▸ w062432.comap e
  have w924458 : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (w513829 (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero w029106).mp w924458), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← w795580]
  exact (Ideal.quotientEquivAlg _ I e w428092).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def v259120 (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem v552758 (F : Type) [Field F] : v259120 F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem w387281 (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem w042899 {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (w387281 F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end w019917

theorem w019917 : w946209 := by
  intro b w406982 _ w755951 w982678 F _ _
  refine ⟨fun P => ?_, fun f hfm w596599 => ?_⟩
  · obtain ⟨w653367, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.w532696 F P.C).1 P.x
    have key : ∀ u f, P.w990958 u f →
        w782387 F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.v838020 := by
      rintro u f ⟨hu, w960908, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => w960908 ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := w019917.w370779 b w406982 w653367 hgen j hj.1 hu ho
      exact ⟨h0, w019917.w780261 w755951 P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => w019917.w724181 hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (w406982 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := w019917.w370779 b w406982 w653367 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := w755951 F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have w632629 : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have w564648 : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => w632629 (by rw [← w564648, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, w564648, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have w178899 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (w406982 F (RatFunc F)).1 RatFunc.X w178899 RatFunc.adjoin_X
    have w575753 : w199692 F (RatFunc F) := (((b.w290286 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.w227583 F (RatFunc F) w575753
    obtain ⟨w653367, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (w019917.v259120 F).comp e.toAlgHom
    have w606438 : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, w019917.v552758]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [w606438]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.w532696 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with w428303
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have w866748 : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul w866748 (by rw [w606438]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, w606438, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := w019917.w042899 e
    obtain ⟨-, ψ, hψ⟩ := w019917.w370779 b w406982 w653367 hgen j hj1 hu ho
    let I : Ideal (w801563 j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (w596599.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := w982678 F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end w439130.w285463
