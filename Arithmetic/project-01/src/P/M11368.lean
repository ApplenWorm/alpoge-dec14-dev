import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w648632
open IntermediateField Set MvPolynomial Filter

theorem w664113 (F : Type) {I : Type} [Field F] (𝒰 : Ultrafilter I) : ∃ (M : Type) (_ : Field M) (_ : Algebra F M)
    (π : (I → F) →ₐ[F] M), ∀ f, π f = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), f i = 0 := by
  let a : Algebra F (Germ (𝒰 : Filter I) F) :=
    ((Germ.coeRingHom (𝒰 : Filter I)).comp (algebraMap F (I → F))).toAlgebra
  exact ⟨Germ (𝒰 : Filter I) F, inferInstance, a, ⟨Germ.coeRingHom _, fun _ => rfl⟩, fun f => Germ.coe_eq⟩

theorem lift {F A B C : Type} [Field F] [CommRing A] [CommRing B] [CommRing C] [Algebra F A] [Algebra F B] [Algebra F C]
    (a : A →ₐ[F] B) (g : A →ₐ[F] C) (h : ∀ P, a P = 0 → g P = 0) :
    ∃ g' : a.range →ₐ[F] C, ∀ P, g' (a.rangeRestrict P) = g P :=
  ⟨AlgHom.liftOfSurjective a.rangeRestrict a.rangeRestrict_surjective g fun P hP => h P (congrArg Subtype.val hP),
    fun _ => AlgHom.liftOfSurjective_apply _ _ _ _ _⟩

theorem v602423 {F L M ν : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M] (ξ : ν → L)
    (top : adjoin F (range ξ) = ⊤) (y : ν → M) (h : ∀ P : MvPolynomial ν F, aeval ξ P = 0 ↔ aeval y P = 0) :
    ∃ φ : L →ₐ[F] M, ∀ i, φ (ξ i) = y i := by
  obtain ⟨g, hg⟩ := lift (aeval ξ : MvPolynomial ν F →ₐ[F] L) (aeval y) fun P => (h P).1
  have inj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun z hz => by
    obtain ⟨P, rfl⟩ := (aeval ξ : MvPolynomial ν F →ₐ[F] L).rangeRestrict_surjective z
    exact Subtype.ext ((h P).2 ((hg P).symm.trans hz))
  have : IsFractionRing (aeval ξ : MvPolynomial ν F →ₐ[F] L).range L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff F ξ z).1 (top.ge mem_top)
    exact ⟨AlgHom.rangeRestrict _ r, AlgHom.rangeRestrict _ s, e⟩
  refine ⟨IsFractionRing.liftAlgHom inj, fun i => ?_⟩
  have e : ξ i = algebraMap _ L ((aeval ξ : MvPolynomial ν F →ₐ[F] L).rangeRestrict (X i)) := (aeval_X ξ i).symm
  rw [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (hg _).trans (aeval_X y i)

theorem all {F L M ν : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M] (ξ : ν → L)
    (top : adjoin F (range ξ) = ⊤) (φ : L →ₐ[F] M) (E : IntermediateField F M) (h : ∀ i, φ (ξ i) ∈ E) (a : L) : φ a ∈ E := by
  have le : (adjoin F (range ξ)).map φ ≤ E := by
    rw [adjoin_map, ← range_comp]
    exact adjoin_le_iff.2 (range_subset_iff.2 h)
  exact le ⟨a, top.ge mem_top, rfl⟩

theorem ev {F I σ : Type} [Field F] (f : σ → I → F) (P : MvPolynomial σ F) (i : I) :
    (aeval f P : I → F) i = aeval (fun s => f s i) P :=
  comp_aeval_apply f (Pi.evalAlgHom F (fun _ => F) i) P

section
variable (Ω : Type) {F M I R : Type} [Field Ω] [Field F] [Field M] [Field R] [Algebra Ω F] [Algebra F M] [Algebra Ω M]
  [IsScalarTower Ω F M] [Algebra Ω R] {𝒰 : Ultrafilter I} (π : (I → F) →ₐ[F] M)

def w687699 : (I → Ω) →ₐ[Ω] M := (π.restrictScalars Ω).comp ((Algebra.ofId Ω F).compLeft I)

theorem w594986 (f : I → Ω) : w687699 Ω π f = π fun i => algebraMap Ω F (f i) := rfl

variable {Ω π} (hπ : ∀ f, π f = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), f i = 0)
include hπ

theorem w973001 (f : I → Ω) : w687699 Ω π f = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), f i = 0 := by
  rw [w594986, hπ]
  simp only [map_eq_zero]

theorem w356003 (x : M) (h : x ∈ (w687699 Ω π).range) : x⁻¹ ∈ (w687699 Ω π).range := by
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 h
  by_cases z : w687699 Ω π f = 0
  · rw [z, inv_zero]
    exact zero_mem _
  · refine (AlgHom.mem_range _).2 ⟨f⁻¹, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← sub_eq_zero, ← map_mul, ← map_one (w687699 Ω π), ← map_sub, w973001 hπ]
    refine (Ultrafilter.eventually_not.2 (mt (w973001 hπ f).2 z)).mono fun i hi => ?_
    exact sub_eq_zero.2 (mul_inv_cancel₀ hi)

theorem w715738 (j : R →ₐ[Ω] M) (h : ∀ r, ∃ f, w687699 Ω π f = j r) (S : Finset R) :
    Nonempty (Algebra.adjoin Ω (S : Set R) →ₐ[Ω] Ω) := by
  choose f hf using h
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian
    (RingHom.ker (aeval Subtype.val : MvPolynomial (S : Set R) Ω →ₐ[Ω] R))
  have e : ∀ P : MvPolynomial (S : Set R) Ω, aeval Subtype.val P = 0 →
      ∀ᶠ i in (𝒰 : Filter I), aeval (fun s : (S : Set R) => f s.1 i) P = 0 := fun P hP => by
    have z : w687699 Ω π (aeval (fun s : (S : Set R) => f s.1) P) = 0 := by
      rw [comp_aeval_apply]
      simp only [hf]
      rw [← comp_aeval_apply, hP, map_zero]
    exact ((w973001 hπ _).1 z).mono fun i hi => (ev _ P i).symm.trans hi
  obtain ⟨i, hi⟩ := ((eventually_all_finset T).2 fun P hP => e P (hT.le (Submodule.subset_span hP))).exists
  have le : RingHom.ker (aeval Subtype.val : MvPolynomial (S : Set R) Ω →ₐ[Ω] R) ≤
      RingHom.ker (aeval (fun s : (S : Set R) => f s.1 i) : MvPolynomial (S : Set R) Ω →ₐ[Ω] Ω) :=
    hT.ge.trans (Submodule.span_le.2 hi)
  obtain ⟨g, -⟩ := lift _ _ fun P hP => le hP
  rw [Algebra.adjoin_eq_range]
  exact ⟨g⟩

theorem v957874 (j : R →ₐ[Ω] M) (h : ∀ r, ∃ f, w687699 Ω π f = j r) (ι : Type) (ψ : ι → R) (hψ : LinearIndependent Ω ψ) :
    LinearIndependent F (j ∘ ψ) := by
  choose f hf using h
  rw [linearIndependent_iff'] at hψ ⊢
  intro s g hs a ha
  by_contra ne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero Ω ne
  refine hl (hψ s (fun b => l (g b)) ((map_eq_zero j).1 ?_) a ha)
  have e1 : π (∑ b ∈ s, g b • fun i => algebraMap Ω F (f (ψ b) i)) = 0 := by
    rw [map_sum, ← hs]
    exact Finset.sum_congr rfl fun b _ => (map_smul π _ _).trans (congrArg _ (hf _))
  have e2 : w687699 Ω π (∑ b ∈ s, l (g b) • f (ψ b)) = 0 := (w973001 hπ _).2 (((hπ _).1 e1).mono fun i hi => by
    have u := congrArg l hi
    rw [Finset.sum_apply, map_sum, map_zero] at u
    rw [Finset.sum_apply, ← u]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (g b), ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm])
  rw [← e2, map_sum, map_sum]
  simp only [map_smul, hf]

omit [Algebra Ω M] [IsScalarTower Ω F M] in
theorem v248192 {d : ℕ} (α : Fin d → F) (u : I → F) (c : Fin d → I → Ω)
    (h : ∀ᶠ x in (𝒰 : Filter I), ∑ k, c k x • α k = u x) (E : IntermediateField F M)
    (hE : ∀ k, (π fun x => algebraMap Ω F (c k x)) ∈ E) : π u ∈ E := by
  have z : π u = π (∑ k, α k • fun x => algebraMap Ω F (c k x)) := by
    rw [← sub_eq_zero, ← map_sub, hπ]
    refine h.mono fun x hx => ?_
    rw [Pi.sub_apply, sub_eq_zero, ← hx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
  rw [z, map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul]
  exact smul_mem _ (hE k)
end

theorem gen {F M ν : Type} [Field F] [Field M] [Algebra F M] {𝒰 : Ultrafilter (ν → F)} {π : ((ν → F) → F) →ₐ[F] M}
    (hπ : ∀ f, π f = 0 ↔ ∀ᶠ i in (𝒰 : Filter (ν → F)), f i = 0) (P : MvPolynomial ν F) :
    aeval (fun i => π fun x => x i) P = 0 ↔ ∀ᶠ x in (𝒰 : Filter (ν → F)), aeval x P = 0 := by
  rw [← comp_aeval_apply (fun i (x : ν → F) => x i) π, hπ]
  simp only [ev]

theorem w142278 {A I : Type} [CommRing A] (p : Ideal A) [hp : p.IsPrime] (S : A → Set I) (ne : ∀ P ∉ p, (S P).Nonempty)
    (mul : ∀ P Q, S (P * Q) ⊆ S P) : ∃ 𝒰 : Ultrafilter I, ∀ P ∉ p, ∀ᶠ i in (𝒰 : Filter I), i ∈ S P := by
  have : Nonempty {P // P ∉ p} := ⟨⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top⟩⟩
  have : NeBot (⨅ P : {P // P ∉ p}, 𝓟 (S P.1)) := iInf_neBot_of_directed' (fun P Q =>
    ⟨⟨P.1 * Q.1, fun h => (hp.mem_or_mem h).elim P.2 Q.2⟩, principal_mono.2 (mul _ _),
      principal_mono.2 ((congrArg S (mul_comm P.1 Q.1)).subset.trans (mul _ _))⟩) fun P => principal_neBot_iff.2 (ne P.1 P.2)
  exact ⟨Ultrafilter.of (⨅ P : {P // P ∉ p}, 𝓟 (S P.1)), fun P hP =>
    le_principal_iff.1 ((Ultrafilter.of_le _).trans (iInf_le (fun P : {P // P ∉ p} => 𝓟 (S P.1)) ⟨P, hP⟩))⟩

theorem v044035 {Ω F L ν : Type} [Field Ω] [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Fintype ν]
    (U : Submodule Ω F) (hU : U.FG) (ξ : ν → L) (top : adjoin F (range ξ) = ⊤)
    (h : ∀ P ∉ RingHom.ker (aeval ξ : MvPolynomial ν F →ₐ[F] L), ∃ x : ν → F, (∀ i, x i ∈ U) ∧
      RingHom.ker (aeval ξ : MvPolynomial ν F →ₐ[F] L) ≤ RingHom.ker (aeval x : MvPolynomial ν F →ₐ[F] F) ∧
        P ∉ RingHom.ker (aeval x : MvPolynomial ν F →ₐ[F] F)) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra Ω K) (_ : Algebra F M) (_ : Algebra Ω M)
      (_ : IsScalarTower Ω F M) (j : K →ₐ[Ω] M) (C : IntermediateField Ω K) (φ : L →ₐ[F] M), C.FG ∧
      (∀ S : Finset C, Nonempty (Algebra.adjoin Ω (S : Set C) →ₐ[Ω] Ω)) ∧
      (∀ (ι : Type) (ψ : ι → K), LinearIndependent Ω ψ → LinearIndependent F (j ∘ ψ)) ∧
        ∀ a, φ a ∈ adjoin F (j '' C) := by
  have pr := RingHom.ker_isPrime (aeval ξ : MvPolynomial ν F →ₐ[F] L)
  obtain ⟨𝒰, hu⟩ := w142278 (hp := pr) _ (fun P => {x : ν → F | (∀ i, x i ∈ U) ∧
      RingHom.ker (aeval ξ : MvPolynomial ν F →ₐ[F] L) ≤ RingHom.ker (aeval x : MvPolynomial ν F →ₐ[F] F) ∧
        P ∉ RingHom.ker (aeval x : MvPolynomial ν F →ₐ[F] F)}) h
    fun P Q x hx => ⟨hx.1, hx.2.1, fun m => hx.2.2 (Ideal.mul_mem_right _ _ m)⟩
  have one := hu 1 ((Ideal.ne_top_iff_one _).1 pr.ne_top)
  obtain ⟨M, _, _, π, hπ⟩ := w664113 F 𝒰
  obtain ⟨_, _⟩ : ∃ _ : Algebra Ω M, IsScalarTower Ω F M := by
    let a : Algebra Ω M := ((algebraMap F M).comp (algebraMap Ω F)).toAlgebra
    exact ⟨a, .of_algebraMap_eq' rfl⟩
  obtain ⟨d, α, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hU
  have ex : ∀ u : F, ∃ c : Fin d → Ω, u ∈ Submodule.span Ω (range α) → ∑ k, c k • α k = u := fun u => by
    by_cases m : u ∈ Submodule.span Ω (range α)
    · exact ((Submodule.mem_span_range_iff_exists_fun Ω).1 m).imp fun _ e _ => e
    · exact ⟨0, fun n => (m n).elim⟩
  choose e he using ex
  obtain ⟨φ, hφ⟩ := v602423 ξ top (fun i => π fun x => x i) fun P => by
    rw [gen hπ]
    refine ⟨fun z => one.mono fun x hx => hx.2.1 z, fun z => by_contra fun n => ?_⟩
    obtain ⟨x, a, b⟩ := (z.and (hu P n)).exists
    exact b.2.2 a
  obtain ⟨T, hT⟩ : ∃ T : IntermediateField Ω M, ∀ x, x ∈ T ↔ ∃ f, w687699 Ω π f = x :=
    ⟨(w687699 Ω π).range.toIntermediateField (w356003 hπ), fun x => AlgHom.mem_range _⟩
  obtain ⟨η, hη⟩ : ∃ η : ν × Fin d → T, ∀ i k, T.val (η (i, k)) = π fun x => algebraMap Ω F (e (x i) k) :=
    ⟨fun q => ⟨w687699 Ω π fun x => e (x q.1) q.2, (hT _).2 ⟨_, rfl⟩⟩, fun _ _ => w594986 Ω π _⟩
  obtain ⟨C, fg, hC⟩ : ∃ C : IntermediateField Ω T, C.FG ∧ ∀ q, η q ∈ C :=
    ⟨adjoin Ω (range η), fg_adjoin_of_finite (finite_range η), fun q => subset_adjoin Ω _ ⟨q, rfl⟩⟩
  refine ⟨T, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T.val,
    C, φ, fg, w715738 hπ (T.val.comp C.val) fun r => (hT _).1 r.1.2, v957874 hπ T.val fun r => (hT _).1 r.2,
    all ξ top φ _ fun i => ?_⟩
  rw [hφ]
  exact v248192 hπ α (fun x => x i) (fun k x => e (x i) k) (one.mono fun x hx => he _ (hx.1 i)) _
    fun k => subset_adjoin F _ ⟨η (i, k), hC _, hη i k⟩

end w803620.w648632
