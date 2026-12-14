module
public import P.M51495
public import P.M37235

@[expose] public section

noncomputable section
namespace w387988.w430892.w334195

theorem w541063 {F Ω : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (K₀ : IntermediateField F Ω) (τ : K₀ ≃ₐ[F] K₀) : ∃ σ : Ω ≃ₐ[F] Ω, ∀ x : K₀, σ x = τ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K₀ Ω
  let A := Algebra.adjoin K₀ (Set.range ((↑) : t → Ω))
  have : IsAlgClosure A Ω := ⟨inferInstance, ht.isAlgebraic⟩
  let e : A ≃+* A := ht.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv t τ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv)
  have he : ∀ l : K₀, e (algebraMap K₀ A l) = algebraMap K₀ A (τ l) := by
    intro l
    simp [e, MvPolynomial.algebraMap_eq]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  let Φ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e
  have hΦ : ∀ l : K₀, Φ (l : Ω) = (τ l : Ω) := by
    intro l
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap K₀ A l)
    rw [he] at h1
    simpa using h1
  refine ⟨AlgEquiv.ofRingEquiv (f := Φ) fun c => ?_, hΦ⟩
  have h2 := hΦ (algebraMap F K₀ c)
  rw [AlgEquiv.commutes] at h2
  simpa using h2

theorem v562507 {S : w192698} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (f : K →ₐ[S.E] L) (c : S.G.v294081 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold w192698.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.v708928, e]

theorem w600589 {S : w192698} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) {s : S.G.v294081 S.E} (hs : s ∈ S.w885065 P) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s := by
  obtain ⟨K₀, P₀, hgen, hP⟩ := w192698.w382609.w057218 S P
  have hl : S.w213036 P = S.w213036 P₀ := by
    rw [← hP]
    exact w192698.w382609.w052213 S K₀.val P₀
  have hs₀ : s ∈ S.w885065 P₀ := by
    unfold w192698.w885065
    rw [← hl]
    exact hs
  obtain ⟨τ, hτ⟩ := w192698.w686111.v129616.w428862 S hgen
  set t := τ (.ofAdd ⟨s, hs₀⟩) with ht
  obtain ⟨σ, hσ⟩ := w541063 K₀ t
  refine ⟨σ, ?_⟩
  have hcomp : (σ : Ω →ₐ[S.E] Ω).comp K₀.val = K₀.val.comp (t : K₀ →ₐ[S.E] K₀) :=
    AlgHom.ext fun x => hσ x
  have hc : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (K₀.val.restrictScalars S.k) =
      (K₀.val.restrictScalars S.k).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => congrArg (fun g : K₀ →ₐ[S.E] Ω => g x) hcomp
  rw [← hP, S.G.v708928, hc, ← S.G.v708928, hτ, map_add, v562507]

end w387988.w430892.w334195
