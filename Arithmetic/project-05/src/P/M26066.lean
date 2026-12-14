module
public import P.M82260
public import P.M60378
public import P.M94844

@[expose] public section

noncomputable section
namespace w387988.w430892.w404762
open MvPolynomial w196361

variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem w842212 {P : S.G.v294081 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (w704338 : P.v753664 ξ)
    (w938824 : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.w508735 S.homogeneous (f.restrictScalars S.k) w704338
  have h2 := S.G.w508735 S.homogeneous (g.restrictScalars S.k) w704338
  rw [hfg] at h1
  obtain ⟨u, -, w960908⟩ := h2.w317189 h1
  have hu1 : u = 1 := by simpa [w938824] using (congrFun w960908 o).symm
  have w721131 : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun w960908 i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, w721131]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem w855205 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem w090746 {P : S.G.v294081 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.w402805 o ξ)
    (w704338 : P.v753664 ξ) {b : S.G.v294081 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.v080867 a o ξ D' = τ (S.ω.v080867 a o ξ D) := by
  have h1 := S.G.w096168 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.w775851 D' b) a
  change S.G.v489398 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.w326862 S.homogeneous a (D'.restrictScalars S.k) w704338 h
  have e2 := S.G.w326862 S.homogeneous a (D.restrictScalars S.k) w704338 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem w257845 {P : S.G.v294081 K}
    (hP : S.v129616 P) {S₀ : AddSubgroup (S.G.v294081 S.E)} (w209012 : S₀ ≤ S.w885065 P) (w157548 : v140306 S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.w402805 o ξ) (w704338 : P.v753664 ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      w243684 (fun (D : Derivation S.E K K) a => S.ω.v080867 a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.v294081 S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := w192698.v129616.w477668 S hP w704338 h.2.1
  obtain ⟨T, hT⟩ := w192698.v129616.w428862 S hP
  obtain ⟨m, e', σ, w285341, w380978, w602951⟩ :=
    w671996.w131125 (LinearMap.range (w594367 (E := S.E) S.ω o ξ))
  have w410755 : ∀ (b : S.w885065 P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set w683657 := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (w594367 (E := S.E) S.ω o ξ),
        (fun a => w683657 (v a)) ∈ LinearMap.range (w594367 (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := w855205 S w683657 D
      exact ⟨D', funext fun a => w090746 S h w704338 w683657 (hT b) D D' hD' a⟩
    have h1 := w602951 _ (hV _ (w285341 s'))
    have h3 : ∀ t, w683657 (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [w380978]
      split_ifs <;> simp
    have h4 : (∑ t, w683657 (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have w860526 : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      w243684 (fun (D : Derivation S.E K K) a => S.ω.v080867 a o ξ D) D := by
    intro D hD u
    have hu := w602951 _ (LinearMap.mem_range_self (w594367 (E := S.E) S.ω o ξ) u)
    have w575570 : (fun a => D (w594367 S.ω o ξ u a)) = ∑ t, D (w594367 S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (w285341 t) :
      ∑ t, D (w594367 S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (w594367 (E := S.E) S.ω o ξ))
    exact ⟨s₁, w575570.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion w209012)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have w780414 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact w410755 (AddSubgroup.inclusion w209012 (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine w671996.w832477 fun D => ?_
    have hst := w860526 (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, w780414 s' a⟩
    exact (hN _).1 hst f hf
  have w432456 : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let w575776 : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply w575776 f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 w432456)
  set b₀ : S.w885065 P := AddSubgroup.inclusion w209012 ⟨s, hs⟩
  have w925897 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := w842212 S w704338 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := w157548.v938846 τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [w925897]
  exact h0

end w387988.w430892.w404762
