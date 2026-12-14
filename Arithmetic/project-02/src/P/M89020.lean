module
public import P.M82260

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w321208 (S : w192698) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.v294081 L} {x} (h : P.v753664 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 h (w473788.v294081.w627354 P)
  rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem w256977 {R E L I σ : Type} [CommRing R] [CommRing E] [CommRing L] [Algebra R E] [Algebra R L]
    (g : (I → E) →ₐ[R] L) (y : I → σ → E) (p : MvPolynomial σ R) :
    aeval (fun v => g fun i => y i v) p = g fun i => aeval (y i) p := by
  have h1 : (fun i => aeval (y i) p) = aeval (fun v i => y i v) p := by
    funext i
    rw [show aeval (fun v i => y i v) p i = Pi.evalAlgHom R (fun _ : I => E) i (aeval (fun v i => y i v) p) from rfl,
      ← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h1, ← AlgHom.comp_apply, comp_aeval]

private theorem w620015 (S : w192698) {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (g : (I → S.E) →ₐ[S.E] L)
    (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) :
    ∃ γ : (I → S.G.v294081 S.E) →+ S.G.v294081 L,
      (∀ (t : I → S.G.v294081 S.E) (x : I → Fin (S.r + 1) → S.E),
        (∀ᶠ i in (𝒰 : Filter I), (t i).v753664 (x i)) → (γ t).v753664 fun l => g fun i => x i l) ∧
      (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.w213036 (γ t)) ∧
      ∀ (σ : S.E ≃ₐ[S.k] S.E) (s : L ≃ₐ[S.k] L), (∀ a, s (g a) = g fun i => σ (a i)) →
        ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.v089970 σ (t i) := by
  classical
  have w566702 : ∀ a b, g a = g b ↔ ∀ᶠ i in (𝒰 : Filter I), a i = b i := by
    intro a b
    rw [← sub_eq_zero, ← map_sub, hg]
    simp only [Pi.sub_apply, sub_eq_zero]
  have w713276 : ∀ a, (∀ᶠ i in (𝒰 : Filter I), a i ≠ 0) → g a ≠ 0 := by
    intro a ha h
    obtain ⟨i, hi, hi'⟩ := (((hg a).1 h).and ha).exists
    exact hi' hi
  let ξ : (I → S.G.v294081 S.E) → Fin (S.r + 1) → L := fun t l => g fun i => (t i).1.rep l
  have hξ : ∀ t, ∃ P : S.G.v294081 L, P.v753664 (ξ t) := by
    intro t
    refine w473788.v294081.w345183 S.homogeneous (fun j => ?_) ?_
    · refine (w256977 (g.restrictScalars S.k) (fun i => (t i).1.rep) (S.ρ j)).trans ?_
      convert map_zero (g.restrictScalars S.k) using 2
      funext i
      exact (t i).2.1 j
    · obtain ⟨o, ho⟩ := (Ultrafilter.eventually_exists_iff
        (P := fun o i => S.ω.Λ o = ∅ ∧ (t i).1.rep o ≠ 0)).1 (Filter.Eventually.of_forall fun i => (t i).2.2)
      obtain ⟨i, hi, -⟩ := ho.exists
      exact ⟨o, hi, w713276 _ (ho.mono fun i hi => hi.2)⟩
  let γ₀ : (I → S.G.v294081 S.E) → S.G.v294081 L := fun t => Classical.choose (hξ t)
  have w730233 : ∀ t, (γ₀ t).v753664 (ξ t) := fun t => Classical.choose_spec (hξ t)
  have w411594 : ∀ (t : I → S.G.v294081 S.E) (x : I → Fin (S.r + 1) → S.E),
      (∀ᶠ i in (𝒰 : Filter I), (t i).v753664 (x i)) → (γ₀ t).v753664 fun l => g fun i => x i l := by
    intro t x hx
    let u : I → S.E := fun i =>
      if h : ∃ u : S.E, u ≠ 0 ∧ x i = u • (t i).1.rep then Classical.choose h else 1
    have hu : ∀ᶠ i in (𝒰 : Filter I), u i ≠ 0 ∧ x i = u i • (t i).1.rep := by
      filter_upwards [hx] with i hi
      have h := w473788.v294081.v753664.w317189 (w473788.v294081.w627354 (t i)) hi
      simp only [u, dif_pos h]
      exact Classical.choose_spec h
    have hgu : g u ≠ 0 := w713276 u (hu.mono fun i hi => hi.1)
    have e : (fun l => g fun i => x i l) = g u • ξ t := by
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, w566702]
      filter_upwards [hu] with i hi
      rw [hi.2]
      rfl
    rw [e]
    exact (w730233 t).smul hgu
  have hsub : ∀ t t', γ₀ (t - t') = γ₀ t - γ₀ t' := by
    intro t t'
    have hc : ∀ᶠ i in (𝒰 : Filter I), ∃ w560522 : Fin S.G.n × Fin (S.r + 1),
        aeval (Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law w560522.1 w560522.2) ≠ 0 :=
      Filter.Eventually.of_forall fun i => by
        obtain ⟨j, l, h⟩ := S.G.complete S.E (t i) (t' i) _ _ (w473788.v294081.w627354 _)
          (w473788.v294081.w627354 _)
        exact ⟨(j, l), h⟩
    obtain ⟨⟨j, l⟩, hjl⟩ := Ultrafilter.eventually_exists_iff.1 hc
    let z : I → Fin (S.r + 1) → S.E := fun i l' => aeval (Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law j l')
    have h1 : (γ₀ (t - t')).v753664 fun l' => g fun i => z i l' := by
      refine w411594 _ _ ?_
      filter_upwards [hjl] with i hi
      exact S.G.sound S.E (t i) (t' i) _ _ (w473788.v294081.w627354 _) (w473788.v294081.w627354 _) j l hi
    have hz : ∀ l', aeval (Sum.elim (ξ t) (ξ t')) (S.G.law j l') = g fun i => z i l' := by
      intro l'
      have := w256977 (g.restrictScalars S.k) (fun i => Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law j l')
      have hf : Sum.elim (ξ t) (ξ t') = fun v => (g.restrictScalars S.k) fun i =>
          Sum.elim (t i).1.rep (t' i).1.rep v := by
        funext v
        cases v <;> rfl
      rw [hf]
      exact this
    have h2 : (γ₀ t - γ₀ t').v753664 fun l' => g fun i => z i l' := by
      have := S.G.sound L (γ₀ t) (γ₀ t') (ξ t) (ξ t') (w730233 t) (w730233 t') j l
        (by rw [hz]; exact w713276 _ hjl)
      simp only [hz] at this
      exact this
    exact w473788.v294081.v753664.ext h1 h2
  refine ⟨AddMonoidHom.ofMapSub γ₀ hsub, w411594, fun t => ?_, fun σ s hs t => ?_⟩
  · obtain ⟨F, hF⟩ := IsNoetherian.noetherian
      (RingHom.ker (aeval (ξ t) : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L))
    have w000881 : ∀ q ∈ F, ∀ᶠ i in (𝒰 : Filter I), aeval (t i).1.rep q = 0 := by
      intro q hq
      have hq' : q ∈ RingHom.ker (aeval (ξ t) : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) :=
        hF ▸ Submodule.subset_span hq
      rw [RingHom.mem_ker, show aeval (ξ t) q = g fun i => aeval (t i).1.rep q from
        w256977 g (fun i => (t i).1.rep) q, hg] at hq'
      exact hq'
    filter_upwards [(Filter.eventually_all_finset F).2 w000881] with i hi
    intro q e hq h0
    have h1 : aeval (ξ t) q = 0 := (w321208 S (w730233 t) hq).1 h0
    have hmem : q ∈ Submodule.span (MvPolynomial (Fin (S.r + 1)) S.E) (F : Set (MvPolynomial (Fin (S.r + 1)) S.E)) :=
      hF ▸ RingHom.mem_ker.2 h1
    have hle : Submodule.span (MvPolynomial (Fin (S.r + 1)) S.E) (F : Set (MvPolynomial (Fin (S.r + 1)) S.E)) ≤
        RingHom.ker (aeval (t i).1.rep : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
      Submodule.span_le.2 fun q hq => RingHom.mem_ker.2 (hi q hq)
    exact RingHom.mem_ker.1 (hle hmem)
  · have h1 := w473788.w606158.w508735 S.G S.homogeneous (s : L →ₐ[S.k] L) (w730233 t)
    have e : (fun l => (s : L →ₐ[S.k] L) (ξ t l)) = fun l => g fun i => σ ((t i).1.rep l) :=
      funext fun l => hs _
    rw [e] at h1
    have h2 := w411594 (fun i => S.v089970 σ (t i)) (fun i l => σ ((t i).1.rep l)) (Filter.Eventually.of_forall fun i =>
      w473788.w606158.w508735 S.G S.homogeneous (σ : S.E →ₐ[S.k] S.E) (w473788.v294081.w627354 (t i)))
    exact w473788.v294081.v753664.ext h1 h2

private def w943551 {E I : Type} [Field E] (l : Filter I) (σ : E ≃+* E) : l.Germ E ≃+* l.Germ E where
  toFun := Filter.Germ.map σ
  invFun := Filter.Germ.map σ.symm
  left_inv x := by
    refine Filter.Germ.inductionOn x fun f => ?_
    rw [Filter.Germ.map_coe, Filter.Germ.map_coe]
    congr 1
    funext i
    simp
  right_inv x := by
    refine Filter.Germ.inductionOn x fun f => ?_
    rw [Filter.Germ.map_coe, Filter.Germ.map_coe]
    congr 1
    funext i
    simp
  map_mul' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f f' => ?_
    rw [← Filter.Germ.coe_mul, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.map_coe,
      ← Filter.Germ.coe_mul]
    congr 1
    funext i
    simp
  map_add' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f f' => ?_
    rw [← Filter.Germ.coe_add, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.map_coe,
      ← Filter.Germ.coe_add]
    congr 1
    funext i
    simp

theorem w022861 : w360064 := by
  intro S I 𝒰
  letI w680519 : Algebra S.E ((𝒰 : Filter I).Germ S.E) :=
    ((Filter.Germ.coeRingHom (𝒰 : Filter I)).comp (Pi.constRingHom I S.E)).toAlgebra
  letI w919495 : Algebra S.k ((𝒰 : Filter I).Germ S.E) :=
    ((algebraMap S.E ((𝒰 : Filter I).Germ S.E)).comp (algebraMap S.k S.E)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := S.k) (S := S.E) (A := (𝒰 : Filter I).Germ S.E) fun _ => rfl
  let g : (I → S.E) →ₐ[S.E] (𝒰 : Filter I).Germ S.E :=
    { Filter.Germ.coeRingHom (𝒰 : Filter I) with commutes' := fun _ => rfl }
  have hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0 := fun a => by
    rw [show (0 : (𝒰 : Filter I).Germ S.E) = g 0 from (map_zero g).symm]
    exact Filter.Germ.coe_eq
  obtain ⟨γ, w411594, w850282, hact⟩ := w620015 S 𝒰 g hg
  refine ⟨(𝒰 : Filter I).Germ S.E, inferInstance, w919495, w680519, inferInstance, g, γ,
    fun x => Filter.Germ.inductionOn x fun f => ⟨f, rfl⟩, hg, w411594, w850282, fun σ => ?_⟩
  let s : (𝒰 : Filter I).Germ S.E ≃ₐ[S.k] (𝒰 : Filter I).Germ S.E :=
    AlgEquiv.ofRingEquiv (f := w943551 (𝒰 : Filter I) (σ : S.E ≃+* S.E)) fun c => by
      show Filter.Germ.map σ (((fun _ : I => algebraMap S.k S.E c) : I → S.E) : (𝒰 : Filter I).Germ S.E) =
        (((fun _ : I => algebraMap S.k S.E c) : I → S.E) : (𝒰 : Filter I).Germ S.E)
      rw [Filter.Germ.map_coe]
      congr 1
      funext i
      exact σ.commutes c
  have hs : ∀ a, s (g a) = g fun i => σ (a i) := fun a => Filter.Germ.map_coe (σ : S.E → S.E) a
  exact ⟨s, hs, hact σ s hs⟩

end w387988.w430892
