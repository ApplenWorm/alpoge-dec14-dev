module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

private theorem w803655 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (h : w854558 g y x) : w854558 g (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have w990265 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [w990265, ← comp_aeval_apply, he, map_zero]

private theorem w101362 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {g : ℕ} {y : τ → A} {x : A} (h : w854558 g (f ∘ y) (f x)) : w854558 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have w990265 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [w990265, ← comp_aeval_apply] at he
  rw [map_zero]
  exact he

private theorem w968506 {A τ : Type} [CommRing A] {g g' : ℕ} (hg : g ≤ g') {y : τ → A} {x : A}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem w499395 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hinf : ∀ c, c ≤ G c := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2) |>.le.trans' (by omega)).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : c + 2 ≤ c + 2)).trans (h.1.2 c))
  have w571671 : ∀ n c, c ≤ G^[n] c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply']; exact (ih c).trans (hinf _)
  calc G b ≤ G^[98] (G b) := w571671 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := h.2 b

private theorem w873164 (E : w198150) (L : IntermediateField ℚ E.K) (hyL : ∀ i, E.y i ∈ L) {g : ℕ}
    {x : E.K} (h : w854558 g E.y x) : IsIntegral L x := by
  obtain ⟨H, hH, -, he⟩ := h
  have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := by
    intro hind
    have w428092 : MvPolynomial.map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h0
      apply hH
      exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by rw [h0, map_zero])
    apply w428092
    apply hind.eq_zero_of_aeval_eq_zero
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    exact he
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact w578199 (AlgebraicIndependent.option_iff.2 ⟨E.indep, hx⟩)
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i)
  exact (IsAlgebraic.tower_top_of_subalgebra_le hle halg).isIntegral

private theorem w999207 {F K Ω κ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K] [Fintype κ] (w : κ → K)
    (hw : LinearIndependent F w) (u : κ → Ω) (h : ∀ σ : K →ₐ[F] Ω, ∑ k, σ (w k) * u k = 0) : u = 0 := by
  classical
  let B := Module.Basis.sumExtend hw
  have : Finite (κ ⊕ Module.Basis.sumExtendIndex hw) := Module.Finite.finite_basis B
  have : Finite (Module.Basis.sumExtendIndex hw) := Finite.of_injective (Sum.inr : _ → κ ⊕ _) Sum.inr_injective
  have : Fintype (Module.Basis.sumExtendIndex hw) := Fintype.ofFinite _
  have hB : ∀ k, B (Sum.inl k) = w k := by
    intro k
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hcard : Fintype.card (κ ⊕ Module.Basis.sumExtendIndex hw) = Fintype.card (K →ₐ[F] Ω) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis B]
  let e := Fintype.equivOfCardEq hcard
  have w557112 : (Algebra.embeddingsMatrixReindex F Ω B e).det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis F B
    apply (algebraMap F Ω).injective
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Ω (b := B) e, h0]
    simp
  let U : κ ⊕ Module.Basis.sumExtendIndex hw → Ω := Sum.elim u 0
  have hU : Matrix.vecMul U (Algebra.embeddingsMatrixReindex F Ω B e) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_symm, Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hB]
    simpa [mul_comm] using h (e j)
  have w416294 : U = 0 := by
    by_contra w713276
    exact w557112 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨U, w713276, hU⟩)
  funext k
  exact congrFun w416294 (Sum.inl k)

theorem w681519 : w527163 := by
  intro G G' hGG' w571516 w050874 E g L ι _ z x hyL hz hx hxs
  classical
  obtain ⟨b, hbz, w477261, hli⟩ := exists_linearIndependent L (Set.range z)
  let index : b → ι := fun v => (hbz v.2).choose
  have w219502 : ∀ v, z (index v) = v := fun v => (hbz v.2).choose_spec
  have w303540 : Function.Injective index := fun v v' h => Subtype.ext (by rw [← w219502 v, ← w219502 v', h])
  have : Finite b := Finite.of_injective index w303540
  have : Fintype b := Fintype.ofFinite _
  have hcard : Fintype.card b ≤ g := (Fintype.card_le_of_injective index w303540).trans hz.2.1
  have hxb : x ∈ Submodule.span L (Set.range (Subtype.val : b → E.K)) := by
    rw [Subtype.range_coe, w477261]
    exact hxs
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hxb
  let K1 : IntermediateField L E.K := IntermediateField.adjoin L (b : Set E.K)
  have hint : ∀ v ∈ (b : Set E.K), IsIntegral L v := by
    intro v w573381
    have := hz.2.2 (index ⟨v, w573381⟩)
    rw [w219502] at this
    exact w873164 E L hyL this
  have : FiniteDimensional L K1 := IntermediateField.finiteDimensional_adjoin hint
  let w : b → K1 := fun v => ⟨v, IntermediateField.subset_adjoin L _ v.2⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp K1.val.toLinearMap hli
  have hxK : x ∈ K1 := by
    rw [← hd]
    exact K1.sum_mem fun v _ => K1.smul_mem (IntermediateField.subset_adjoin L _ v.2)
  let x1 : K1 := ⟨x, hxK⟩
  have hx1 : x1 = ∑ v, d v • w v := Subtype.ext (by simp [x1, w, hd])
  let Ω := AlgebraicClosure E.K
  let E' : w198150 :=
    { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y,
      indep := E.indep.map' (f := (algebraMap E.K Ω).toRatAlgHom) (algebraMap E.K Ω).injective }
  have w592256 : ∀ a : K1, w854558 g E.y (a : E.K) → ∀ σ : K1 →ₐ[L] Ω, w854558 g E'.y (σ a) := by
    intro a ha σ
    let w223984 : E.τ → K1 := fun i => algebraMap L K1 ⟨E.y i, hyL i⟩
    have h1 : w854558 g w223984 a := w101362 (K1.val : K1 →+* E.K) Subtype.val_injective ha
    have h2 := w803655 (σ : K1 →+* Ω) h1
    have hy : (σ : K1 →+* Ω) ∘ w223984 = E'.y := by
      funext i
      simp only [Function.comp_apply, RingHom.coe_coe, w223984, AlgHom.commutes, E']
      exact IsScalarTower.algebraMap_apply L E.K Ω _
    rw [hy] at h2
    exact h2
  have w711671 : ∀ v, w854558 g E.y ((w v : K1) : E.K) := fun v => by
    show w854558 g E.y (v : E.K)
    rw [← w219502 v]
    exact hz.2.2 _
  have w507174 : ∀ σ : K1 →ₐ[L] Ω, σ x1 = ∑ v, σ (w v) * algebraMap L Ω (d v) := by
    intro σ
    rw [hx1, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  obtain ⟨c, hc, hcs⟩ := w050874 E' g ⊤ (K1 →ₐ[L] Ω) b (fun σ v => σ (w v)) (fun σ => σ x1) hcard
    (fun σ => ⟨⟨IntermediateField.mem_top, w592256 x1 hx σ⟩,
      fun v => ⟨IntermediateField.mem_top, w592256 (w v) (w711671 v) σ⟩⟩)
    ⟨fun v => algebraMap L Ω (d v), fun σ => (w507174 σ).symm⟩
  have w215363 : ∀ v, c v = algebraMap L Ω (d v) := by
    have h0 := w999207 w hw (fun v => c v - algebraMap L Ω (d v)) (fun σ => by
      simp only [mul_sub, Finset.sum_sub_distrib, hcs σ, w507174 σ, sub_self])
    intro v
    exact sub_eq_zero.1 (congrFun h0 v)
  have w681995 : ∀ v, w854558 (G g) E.y (d v : E.K) := by
    intro v
    apply w101362 (algebraMap E.K Ω) (algebraMap E.K Ω).injective
    have := (hc v).2
    rw [w215363 v, IsScalarTower.algebraMap_apply L E.K Ω] at this
    exact this
  have w603328 : w854558 (G g) E.y (0 : E.K) := by
    have := (w571516 E g x x hx hx).2.2.2.2.2 0 (by simp)
    simpa using this
  refine ⟨Function.extend index (fun v => (d v : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ v, index v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [w303540.extend_apply]
      exact ⟨(d v).2, w968506 (w499395 hGG' g) (w681995 v)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨L.zero_mem, w968506 (w499395 hGG' g) w603328⟩
  · rw [← hd]
    refine Fintype.sum_of_injective index w303540 _ _ (fun j hj => ?_) (fun v => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
      simp
    · rw [w303540.extend_apply, w219502 v]
      rfl

end w439130.V.w618655.v074912
