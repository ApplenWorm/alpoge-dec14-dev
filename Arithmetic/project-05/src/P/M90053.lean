module
public import P.M30898

@[expose] public section

noncomputable section

namespace w439130.v875870.w604267.w587750

open AlgebraicGeometry Module w439130.V.w052580 w667230

theorem w105644 {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : w667230 k}

theorem w747767 (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    v633096 u = v511422 d u • v633096 y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have w430188 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold v633096
  rw [w105644 b, hb, Module.Basis.det_apply, v511422, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, w430188, Derivation.liftKaehlerDifferential_comp_D]

end w439130.v875870.w604267.w587750

namespace w439130.v875870.w604267

open AlgebraicGeometry Module IsLocalRing CategoryTheory w439130.V.w052580 w667230 w587750

theorem w046218 : w587750 := by
  intro hDiv w914480 w505907 w990074 w760459 k _ _ V Y hY
  obtain ⟨D, w469651, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (w914480 k V).2
  have w569949 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := w469651 U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [w784698] at h
  refine ⟨w569949, fun htop => w569949 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, w076686, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have w639430 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have w732136 : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have w706330 : D.w660656 U h := fun y hy => w732136 y hy ▸ w469651 U a y hy w639430
  have w206757 : K.w660656 U (K.eqn x) := fun y hy => hW y (w076686 hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (w206757 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := w505907 k V U ⟨x, hxU⟩
  have hcont : w032380 O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, w515693, hc⟩, -, w107972⟩ :=
    w760459 k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω w206757 hnc w706330 hcont
  have hA : h * v511422 d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w107972
    exact absurd w107972 (by simp)
  have w197592 : (h * v511422 d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ w107972
  obtain ⟨⟨w767044, w632629⟩, hu0⟩ : (h ≠ 0 ∧ v511422 d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := w747767 (w990074 k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, w239573⟩ := id hη
  set F := ∑ e, b e * v511422 d (z e)
  have w998002 : η = F • v633096 (t ∘ I) := by
    rw [w239573, show F = ∑ e, b e * v511422 d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have w399353 : ω = (K.eqn x * c) • v633096 (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [w399353])
  have w255084 : η = (F / (K.eqn x * c)) • ω := by
    rw [w399353, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), w998002]
  have w426660 : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (w255084 ▸ hη))
  have w759742 : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / v511422 d u, h, ⟨U, hxU, a, w639430 ▸ Ideal.mem_span_singleton_self a, rfl⟩, w767044, ?_, ?_⟩
  · rw [hwe u, smul_smul, w998002]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / v511422 d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * v511422 d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem w759742 w426660) w515693) w197592

end w439130.v875870.w604267
