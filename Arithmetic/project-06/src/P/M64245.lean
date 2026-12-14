module
public import P.M67653
public import P.M10826
public import P.M95224
public import P.M61010
public import P.M90306
public import P.M98598
public import P.M55368
public import P.M97793
public import P.M71129
public import P.M56077
public import P.M47382
public import P.M63049

@[expose] public section

open w387988 UpperHalfPlane Matrix NumberField Module IntermediateField Polynomial Topology
open scoped MatrixGroups Classical

namespace w461327.C
variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem v516095 (h : ¬(p : ℤ) ∣ discr F) {ζ ξ : AlgebraicClosure F} (z : IsPrimitiveRoot ζ p) (x : IsPrimitiveRoot ξ p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ξ := by
  have pp : p.Prime := Fact.out
  have i : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have := adjoin.finiteDimensional i
  have : NumberField F⟮ζ⟯ := .of_module_finite F _
  have z' : IsPrimitiveRoot (AdjoinSimple.gen F ζ) p := z.of_map_of_injective (f := algebraMap F⟮ζ⟯ _) Subtype.val_injective
  have := z'.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {p} ℚ ℚ⟮AdjoinSimple.gen F ζ⟯
  let e := (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).equivFieldRange
  have d := (linearDisjoint_of_isGalois_isCoprime_discr F⟮ζ⟯ ℚ⟮AdjoinSimple.gen F ζ⟯
    (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange (by
      rw [IsCyclotomicExtension.Rat.discr_prime p, ← discr_eq_discr_of_algEquiv F e]
      exact (isCoprime_one_left.neg_left.pow_left).mul_left
        (((Nat.prime_iff_prime_int.1 pp).irreducible.coprime_iff_not_dvd.2 h).pow_left))).finrank_sup
  have le := d ▸ (ℚ⟮AdjoinSimple.gen F ζ⟯ ⊔ (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange).toSubmodule.finrank_le
  rw [IsCyclotomicExtension.Rat.finrank p, ← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank ℚ F F⟮ζ⟯, mul_comm,
    adjoin.finrank i] at le
  have r : ∀ {ξ : AlgebraicClosure F}, IsPrimitiveRoot ξ p → aeval ξ (cyclotomic p F) = 0 := fun x => by
    rw [aeval_def, ← eval_map, map_cyclotomic]; exact x.isRoot_cyclotomic pp.pos
  refine minpoly.exists_algEquiv_of_root' i.isAlgebraic ?_
  rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (cyclotomic.monic p F) (minpoly.dvd F ζ (r z))
    (by rw [natDegree_cyclotomic]; exact le_of_mul_le_mul_left le finrank_pos)]
  exact r x

theorem v034729 (hΔ : W.Δ ≠ 0) (b : w908563.w524132 W p) (h : ¬(p : ℤ) ∣ discr F) : w908563.v359527 W p := by
  obtain ⟨e, i, a, b⟩ := b
  refine ⟨e, i, a, fun g => ?_⟩
  obtain ⟨r, hr⟩ := w859689 F W p e ⟨i, a⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) p
  obtain ⟨σ, s⟩ := v516095 h z (z.pow_of_coprime _ (ZMod.val_coe_unit_coprime (GeneralLinearGroup.det g)))
  have d : (r σ).1.det = g.1.det := ZMod.val_injective p (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((w634946 (w869032 w532041) w122477 F W p hΔ e ⟨i, a⟩ ζ z σ _ (hr σ)).symm.trans s))
  obtain ⟨σ', s'⟩ := b ⟨g.1 * (r σ)⁻¹.1, by rw [det_mul, ← d, ← det_mul]; simp⟩
  refine ⟨σ' * σ, fun v => ?_⟩
  have m : ∀ T, w908563.v089970 W (σ' * σ) T = w908563.v089970 W σ' (w465311 W σ T) := fun T => by cases T <;> rfl
  rw [m, hr, s', mulVec_mulVec]
  simp

theorem w431396 {σ : ℂ ≃+* ℂ} {τ : ℍ} {M φ : w892617 p} {t : ZMod p} (c : w192991 τ) (j : σ (w949631 τ) = w949631 τ)
    (u : IsUnit M.det) (h : ∀ a ≠ 0, σ (w709496 0 p a τ) = w709496 0 p (M *ᵥ a) τ) (k : M * φ = t • (φ * M)) :
    w847327 σ τ φ := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (w062041 τ) (n := 6) (by omega)
  obtain ⟨P, rfl⟩ : ∃ P : w196953, P.τ = τ := ⟨⟨τ, w, e⟩, rfl⟩
  obtain ⟨P', t', h₄, h₆⟩ := w935094 j
  refine ⟨P, P', M, t, rfl, t', ⟨h₄, h₆, u, fun a a0 => ?_⟩, k⟩
  have := h a a0
  rw [w510203, ← t', w510203, ← h₄, ← h₆] at this
  simpa [(w427085 c).1, (w427085 c).2] using this

theorem v779970 (hΔ : W.Δ ≠ 0) (c : w908563.w192991 W) : ∃ (f : AlgebraicClosure F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ w316265 W) (r : _ →* GL (Fin 2) (ZMod p)), w900482 W p e ∧
    (∀ g v, w465311 W g (e v) = e ((r g).1 *ᵥ v)) ∧ ∀ (K : IntermediateField F (AlgebraicClosure F)) φ, φ ≠ 0 →
      φ.trace = 0 → (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) →
      w386868 (f.comp (algebraMap K _)) τ φ := by
  obtain ⟨ι⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨f, rfl⟩ := v768555 ι
  have D : (W.map (f.comp (algebraMap F _))).Δ ≠ 0 := by rw [W.map_Δ]; exact (_root_.map_ne_zero _).2 hΔ
  obtain ⟨Λ, w382967, hΛ, im, i, a, x⟩ := w963544 w352910 (w869032 w532041) _ D p
  obtain ⟨e, he, b⟩ := w414289 W f p w382967 i a fun x y h k =>
    (w216671 w352910 w532041 W _ hΔ (NeZero.pos p) h k).imp
      (w019208 f) (w019208 f)
  obtain ⟨r, hr⟩ := w859689 F W p e b
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, im⟩
  have n : w192991 τ := fun X h => by
    obtain ⟨β, -, m⟩ := w269820 h
    obtain ⟨k, rfl⟩ := w385737 (c _) Λ hΛ τ rfl β m.v509008
    exact ⟨k, Matrix.ext_iff_mulVec.2 fun w => w919231 (τ := τ) (by rw [← m]; simp [v749107]; ring)⟩
  refine ⟨f, τ, e, r, b, hr, fun K φ w425015 tr h => ⟨n, w425015, tr, fun σ s => ?_⟩⟩
  have sF : ∀ y, σ (f (algebraMap F _ y)) = f (algebraMap F _ y) := fun y => s (algebraMap F K y)
  obtain ⟨g, hg⟩ := w254233 _ f rfl σ (RingHom.ext sF)
  obtain ⟨t, k⟩ := h g fun y => f.injective ((hg y).trans (s y))
  have u := (r g).isUnit.map detMonoidHom
  have g₂ : σ Λ.g₂ = Λ.g₂ := by simp [hΛ.1, sF, map_ofNat]
  have g₃ : σ Λ.g₃ = Λ.g₃ := by simp [hΛ.2, sF, map_ofNat]
  refine w431396 n (by simp [w068197 w091718.2.2.2.1 Λ τ rfl, g₂, g₃, map_ofNat]) u (fun v v0 => ?_) k
  have m : ∀ T : w316265 W, (w465311 W g T).xRep 0 = g (T.xRep 0) := fun T => by
    cases T
    · exact (map_one g).symm
    · rfl
  have w : σ (Λ.weierstrassP (w807012 p Λ v)) = Λ.weierstrassP (w807012 p Λ ((r g).1 *ᵥ v)) := by
    have := hg ((e v).xRep 0)
    rw [← m, hr, he, he, x v v0, x _ (w479722 u v0)] at this
    simpa [sF, map_ofNat] using this.symm
  simp [(w811322 p Λ τ rfl _).1, g₂, g₃, w, map_ofNat]

omit [NumberField F] in
theorem change {e e₀ : (Fin 2 → ZMod p) →+ w316265 W} (he : Function.Injective e)
    (he₀ : w900482 W p e₀) : ∃ Q : w892617 p, IsUnit Q.det ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  choose B hB using fun v => he₀.2 (e v) (by rw [← map_nsmul, show p • v = 0 by ext; simp, map_zero])
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := .mk' B fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB])
  have hQ : ∀ v, e v = e₀ (LinearMap.toMatrix' (B'.toZModLinearMap p) *ᵥ v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; exact (hB v).symm
  exact ⟨_, (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w h => he (by rw [hQ, hQ, h])), hQ⟩

omit [NumberField F] in
theorem w996636 (T : w316265 W) : ∀ᶠ g in 𝓝 1, w465311 W g T = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact .of_forall fun _ => rfl
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds (one_mem _),
    (stabilizer_isOpen_of_isIntegral (K := F) y).mem_nhds (one_mem _)] with g a b
  rw [w465311, WeierstrassCurve.Affine.Point.map_some]
  congr 1

theorem v532100 {ψ : w892617 p} (d : ψ.det = 0) {w : Fin 2 → ZMod p} (h : ψ *ᵥ w ≠ 0) (v : Fin 2 → ZMod p) :
    ∃ t : ZMod p, ψ *ᵥ v = t • ψ *ᵥ w := by
  have k : (ψ *ᵥ v) 0 * (ψ *ᵥ w) 1 = (ψ *ᵥ v) 1 * (ψ *ᵥ w) 0 := by
    rw [det_fin_two] at d
    simp [mulVec, dotProduct]
    linear_combination (v 0 * w 1 - v 1 * w 0) * d
  generalize ψ *ᵥ v = a, ψ *ᵥ w = b at *
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨a i / b i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp [k]

theorem v317341 : w748991 := fun F _ _ W _ p _ _ c => ⟨v034729 W.isUnit_Δ.ne_zero, fun h => by
  obtain ⟨f, τ, e, r, b, hr, S⟩ := v779970 (p := p) W.isUnit_Δ.ne_zero c
  suffices ∃ (K : IntermediateField F (AlgebraicClosure F)) (φ : w892617 p), 0 < finrank F K ∧ finrank F K ≤ 60 ∧
      φ ≠ 0 ∧ φ.trace = 0 ∧ (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) ∧
      (φ.det = 0 → w908563.v362696 W p ∧ ¬w908563.v131027 W p) by
    obtain ⟨K, φ, d0, d, w425015, tr, k, l⟩ := this
    have := FiniteDimensional.of_finrank_pos d0
    exact ⟨K, inferInstance, .of_module_finite F K, _, τ, φ,
      by rw [← finrank_mul_finrank ℚ F K, mul_comm]; gcongr, S K φ w425015 tr k, l⟩
  by_cases w032096 : w908563.v131027 W p
  · obtain ⟨e', φ, i, tr, d, k⟩ := w032096
    obtain ⟨Q, u, hQ⟩ := change i b
    have d' : (Q * φ * Q⁻¹).det ≠ 0 := by rwa [det_conj ((isUnit_iff_isUnit_det Q).2 u)]
    refine ⟨⊥, Q * φ * Q⁻¹, by simp, by simp, fun z => d' (by simp [z]),
      by rw [trace_mul_cycle, nonsing_inv_mul Q u, Matrix.one_mul, tr], fun g _ => ?_, fun z => absurd z d'⟩
    obtain ⟨M, m, k⟩ := k g
    have q : (r g).1 * Q = Q * M := Matrix.ext_iff_mulVec.2 fun v => b.1 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hr, ← hQ, ← hQ]; exact m v)
    have q' : Q⁻¹ * (r g).1 = M * Q⁻¹ := by
      rw [← mul_nonsing_inv_cancel_right Q (Q⁻¹ * (r g).1) u, Matrix.mul_assoc _ _ Q, q, nonsing_inv_mul_cancel_left _ _ u]
    rw [Matrix.mul_assoc _ Q⁻¹, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, Matrix.mul_assoc Q M]
    rcases k with k | k <;> rw [k]
    · exact ⟨1, by simp [Matrix.mul_assoc]⟩
    · exact ⟨-1, by simp [Matrix.mul_assoc]⟩
  rcases w282300 p r.range with k | ⟨-, k⟩ | ⟨ψ, w155750, tr, k⟩
  · refine absurd ⟨e, b.1, b.2, fun g => ?_⟩ (h.resolve_right w032096)
    obtain ⟨σ, s⟩ := k g
    exact ⟨σ, fun v => (hr σ v).trans (by rw [s]; rfl)⟩
  · let H := (Subgroup.center _).comap r
    have o := H.isOpen_of_mem_nhds (g := 1) (by
      filter_upwards [Filter.eventually_all.2 fun v => w996636 (e v)] with g a
      have : r g = 1 := Units.ext (Matrix.ext_iff_mulVec.2 fun v => b.1 (by rw [← hr, a]; simp))
      simp [H, this])
    have x : (fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
    have d : finrank F (fixedField H) = (Subgroup.center _).relIndex r.range := by
      rw [finrank_eq_fixingSubgroup_index, x, Subgroup.index_comap]
    let φ : GL (Fin 2) (ZMod p) := .mkOfDetNeZero !![0, 1; 1, 0] (by simp)
    refine ⟨fixedField H, φ, d ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, d ▸ k, φ.ne_zero,
      by simp [φ], fun g hg => ⟨1, ?_⟩, fun z => absurd z φ.det_ne_zero⟩
    rw [x] at hg
    simpa using congrArg Units.val (Subgroup.mem_center_iff.1 hg φ).symm
  · refine ⟨⊥, ψ, by simp, by simp, w155750, tr, fun g _ => k _ ⟨g, rfl⟩, fun d => ⟨?_, w032096⟩⟩
    obtain ⟨w, hw⟩ : ∃ w, ψ *ᵥ w ≠ 0 := by simpa [Matrix.ext_iff_mulVec] using w155750
    refine ⟨e (ψ *ᵥ w), addOrderOf_eq_prime (by rw [← map_nsmul, show p • ψ *ᵥ w = 0 by ext; simp, map_zero])
      ((map_ne_zero_iff e b.1).2 hw), fun g => ?_⟩
    obtain ⟨t, k⟩ := k _ ⟨g, rfl⟩
    obtain ⟨s, l⟩ := v532100 d hw ((r g).1 *ᵥ w)
    refine ⟨(t * s).val, Eq.trans ?_ (hr g _).symm⟩
    rw [mulVec_mulVec, k, smul_mulVec, ← mulVec_mulVec, l, smul_smul]
    simp only [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]⟩

end w461327.C
