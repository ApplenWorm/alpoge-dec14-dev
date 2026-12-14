import P.M30306
import P.M97703

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 w848704 Scheme IsLocalRing
open scoped Classical TensorProduct

theorem w533583.inj {O M B E K : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup B] [Module O B] [IsTorsionFree O B] [Field E] [Field K] [Algebra E K] (f : M ⊗[O] B →+ K) (u : M → E)
    (v : B → K) (hf : ∀ a b, f (a ⊗ₜ b) = algebraMap E K (u a) * v b) (hu : ∀ a, u a = 0 → a = 0)
    (w573381 : ∀ k (e : Fin k → B), LinearIndependent O e → LinearIndependent E (v ∘ e)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun t h => by
    obtain ⟨k, e, c, -, he, rfl, -⟩ := w181944.v927822 t t
    simp only [map_sum, hf, ← Algebra.smul_def] at h
    simp [fun i => hu _ (Fintype.linearIndependent_iff.1 (w573381 k e he) _ h i)]

theorem v540313 (hS : w123865) (hL : w325526) : w945402 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, w039318 O d B θ →
    ((∃ W : ValuationSubring K₀, Scheme.w652623 O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
      (∀ P : w877358 w687479 K, (∀ b ∈ B, P.v494659 0 (algebraMap K₀ K b)) → P.v494659 0 h) → ∃ (κ : w687479)
        (_ : κ • h ∈ ring K (B : Set K₀) Q) (e : ring K (B : Set K₀) Q →+* ResidueField Q),
          (∀ (a : Q) ha, e ⟨algebraMap w687479 K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
    ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
      ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : w687479) • algebraMap K₀ K (b l) = 0 →
        ∑ l, a l • D (b l) = 0 := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  have ind := (w711236 hS F K₀ hK K X d hadj hx hd).2.2
  have := (w054894 F O hO).1
  let φ := algebraMap K₀ K
  let c := algebraMap w687479 K
  let _ : Algebra O Q := ι.toAlgebra
  let μ : Q ⊗[O] B →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp B.val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have w844720 : ∀ (a : Q) (b : B), μ (a ⊗ₜ b) = c a * φ b := fun _ _ => rfl
  have w110329 : Function.Injective μ := w533583.inj μ.toRingHom.toAddMonoidHom _ _ w844720 (fun a h => Subtype.ext h) fun k e h =>
    ind k (fun l => e l) ((LinearIndependent.iff_fractionRing O F).1
      (h.map' B.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)))
  refine ⟨fun hW h h0 reg => ?_, fun M _ _ D hD r a b h => ?_⟩
  swap
  · simpa using congrArg (TensorProduct.liftAddHom ((smulAddHom Q M).compl₂ D) fun r a b => by
      simp [hD, smul_smul, Algebra.smul_def r a, mul_comm, RingHom.algebraMap_toAlgebra])
      (w110329 (a₁ := ∑ l, a l ⊗ₜ b l) (a₂ := 0) (by simpa only [map_sum, w844720, map_zero, Algebra.smul_def] using h))
  obtain ⟨m, β, k, hβ, rep⟩ := w667605.w168354 (F := F) hadj h
  obtain ⟨g, hg⟩ := (Fintype.linearCombination F β).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hβ))
  replace hg : ∀ l, g (β l) = Pi.single l 1 := fun l => by simpa using DFunLike.congr_fun hg (Pi.single l 1)
  let ν := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F w687479 K) (IsScalarTower.toAlgHom F K₀ K)
  have w313109 : Function.Injective ν := w533583.inj ν.toRingHom.toAddMonoidHom id φ (fun _ _ => rfl) (fun _ => id) ind
  have := (hS.w012388 F K₀ w687479 K hK w165256.w562553 hadj).1
  choose o w012489 ho using fun l => S.normal (k l) fun W w247127 w187560 => by
    rcases eq_or_ne W ⊤ with rfl | w850106
    · trivial
    obtain ⟨P, rfl⟩ := w165256.w718779 (K := K) W w247127 w850106
    obtain ⟨n, γ, y, w223984, y2⟩ := w165256.v153612 (F := F) P w850106 h (w165256.v361618 hS hK hadj h) fun P' e =>
      (hL.w130204 ..).2 (reg P' fun b l => (hL.w130204 ..).1 (e.ge (w187560 l)))
    have := congrArg (TensorProduct.lift (LinearMap.lsmul F K₀ ∘ₗ LinearMap.proj l ∘ₗ g))
      (w313109 (a₁ := ∑ i, β i ⊗ₜ k i) (a₂ := ∑ i, γ i ⊗ₜ y i) (by simpa [ν] using rep.symm.trans y2))
    rw [show k l = ∑ i, g (γ i) l • y i by simpa [hg, Pi.single_apply] using this]
    exact sum_mem fun i _ => Algebra.smul_def (g (γ i) l) (y i) ▸ mul_mem (w247127 _) (w223984 i)
  let U := Submodule.span F (.range k)
  have : Module.Finite F U := .span_of_finite F (Set.finite_range k)
  let L := B.toSubmodule ⊓ U.restrictScalars O
  obtain ⟨s, s0, hs⟩ := w209384 hS w054894 F K₀ hK O d hO (fun e => by
    obtain ⟨x, hx⟩ := hx
    simpa [hx, e, X.hD] using hd x) B θ S hW _ _ ((finBasis F U).linearIndependent.map' U.subtype U.ker_subtype)
  have : Module.Finite O L := Module.Finite.iff_fg.2 ((Submodule.fg_span (Set.finite_range fun j =>
      s⁻¹ • (finBasis F U j : K₀))).of_le fun x k => by
    have e : ∑ j, (finBasis F U).repr ⟨x, k.2⟩ j • (finBasis F U j : K₀) = x :=
      (map_sum U.subtype _ _).symm.trans (congrArg U.subtype ((finBasis F U).sum_repr ⟨x, k.2⟩))
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => ⟨_, hs _ (e.symm ▸ k.1 :) j⟩,
      .trans (Finset.sum_congr rfl fun j _ => ?_) e⟩
    change (s * _ : F) • (_ : K₀) = _
    rw [mul_comm, mul_smul, smul_inv_smul₀ s0])
  let w := finBasis O L
  let v (j : Fin (finrank O L)) : B := ⟨w j, (w j).2.1⟩
  have w731930 : ∀ (a : O) x, φ (a • x) = (ι a : w687479) • φ x := fun a x => by
    rw [hι, algebraMap_smul]
    exact map_smul (IsScalarTower.toAlgHom F K₀ K) (a : F) x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (show h ∈ Submodule.span w687479
      (.range fun j => φ (v j)) from rep ▸ sum_mem fun l _ => by
    let z : L := ⟨_, ho l, U.smul_mem (o l : F) (Submodule.subset_span ⟨l, rfl⟩)⟩
    have e : ∑ j, w.repr z j • (w j : K₀) = o l • k l :=
      (map_sum L.subtype _ _).symm.trans (congrArg L.subtype (w.sum_repr z))
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (s := (ι (o l) : w687479)) ?_).1 ?_)
    · exact hι _ ▸ (map_ne_zero _).2 fun e => w012489 l (Subtype.ext e)
    rw [← w731930, ← e, map_sum]
    exact sum_mem fun j _ => w731930 _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have : Nonempty (Fin (finrank O L)) := by_contra fun n => h0 (ha ▸ Finset.sum_eq_zero fun j _ => (n ⟨j⟩).elim)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => Q.valuation (a j)
  choose q hq using fun i => (Q.valuation_le_iff _ _).1 (hj i)
  have a0 : a j ≠ 0 := fun e => h0 (ha ▸ Finset.sum_eq_zero fun i _ => by rw [← hq, e, mul_zero, zero_smul])
  have : IsLocalHom (algebraMap O (ResidueField Q)) := ⟨fun x k => by_contra fun n => k.ne_zero
    ((residue_eq_zero_iff (ι x)).2 (Q.coe_mem_nonunits_iff.1 (hι x ▸ (w096829 hQ).2 (O.coe_mem_nonunits_iff.2 n))))⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨y, w223984, y2⟩ := w181944.v105279 hϖ.maximalIdeal_eq (zero_mem _) (fun i => residue Q (q i)) j (by
    simp [show q j = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hq j))])
  let x := ∑ i, residue Q (q i) ⊗ₜ[O] v i
  have := S.red (ResidueField Q)
  have : Nontrivial (Localization.Away x) := not_subsingleton_iff_nontrivial.1 fun k => by
    obtain ⟨b, hb⟩ := y2 B v ((IsNilpotent.eq_zero ((IsLocalization.subsingleton_iff (M := .powers x)).1 k) :
      x = 0) ▸ zero_mem _ : x ∈ _)
    replace hb : ((∑ i, y i • w i : L) : K₀) = (ϖ : F) • (b : K₀) :=
      (map_sum L.subtype _ _).trans ((map_sum B.val _ _).symm.trans (congrArg B.val hb))
    have e : ∑ i, y i • w i = ϖ • (⟨b, b.2, (U.smul_mem_iff fun e => hϖ.ne_zero (Subtype.ext e)).1
      (hb ▸ (∑ i, y i • w i).2.2)⟩ : L) := Subtype.ext hb
    rw [← congrFun (w.repr_sum_self y) j, e, map_smul] at w223984
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left w223984)
  have := v417229 Q
  have := S.fin
  have : Algebra.FiniteType (ResidueField Q) (Localization.Away x) := .trans (S := ResidueField Q ⊗[O] B)
    inferInstance inferInstance
  obtain ⟨ψ⟩ := v779970 (ResidueField Q) (Localization.Away x) (ResidueField Q)
  let ε := (ψ.toRingHom.comp (algebraMap _ (Localization.Away x))).comp (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom O Q (ResidueField Q)) (.id O B)).toRingHom
  have m : ∀ τ, μ τ ∈ ring K (B : Set K₀) Q := fun τ => by
    induction τ with
    | tmul a b => exact mul_mem (Subring.subset_closure (.inr ⟨_, a.2, rfl⟩)) (Subring.subset_closure (.inl ⟨_, b.2, rfl⟩))
    | add a b k l => exact map_add μ a b ▸ add_mem k l
  have m' : ring K (B : Set K₀) Q ≤ μ.toRingHom.range := Subring.closure_le.2 (Set.union_subset
    (fun _ ⟨b, k, e⟩ => ⟨1 ⊗ₜ ⟨b, k⟩, e ▸ by simpa using w844720 1 ⟨b, k⟩⟩)
    fun _ ⟨a, k, e⟩ => ⟨⟨a, k⟩ ⊗ₜ 1, e ▸ by simpa using w844720 ⟨a, k⟩ 1⟩)
  let σ := RingEquiv.ofBijective (μ.toRingHom.codRestrict _ m) ⟨fun _ _ e => w110329 (congrArg Subtype.val e), fun z =>
    (m' z.2).imp fun _ => Subtype.ext⟩
  have hσ : ∀ τ z, μ τ = z.1 → ε.comp σ.symm.toRingHom z = ε τ := fun τ z e =>
    congrArg ε (σ.symm_apply_eq.2 (Subtype.ext e.symm))
  have e : μ (∑ i, q i ⊗ₜ v i) = (a j)⁻¹ • h := by
    rw [← ha, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hq i, mul_comm, mul_smul, inv_smul_smul₀ a0, Algebra.smul_def, w844720]
  refine ⟨_, e ▸ m _, ε.comp σ.symm.toRingHom, fun a k => (hσ (a ⊗ₜ 1) _ (by simpa using w844720 a 1)).trans
    (ψ.commutes (residue Q a)), (hσ _ _ e).trans_ne ?_⟩
  convert ((IsLocalization.Away.algebraMap_isUnit x).map ψ).ne_zero using 1
  simp only [x, map_sum]
  rfl

end w439130.w893729.v240138
