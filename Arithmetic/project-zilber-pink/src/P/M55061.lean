import Mathlib
import P.M82281
import P.M70519
import P.M50276
import P.M83966
import P.M74996
import P.M20016

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open v648205.w507089.w413431

private theorem w046178 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have w041014 : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) w041014)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) w041014) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem w269947 {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (w272462 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (w272462 φ ^ i) (w272462 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem w183334 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    w917488 (w272462 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← w269947]
    simp only [w917488, Finset.sum_range_succ]
    rfl

private theorem w082175 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : w272462 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (w269947 φ n x).trans (by rw [h]; rfl)

private noncomputable def v625225 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem w065497 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((v625225 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem w547564 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    w878995 (w272462 (v625225 φ W h)) n ∧ w020314 (w272462 (v625225 φ W h)) n = 1 := by
  have hs0 : Subsingleton (v019152 (w272462 (v625225 φ W h)) n) := by
    suffices hz : ∀ a : v019152 (w272462 (v625225 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (w917488 (w272462 (v625225 φ W h)) n)
      have hx : (1 - w272462 (v625225 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : v625225 φ W h u = u := by
        have h2 : u / v625225 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have w774790 : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 w774790
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (w183334 _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [w065497]
      exact hwu
  have hs1 : Subsingleton (w881043 (w272462 (v625225 φ W h)) n) := by
    suffices hz : ∀ a : w881043 (w272462 (v625225 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - w272462 (v625225 φ W h))
      have hx : w917488 (w272462 (v625225 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show w917488 (w272462 (v625225 φ W h)) n (x : Additive W) = _ from w183334 _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (v625225 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [w065497] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / v625225 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [w020314, Nat.card_of_subsingleton (0 : v019152 (w272462 (v625225 φ W h)) n),
    Nat.card_of_subsingleton (0 : w881043 (w272462 (v625225 φ W h)) n)]
  norm_num

private theorem w523477 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    w878995 (w272462 (v625225 φ W hW)) n →
      w878995 (w272462 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        w878995 (w272462 φ) n ∧ w020314 (w272462 φ) n =
          w020314 (w272462 (v625225 φ W hW)) n *
            w020314 (w272462 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : w272462 (v625225 φ W hW) ^ n = 1 :=
    w082175 _ n fun x => Subtype.ext ((w065497 φ W hW n x).trans (hφ x))
  have hB : w272462 φ ^ n = 1 := w082175 φ n hφ
  have w571671 : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : w272462 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine w082175 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [w571671, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := w443331 (w272462 (v625225 φ W hW)) (w272462 φ)
    (w272462 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem w447953 {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (w878995 (w272462 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      w878995 (w272462 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    w020314 (w272462 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      w020314 (w272462 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (w272462 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      w272462 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := w130122 _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold w020314
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem w301713 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (v089970 K M F σ)^[i] x = w225675 K M F x := by
  classical
  unfold w225675
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (w000423 σ i x).symm

private theorem w234270 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((w871372 K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (v089970 K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem w202974 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    w878995 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      w020314 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / w308719 K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := w046178 K M
  obtain ⟨c, h1, hmul⟩ := w854937 (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have w413239 := w484331 (v := v) α hα c hmul _ hj
  have w455493 : ∀ u ∈ w925005 K M v α ((c : ℤ) + 1),
      w871372 K M (v.adicCompletion K) σ u ∈ w925005 K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [w413239] at hu ⊢
    have he : ((w871372 K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        v089970 K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact w521856 α σ _ _ hu
  have w487160 : ∀ u, (w871372 K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [w234270, ← w000423, pow_orderOf_eq_one, v834731]
  have w877999 := w439852 (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ w925005 K M v α ((c : ℤ) + 1), w871372 K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ w925005 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (w871372 K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : v089970 K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, w653346⟩ := w877999.1 u ((w413239 u).mp hu) hact
    refine ⟨w, (w413239 w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [w234270]
    rw [w301713 K M _ σ hσ]
    exact w653346
  have w860464 : ∀ u ∈ w925005 K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (w871372 K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ w925005 K M v α ((c : ℤ) + 1), u * w871372 K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : w225675 K M (v.adicCompletion K) u = 1 := by
      rw [← w301713 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [w234270] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := w877999.2 u ((w413239 u).mp hu) hn1
    exact ⟨w, (w413239 w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := w586279 (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, w547309, w284395⟩ := hb
  have hι : ∀ y : Mˣ, w871372 K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show v089970 K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      w554058]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ w925005 K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := w945451 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨w833597, w879549⟩ := w547564 _ _ w455493 (orderOf σ) h0 w860464
  obtain ⟨w146387, w376242⟩ := w257290 σ hσ v.asIdeal v.isMaximal _ (hψ σ) w547309 w284395
  obtain ⟨w857782, w944431⟩ := w447953 _ _ w455493 _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := w523477 _ _ w455493 (orderOf σ) w487160 w833597 (w857782 w146387)
  exact ⟨hfin, by rw [heq, w879549, ← w944431, w376242, one_mul]⟩

end v349236

end w836705

end w507089

end v648205
