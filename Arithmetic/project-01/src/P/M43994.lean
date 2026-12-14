import P.M28273

namespace E291425
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]
  [Field E] [Algebra k E] [w030724 k E] [Field L] [Algebra k L] [w030724 k L]

namespace w690124

omit [IsAlgClosed k] in
theorem w326537 : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := w030724.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem w861166 {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := w084198 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem w957478 {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (w861166 D ht h))

omit [CharZero k] [w030724 k Φ] in
theorem w741188 (v : w877358 k Φ) : Transcendental k v.w405995 := v941678.2 fun c h => by
  have := v.w732602
  rw [h, v.w621130] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem v983619 {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : w877358 k Φ)
    (n : ℤ), v.w961495 t 0 → v.w961495 (D t) n → (∀ ω ∈ W, v.w961495 (D ω) n) → ∀ u, v.w961495 u 0 → v.w961495 (D u) n := by
  classical
  have := w084198 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n w573381 w378312 hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.w961495 b 0 := fun b hb => (w466619 ht b).1 hb v w573381
  have hmul : ∀ a b, v.w961495 a 0 → v.w961495 b 0 → v.w961495 (D a) n → v.w961495 (D b) n → v.w961495 (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have w671926 : ∀ a ∈ Algebra.adjoin k {t}, v.w961495 a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.w961495 (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.w874764 n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (w671926 x h1) (w671926 y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.w961495 (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.w874764 n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (w671926 _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.w340079 ht w573381 hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine w877358.w961495.v058612 (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.w961495 (D b) (0 + n)).v121055 (hu.mul (hB ⟨r, hr⟩))
  · have h2 := w877358.w961495.v121055 h hr1
    rw [sub_sub_cancel, v.v364476 one_ne_zero, v.v976526] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w972826 (v : w877358 k Φ) (n : ℤ) : v.w961495 (v.w405995 ^ n) n := by simpa using v.w271392 (v.w405995 ^ n)

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem split (v : w877358 k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.w405995 ^ (-1 : ℤ) * D v.w405995) + v.w405995 ^ n * D (u * v.w405995 ^ (-n)) := by
  have h0 := v.w366030
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem w992329 {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := w326537 (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (w957478 hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w670036 (t : Φ) (c : k) : v957260 k (t - algebraMap k Φ c) = v957260 k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w390082 {v : w877358 k Φ} {t : Φ} {c c' : k} (h : v.w961495 (t - algebraMap k Φ c) 1)
    (h' : v.w961495 (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.v121055 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.w209885, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w445515 {v : w877358 k Φ} {t : Φ} {c : k} (h : v.w961495 (t - algebraMap k Φ c) 1) : v.w961495 t 0 := by
  simpa using (h.mono zero_le_one).add (v.w133803 c)

end w690124
open w690124

theorem w574103 : w107538 k Φ ≠ 0 := by
  rw [w107538, dif_pos w326537]
  exact w326537.choose_spec

theorem w265912 {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => w957478 hD (v941678.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem w877358.w404452 (v : w877358 k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.w961495 u 0) : v.w961495 (D u) (v.w454797 D) := by
  obtain ⟨W, hW⟩ := v983619 (w741188 v)
  have h1 : v.w961495 v.w405995 1 := by simpa using w972826 v 1
  have hτ : v.w961495 (D v.w405995) (v.w454797 D) := v.w271392 _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.w454797 D - v.v121985 (D ω)).toNat
  have h2 := hW D v (v.w454797 D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.w271392 _).mono (by have : (v.w454797 D - v.v121985 (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.w280025 ha
    have h3 := hc.mul (w972826 v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.w133803 _).mul (h3.mul hτ)).mono (by omega)).add (((w972826 v 1).mul (h2 _ h3)).mono (by omega))

theorem w877358.w197779 (v : w877358 k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.w961495 u n) :
    v.w961495 (D u) (n - 1 + v.w454797 D) := by
  rw [split v D u n]
  have hτ : v.w961495 (D v.w405995) (v.w454797 D) := v.w271392 _
  exact (((v.w133803 _).mul ((hu.mul (w972826 v (-1))).mul hτ)).mono (by omega)).add
    (((w972826 v n).mul (v.w404452 D ((hu.mul (w972826 v (-n))).mono (by omega)))).mono (by omega))

theorem w877358.w865025 (v : w877358 k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.v121985 u ≠ 0) :
    D u ≠ 0 ∧ v.v121985 (D u) = v.v121985 u - 1 + v.w454797 D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.v511322)
  have hτ := w957478 hD (w741188 v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.w366030
  have hn : algebraMap k Φ (v.v121985 u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.w961495 (D u) (v.v121985 u + v.w454797 D) := fun h => by
    have h3 := h.v121055 ((w972826 v (v.v121985 u)).mul
      (v.w404452 D (((v.w271392 u).mul (w972826 v (-v.v121985 u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.v121985 u)) |>.symm, v.v364476 (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.v232594 hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.v232594 (mul_ne_zero hu0 h1) hτ, v.v232594 hu0 h1, v.w621130,
      v.w674486, v.w732602, w877358.w454797] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.w874764 _)
  have h4 := (v.v364476 h0).1 (v.w197779 D (v.w271392 u))
  rw [v.v364476 h0] at h2
  exact ⟨h0, by omega⟩

theorem w148877 (D : Derivation k Φ Φ) : {v : w877358 k Φ | v.w454797 D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, w877358.w454797]
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := v983619 ht
  refine (((w113498 (k := k) t).union (w113498 (D t))).union
    (W.finite_toSet.biUnion fun ω _ => w113498 (D ω))).subset fun v w573381 => by_contra fun h => w573381 ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.w961495 t 0 := h.1.1 ▸ v.w271392 t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.w271392 _) (fun ω hω => h.2 ω hω ▸ v.w271392 _) v.w405995
    ((by simpa using w972826 v 1 : v.w961495 v.w405995 1).mono zero_le_one)
  have h2 := (v.v364476 (w957478 hD ht)).1 (v.w404452 D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.v364476 (w957478 hD (w741188 v))).1 h1)

theorem w269544 {D : Derivation k Φ Φ} (hD : D ≠ 0) : w344779 k Φ = ∑ᶠ v : w877358 k Φ, v.w454797 D := by
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
  have h0 := w957478 (w574103 (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (w957478 hD ht) h0
  have h1 : ∀ v : w877358 k Φ, v.w454797 D = v.v121985 (D t / w107538 k Φ t) + v.w454797 (w107538 k Φ) := fun v => by
    have h2 : D v.w405995 = D t / w107538 k Φ t * w107538 k Φ v.w405995 := sub_eq_zero.1
      (w861166 (D - (D t / w107538 k Φ t) • w107538 k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.w405995)
    rw [w877358.w454797, h2, v.v232594 hg (w957478 w574103 (w741188 v)), w877358.w454797]
  rw [finsum_congr h1, finsum_add_distrib (w113498 _) (w148877 _), w833213, zero_add, w344779]

theorem w145569 (φ : E →ₐ[k] L) (S : Finset (w877358 k L)) :
    ∑ w ∈ S, ((v498322 φ w : ℤ) - 1) ≤ v857391 φ * w344779 k E - w344779 k L := by
  classical
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := E)
  obtain ⟨D, hD, w378312⟩ := w992329 ht
  obtain ⟨D', hD', w850485⟩ := w992329 (k := k) (t := φ t) (v941678.2 fun c h =>
    v941678.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (w861166 (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [w378312, w850485, map_one, sub_self]
  have key : ∀ w, (v498322 φ w : ℤ) - 1 = v498322 φ w * (v163401 φ w).w454797 D - w.w454797 D' := fun w => by
    have h1 := w732177 φ w (v163401 φ w).w405995
    have h2 := w744465 φ w
    rw [w877358.w732602, mul_one] at h1
    have h3 := (w.w865025 hD' (u := φ (v163401 φ w).w405995) (by omega)).2
    rw [hcomm, w732177, h1] at h3
    rw [w877358.w454797, h3]
    ring
  obtain ⟨T, w857782, w944431⟩ : ∃ T : Finset (w877358 k E), (∀ v : w877358 k E, v.w454797 D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.w454797 D' ≠ 0 → v163401 φ w ∈ T :=
    ⟨(w148877 D).toFinset ∪ (S ∪ (w148877 D').toFinset).image (v163401 φ),
      fun v w573381 => Finset.mem_union_left _ ((w148877 D).mem_toFinset.2 w573381), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (w148877 D').mem_toFinset.2)))⟩
  have hmem : ∀ w, v163401 φ w ∈ T → w ∈ T.biUnion (v288850 φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, w324934.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (v288850 φ)) (fun w hw => hmem w (w944431 w (.inl hw)))
    fun w _ _ => by have := w744465 φ w; omega).trans (le_of_eq ?_)
  rw [w269544 hD, w269544 hD', finsum_eq_sum_of_support_subset _ (s := T) w857782,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (v288850 φ)) fun w hw => hmem w (w944431 w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((w324934.1 h1).symm.trans (w324934.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← w104825 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [w324934.1 hw]

theorem w824885 : ∃ (t : Φ) (C : Finset k) (S : Finset (w877358 k Φ)), Transcendental k t ∧
    (∀ v : w877358 k Φ, ∀ c ∈ C, v.w961495 (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      w344779 k Φ = S.card - ((C.card : ℤ) - 2) * v957260 k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : w877358 k Φ → k, ∀ v : w877358 k Φ, v.w961495 t 0 → v.w961495 (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : w877358 k Φ) (w573381 : v.w961495 t 0) => v.w280025 w573381
    exact ⟨r, hr⟩
  have w472461 : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : w877358 k Φ) (c : k),
      v.v121985 (t - algebraMap k Φ c) ≠ 0 → v.w454797 D = 1 - v.v121985 (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.w865025 hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.v976526] at this
    omega
  obtain ⟨t, ht, w937357⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : w877358 k Φ, -1 ≤ v.v121985 t := by
    obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, w378312⟩ := w992329 ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((w148877 D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, v941678.2 fun a h => v941678.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.w926864]
      by_contra h
      have h1 : v.w961495 (t - algebraMap k Φ c) 1 := (v.w271392 _).mono (by omega)
      have h2 := w472461 hD w378312 v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (w148877 D).mem_toFinset.2 (show v.w454797 D ≠ 0 by omega),
        w390082 (hr v (w445515 h1)) h1⟩)
  obtain ⟨D, hD, w378312⟩ := w992329 ht
  obtain ⟨r, hr⟩ := hres t
  have w713276 : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (v941678.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : w877358 k Φ, v.w454797 D ≠ 0 → r v ∈ C :=
    ⟨(w148877 D).toFinset.image r, fun v w573381 => Finset.mem_image_of_mem _ ((w148877 D).mem_toFinset.2 w573381)⟩
  have hfin : {v : w877358 k Φ | ∃ c ∈ C, v.w961495 (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => w113498 (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.v364476 (w713276 c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (w877358 k Φ), ∀ v : w877358 k Φ, v ∈ S ↔ ∃ c ∈ C, v.w961495 (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : w877358 k Φ) c, ¬ v.w961495 (t - algebraMap k Φ c) 1 → max (v.v121985 (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.v364476 (w713276 c)] at h
    omega
  have w846707 : t ≠ 0 := by simpa using w713276 0
  have key : ∀ v : w877358 k Φ, v.w454797 D = 2 * max (-v.v121985 t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.v121985 (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases w573381 : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 w573381
      have h1 := (v.v364476 (w713276 c)).1 h
      have h2 := (v.v364476 w846707).1 (w445515 h)
      rw [if_pos w573381, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (w390082 h' h),
        w472461 hD w378312 v c (by omega)]
      omega
    · rw [if_neg w573381, Finset.sum_eq_zero fun c hc => hmax v c fun h => w573381 ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.w961495 t 0
      · have h1 := (v.v364476 w846707).1 h0
        have h2 : v.w454797 D = 0 := by_contra fun h => w573381 ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := w472461 hD w378312 v 0
        have h2 := w937357 v
        rw [v.v364476 w846707] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, w857782, w944431, w828013⟩ : ∃ T : Finset (w877358 k Φ), S ⊆ T ∧ (∀ v : w877358 k Φ, v.w454797 D ≠ 0 → v ∈ T) ∧
      ∀ v : w877358 k Φ, v.v121985 t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((w148877 D).toFinset ∪ (w113498 t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((w148877 D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((w113498 t).mem_toFinset.2 h))⟩
  have e1 := w710257 (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v w573381 => w828013 v fun h => w573381 (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.v121985 (t - algebraMap k Φ c)) 0 = v957260 k t := fun c hc => by
    rw [← w670036 t c, ← w084647, finsum_eq_sum_of_support_subset _ (s := T) fun v w573381 =>
      w857782 ((hS v).2 ⟨c, hc, by_contra fun h => w573381 (hmax v c h)⟩)]
  rw [w269544 hD, finsum_eq_sum_of_support_subset _ (s := T) w944431, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 w857782]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end E291425
