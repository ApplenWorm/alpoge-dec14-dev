module
public import P.M19236
public import P.M90665
public import P.M84620

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w578328

theorem w687843 {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set w247873 := IntermediateField.adjoin E (Set.range x)
  let x' : n → w247873 := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : w247873, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have w428092 : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val w247873) = w247873 := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val w247873) := by
      rw [w428092]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) w247873 := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, w082701, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => w082701 a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val w247873) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set w337673 := IntermediateField.adjoin E (Set.range ξ)
  let w005195 : n → w337673 := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have w457437 : AlgebraicIndependent E (w005195 ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := w883088.w075495 w337673.val (w005195 ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact w457437.cardinalMk_le_trdeg

theorem w783895 {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (w516666 : Derivation E K K)
    (w764856 : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (w516666 a)) ∧ ∀ c, D (j c) = j (w764856 c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := w671996.v682046 (C := M) (K := M)
    (w027764 i j hi hs.1 hs'.1) (Sum.elim (fun t => i (w516666 t)) fun t => j (w764856 t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have w579418 : D.compAlgebraMap K - (Algebra.linearMap K M).compDer w516666 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine w671996.w715105 _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (w516666 t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) w579418
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have w579418 : D.compAlgebraMap L - (Algebra.linearMap L M).compDer w764856 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine w671996.w715105 _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (w764856 t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) w579418
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w782212 (δ : S.G.v294081 L) : S.w911943 0 δ = 0 := by
  obtain ⟨o, ζ, w745958, hζ⟩ := w473788.v294081.w940428 S.homogeneous δ
  funext a
  rw [w192698.w911943, S.G.w326862 S.homogeneous a _ hζ w745958]
  simp [w473788.v080867]

end w578328

theorem w609185 : w578328 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen w005232 w952561 w078144 D'
  classical
  obtain ⟨o, ξ, hξ, hP, w728969⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := w883088.w384627 S.k S.E K L
  let WP := w883088.w689550 (E := S.E) S.ω o ξ
  have w749380 : ∀ D, S.w911943 D P = WP D := fun D => funext fun a =>
    S.G.w326862 S.homogeneous a (D.restrictScalars S.k) hP hξ
  have w325611 : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact w671996.w715105 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, w728969 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, w755944, w217862⟩ := w671996.w131125 (LinearMap.range WP)
  choose w878712 hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := w671996.w741882 (C := K) w728969
  obtain ⟨bas, -⟩ := w671996.w996701 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine w670128.w190846
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr w325611)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [w217862 _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := w578328.w876865 S P δ w005232 i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, w656607, hQx, w623807, hxc, hspec⟩ := hPQ.w196662 S.homogeneous
  have w261015 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := w578328.w687843 ξ₁ x hspec
    rwa [w192698.v129616.w477668 S hgen w656607 w623807.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let w943003 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range w943003) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨w824006, w616670, w726112⟩ := w671996.w741882 (C := F) hxF
  obtain ⟨w331504, w846590⟩ := w671996.w996701 (C := F) (K := F) w726112
  have w484146 : w824006 ≤ n := by
    have h1 := w726112.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le w261015
  obtain ⟨w, hw⟩ : ∃ w : Fin w824006 → Fin S.ω.g → M, w = fun u a => F.val (S.ω.v080867 a b w943003 (w331504 u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.w911943 D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.w911943 D Q = fun a => S.ω.v080867 a b (fun l => F.val (w943003 l)) D :=
      funext fun a => S.G.w326862 S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact w670128.w497284 S.ω b w943003 w726112 (fun u => w331504 u) w846590 F.val D
  have w986821 : ∀ (w516666 : Derivation S.E K K) (w764856 : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (w516666 a)) → (∀ c, D (j c) = j (w764856 c)) →
      S.w911943 D Q = fun a => i (S.w911943 w516666 P a) + j (S.w911943 w764856 δ a) := by
    intro w516666 w764856 D w793388 w319989
    rw [← hQ]
    funext a
    simp only [w192698.w911943, map_add]
    rw [S.G.w096168 S.homogeneous (i.restrictScalars S.k) a (w516666.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => w793388 t) P, S.G.w096168 S.homogeneous (j.restrictScalars S.k) a (w764856.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => w319989 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, w793388, w319989⟩ := w578328.w783895 i j hi (w878712 s) 0
    have h1 := w986821 (w878712 s) 0 D w793388 w319989
    rw [w578328.w782212 S, w749380, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.w911943 D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    w670128.w846343 (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [w755944]
      split_ifs <;> simp
  obtain ⟨D, w793388, w319989⟩ := w578328.w783895 i j hi 0 D'
  have hxV := hV D
  rw [w986821 0 D' D w793388 w319989, w578328.w782212 S] at hxV
  generalize w573381 : S.w911943 D' δ = v at hxV ⊢
  have w074868 : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := w670128.w190846 hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using w074868
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [w755944, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [w755944, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have w362482 : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let w490702 := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (w490702 u : L)
  have hl : LinearIndependent S.E l := w490702.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => w490702.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have w624778 : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (w490702.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have w639332 : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [w624778 a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [w624778 (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have w694113 := w362482 a
    rw [e1] at w694113
    simp only [e2] at w694113
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at w694113
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← w694113]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := w578328.w300780 i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.w911943 D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • w878712 s, ?_⟩
    rw [w749380, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w639332 a u]
    simp [Algebra.smul_def]
  have w740422 : ∀ u, ∑ a, w952561 a * d a u = 0 := fun u => w078144 (fun a => d a u) (hN u)
  calc ∑ a, w952561 a • v a = ∑ a, w952561 a • ∑ u, d a u • l u := by simp only [← w624778]
    _ = ∑ u, (∑ a, w952561 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [w740422]

end w387988.w430892
