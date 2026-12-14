import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w667605

theorem v065397 (F : Type) [Field F] [NumberField F] [Algebra F w687479] : IsGalois F w687479 := by
  have : IsScalarTower ℚ F w687479 := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ w687479), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F w687479 := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F w687479

theorem w060943 (F : Type) [Field F] [NumberField F] [Algebra F w687479] {n : ℕ} (c : Fin n → w687479)
    (hc : LinearIndependent F c) :
    Submodule.span w687479 (Set.range fun γ : w687479 ≃ₐ[F] w687479 => fun j => γ (c j)) = ⊤ := by
  classical
  have := v065397 F
  by_contra hT
  obtain ⟨f, w029106, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → w687479) :=
    {b | b ≠ 0 ∧ ∀ γ : w687479 ≃ₐ[F] w687479, ∑ j, b j * γ (c j) = 0} with w831082
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply w029106
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let w450000 := Nat.find hex
  obtain ⟨b, hb, w051119⟩ := Nat.find_spec hex
  have w159613 : ∀ b' ∈ Rel, w450000 ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, w069362⟩ := Function.ne_iff.1 hb.1
  have w802658 : b i0 ≠ 0 := w069362
  set w747348 : Fin n → w687479 := fun j => (b i0)⁻¹ * b j with hb1
  have w476635 : w747348 i0 = 1 := inv_mul_cancel₀ w802658
  have w736329 : ∀ j, b j = 0 → w747348 j = 0 := fun j h => by simp [hb1, h]
  have w779237 : ∀ γ : w687479 ≃ₐ[F] w687479, ∑ j, w747348 j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : w687479 ≃ₐ[F] w687479) j, δ (w747348 j) = w747348 j := by
    intro δ
    by_contra w713276
    push Not at w713276
    set w583709 : Fin n → w687479 := fun j => w747348 j - δ (w747348 j) with hb2
    have w799152 : w583709 ≠ 0 := by
      obtain ⟨j, hj⟩ := w713276
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have w075029 : ∀ γ : w687479 ≃ₐ[F] w687479, ∑ j, w583709 j * γ (c j) = 0 := by
      intro γ
      have h1 := w779237 γ
      have h2 := congrArg δ (w779237 (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => w583709 j ≠ 0).card < w450000 := by
      show _ < Nat.find hex
      rw [← w051119]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, w736329 j h]
      · simp [w802658]
      · simp [hb2, w476635]
    exact absurd (w159613 w583709 ⟨w799152, w075029⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F w687479 a = w747348 j := fun j => by
    have : w747348 j ∈ (⊥ : IntermediateField F w687479) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := w779237 AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, w476635] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F w687479 K]

theorem w208853 [NumberField F] (hadj : adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : w687479 →₀ K₀, f = a.sum fun c k => algebraMap w687479 K c * algebraMap K₀ K k := by
  have := v065397 F
  have halg : ∀ x ∈ Set.range (algebraMap w687479 K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F w687479 K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap w687479 K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap w687479 K)) with hL
    let L' : IntermediateField w687479 K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin w687479 (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap w687479 K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have w005232 : (Submonoid.closure (Set.range (algebraMap w687479 K)) : Set K) =
      Set.range (algebraMap w687479 K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap w687479 K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap w687479 K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, w005232] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem w168354 [NumberField F] (hadj : adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → w687479) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap w687479 K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := w208853 (F := F) hadj f
  set C := Submodule.span F (a.support : Set w687479)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let w128421 := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : w687479) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => w128421.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (w128421 l : w687479), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact w128421.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : w687479) = ∑ l, algebraMap F w687479 (r c l) * (w128421 l : w687479) := by
      intro c
      have := congrArg Subtype.val (w128421.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end w667605

namespace w667605

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F w687479 K]

theorem w752626 (hadj : adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame w687479 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : w687479 ≃+* w687479)
    (w901466 : ∀ c, σ (algebraMap w687479 K c) = algebraMap w687479 K (γ c))
    (w732630 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField w687479 K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [w901466, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin w687479 (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [w732630, hD, w732630]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem w086525 {P Q : w877358 w687479 K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : w325526) [w030724 w687479 K]
    (hadj : adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame w687479 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : w687479 ≃+* w687479)
    (w901466 : ∀ c, σ (algebraMap w687479 K c) = algebraMap w687479 K (γ c))
    (w732630 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := w752626 hadj X d hD σ γ w901466 w732630
  let φ : w205338 w687479 K K := ⟨σ, γ, w901466⟩
  let ψ : w205338 w687479 K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, w901466, RingEquiv.apply_symm_apply]⟩
  have w266882 : ∀ Q : w877358 w687479 K, (Q.v412612 ψ).v412612 φ = Q := fun Q => by
    apply w086525
    ext x
    simp [w877358.v412612, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : w877358 w687479 K, X.K (P.v412612 φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.w477299 w687479 K P
    have h1 := (hL.w716734 w687479 K K φ P z).1
    have h2 := (hL.w716734 w687479 K K φ P (X.D z)).1
    rw [hL.w381394 w687479 K X P z hz, hL.w381394 w687479 K X (P.v412612 φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = w169090 w687479 ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.w335429 w687479 K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : w877358 w687479 K, P.v412612 φ = Q := ⟨_, w266882 Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold w877358.v494659 at hP ⊢
  have h1 := (hL.w716734 w687479 K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end w667605

theorem w667605 : w916949 := by
  intro hL hG w333706 F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, w413192, w401770⟩, -, hind⟩ := hG F K₀ w653367 K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, w799124 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    w333706 F K₀ w653367 K X d hadj hx hD
  have w477261 : ∀ w : ℕ,
      X.R w 0 = Submodule.span w687479 (algebraMap K₀ K '' {φ | w799124 d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := w667605.w168354 (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let w528174 : (Fin m → w687479) →ₗ[w687479] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have w862522 : ∀ v, w528174 v = ∑ l, algebraMap w687479 K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [w528174, Algebra.smul_def]
        have hle :
            Submodule.span w687479 (Set.range fun γ : w687479 ≃ₐ[F] w687479 => fun j => γ (b j)) ≤
            (X.R w 0).comap w528174 := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show w528174 _ ∈ X.R w 0
          rw [w862522]
          have := w667605.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => w413192 γ c)
            (w401770 γ) w _ hf
          simpa [map_sum, map_mul, w413192, w401770] using this
        rw [w667605.w060943 F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [w862522, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank w687479 (X.R 1 0) = w236986 w687479 K := by
    have w181890 := hL.w263489 w687479 K X X.K
    have w730030 := hL.w350606 w687479 K X
    have h0 : finrank w687479 (w169090 w687479 (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.w470990 w687479 K 0 (by simp [v211053.v957260])
      have : FiniteDimensional w687479 (w169090 w687479 (0 : v211053 w687479 K)) := hL.w581873 w687479 K 0
      have hpos : 0 < finrank w687479 (w169090 w687479 (0 : v211053 w687479 K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.w335429 w687479 K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.w041664 w687479 K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [v211053.v957260] at hle
      omega
    have hX : X.R 1 0 = w169090 w687479 X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at w181890
    omega
  refine ⟨w477261 w, hgen, fun hw hg => ?_⟩
  set g := w236986 w687479 K with w799495
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ w799124 d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional w687479 (X.R w 0) := hL.w581873 w687479 K _
  have w441543 : finrank w687479 (X.R w 0) = dim g w := by
    have e : X.R w 0 = w169090 w687479 ((w : ℤ) • X.K + 0) := rfl
    have w795580 : ((w : ℤ) • X.K + 0).v957260 = w * (2 * g - 2) := by
      rw [add_zero, ← hL.w350606 w687479 K X]
      simp only [v211053.v957260]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.w556807 w687479 K ((w : ℤ) • X.K + 0) (by
      rw [w795580]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [w795580] at this
    rw [e]
    show finrank w687479 (w169090 w687479 _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank w687479 (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have w573381 : LinearIndependent w687479 v := LinearIndependent.of_comp _ hi
    simpa using w573381.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let w826752 := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank w687479 (X.R w 0) + 1) → K₀ := fun j => (w826752 (em j) : K₀)
      have he : LinearIndependent F e :=
        (w826752.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (w826752 (em j)).2)
      omega
    exact Module.Finite.of_basis w826752
  let w128421 := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (w128421 i : K₀)
  have he0 : LinearIndependent F e0 := w128421.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have w795883 : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range w128421 := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, w128421.span_eq, Submodule.map_top, Submodule.range_subtype]
  have w399561 : finrank F S ≤ finrank w687479 (X.R w 0) := hbound _ e0 he0 (fun i => (w128421 i).2)
  have w400025 : finrank w687479 (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional w687479 (Submodule.span w687479 (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite w687479 (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span w687479 (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [w477261 w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have w511682 : φ ∈ Submodule.span F (Set.range e0) := by rw [w795883]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem w511682
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F w687479 _ hm
    calc finrank w687479 (X.R w 0)
        ≤ finrank w687479 (Submodule.span w687479 (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← w441543]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, w795883, hS]

end w439130.w893729.Scheme
