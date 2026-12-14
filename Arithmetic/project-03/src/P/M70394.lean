module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w504756
open Polynomial Module IntermediateField MeasureTheory
open scoped ENNReal NNReal

theorem w374438 {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] (y : B) {q a b : A[X]}
    (hq : q.Monic) (hy : aeval y q = 0) (hab : a * q + b * derivative q = 1) (gen : Algebra.adjoin A {y} = ⊤)
    (ker : ∀ p : A[X], aeval y p = 0 → q ∣ p) (φ : A →+* ℂ) :
    Nat.card {ψ : B →+* ℂ // ψ.comp (algebraMap A B) = φ} = q.natDegree := by
  letI := φ.toAlgebra
  let e₀ := AdjoinRoot.liftAlgHom q (Algebra.ofId A B) y hy
  have inj : Function.Injective e₀ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    induction t using AdjoinRoot.induction_on with
    | ih p =>
      simp only [e₀, AdjoinRoot.liftAlgHom_mk] at ht
      exact AdjoinRoot.mk_eq_zero.2 (ker p ht)
  have surj : Function.Surjective e₀ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← gen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root q, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  have key : ∀ r : ℂ, r ∈ (q.map φ).roots ↔ aeval r q = 0 := by
    intro r
    rw [mem_roots (hq.map φ).ne_zero, IsRoot, eval_map, aeval_def]
    rfl
  let e := AlgEquiv.ofBijective e₀ ⟨inj, surj⟩
  let s₁ : {ψ : B →+* ℂ // ψ.comp (algebraMap A B) = φ} ≃ (B →ₐ[A] ℂ) :=
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => congrFun (congrArg DFunLike.coe ψ.2) r }
      invFun := fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s₂ : (B →ₐ[A] ℂ) ≃ (AdjoinRoot q →ₐ[A] ℂ) :=
    { toFun := fun f => f.comp e.toAlgHom
      invFun := fun f => f.comp e.symm.toAlgHom
      left_inv := fun f => AlgHom.ext fun t => by simp
      right_inv := fun f => AlgHom.ext fun t => by simp }
  let s₃ : (AdjoinRoot q →ₐ[A] ℂ) ≃ {r : ℂ // r ∈ (q.map φ).roots} :=
    { toFun := fun f => ⟨f (AdjoinRoot.root q), (key _).2 (by
        rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])⟩
      invFun := fun r => AdjoinRoot.liftAlgHom q (Algebra.ofId A ℂ) r.1 ((key r.1).1 r.2)
      left_inv := fun f => AdjoinRoot.algHom_ext (AdjoinRoot.liftAlgHom_root _ _ _ _)
      right_inv := fun r => Subtype.ext (AdjoinRoot.liftAlgHom_root _ _ _ _) }
  rw [Nat.card_congr (s₁.trans (s₂.trans s₃))]
  have sep : (q.map φ).Separable := by
    refine ⟨a.map φ, b.map φ, ?_⟩
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one]
  simp only [← Multiset.mem_toFinset]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots sep),
    IsAlgClosed.card_roots_eq_natDegree, hq.natDegree_map]

theorem w416647 {F : Type} [Field F] [Algebra w687479 F] {n : ℕ} {y : Fin n → F}
    (h : v359387 w687479 y) : IsTranscendenceBasis w687479 y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem w958793 {L K : Type} [Field L] [Field K] [Algebra L K] {R₁ R₂ : Subalgebra L K} (le : R₁ ≤ R₂)
    (h : IsFractionRing R₁ K) : IsFractionRing R₂ K :=
  { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h0)
    surj := fun z => by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R₁) z
      refine ⟨⟨Subalgebra.inclusion le a, ⟨Subalgebra.inclusion le b, mem_nonZeroDivisors_of_ne_zero fun h0 =>
        (nonZeroDivisors.ne_zero hb) (Subtype.ext (congrArg Subtype.val h0 :))⟩⟩, ?_⟩
      have : (b : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb (Subtype.ext h0)
      simp [div_mul_cancel₀ _ this]
    exists_of_eq := fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩ }

theorem w674441 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : w219925 L K g)
    (s : Finset K) : ∃ m' : w219925 L K g, (m'.coeff : K) = m.coeff ∧ (∀ k, (m'.coord k : K) = m.coord k) ∧
      ∀ c ∈ s, c ∈ m'.ring := by
  have le : m.ring ≤ m.ring ⊔ Algebra.adjoin L (s : Set K) := le_sup_left
  refine ⟨{ ring := m.ring ⊔ Algebra.adjoin L (s : Set K)
            w045900 := m.w045900.sup (Subalgebra.fg_adjoin_finset s)
            isFractionRing := w958793 le m.isFractionRing
            coord := fun k => Subalgebra.inclusion le (m.coord k)
            isTranscendenceBasis := m.isTranscendenceBasis
            coeff := Subalgebra.inclusion le m.coeff
            coeff_ne_zero := fun h0 => m.coeff_ne_zero (Subalgebra.inclusion_injective le (h0.trans (map_zero _).symm)) },
    rfl, fun _ => rfl, fun c hc => le_sup_right (α := Subalgebra L K) (Algebra.subset_adjoin hc)⟩

variable {E F : Type} [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F] [IsScalarTower w687479 E F]

theorem w037836 [FiniteDimensional E F] {g : ℕ} {x : Fin g → E} (hx : v359387 w687479 x) :
    v359387 w687479 (algebraMap E F ∘ x) := by
  let j := IsScalarTower.toAlgHom w687479 E F
  refine ⟨?_, ?_⟩
  · have h := hx.1.map' j.injective
    rwa [IsScalarTower.coe_toAlgHom'] at h
  let K₀ := adjoin w687479 (Set.range x)
  have hK : (K₀.map j) = adjoin w687479 (Set.range (algebraMap E F ∘ x)) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have := hx.2
  have : Module.Finite K₀ F := Module.Finite.trans E F
  have fin : FiniteDimensional (K₀.map j) F :=
    Module.Finite.of_equiv_equiv (A₁ := K₀) (B₁ := F) (IntermediateField.equivMap K₀ j).toRingEquiv
      (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  have tr : ∀ K₁ K₂ : IntermediateField w687479 F, K₁ = K₂ → FiniteDimensional K₁ F → FiniteDimensional K₂ F := by
    rintro _ _ rfl h
    exact h
  exact tr _ _ hK fin


theorem w044811 [FiniteDimensional E F] {g : ℕ} (m : w219925 w687479 E g)
    (hb : v359387 w687479 (fun k => (m.coord k : E))) (y : F) (hy : E⟮y⟯ = ⊤) {q a b : m.ring[X]} (hq : q.Monic)
    (w159613 : q.map (algebraMap m.ring E) = minpoly E y) (hab : a * q + b * derivative q = 1) :
    ∃ m' : w219925 w687479 F g, (m'.coeff : F) = algebraMap E F m.coeff ∧
      (∀ k, (m'.coord k : F) = algebraMap E F (m.coord k)) ∧
        ∀ σ, m'.w484065 σ = finrank E F * m.w484065 σ := by
  classical
  let j := IsScalarTower.toAlgHom w687479 E F
  let R' : Subalgebra w687479 F := m.ring.map j ⊔ Algebra.adjoin w687479 {y}
  have w130204 : ∀ r : m.ring, j r ∈ R' := fun r => le_sup_left (α := Subalgebra w687479 F) (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
  have w118940 : y ∈ R' := le_sup_right (α := Subalgebra w687479 F) (Algebra.self_mem_adjoin_singleton w687479 y)
  let ι : m.ring →ₐ[w687479] R' := (j.comp m.ring.val).codRestrict R' w130204
  have w744560 : Function.Injective ι := fun r s h => Subtype.ext (j.injective (congrArg Subtype.val h))
  let y' : R' := ⟨y, w118940⟩
  letI : Algebra m.ring R' := ι.toRingHom.toAlgebra
  have : IsScalarTower w687479 m.ring R' := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have hint : IsIntegral E y := Algebra.IsIntegral.isIntegral y
  have ev : ∀ p : m.ring[X], ((aeval y' p : R') : F) = aeval y (p.map (algebraMap m.ring E)) := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    exact Polynomial.hom_eval₂ p _ (R'.val : R' →+* F) y'
  have hy' : aeval y' q = 0 := Subtype.ext ((ev q).trans (by rw [w159613, minpoly.aeval]; rfl))
  have ker : ∀ p : m.ring[X], aeval y' p = 0 → q ∣ p := by
    intro p hp
    have h₁ : aeval y (p.map (algebraMap m.ring E)) = 0 := by rw [← ev, hp]; rfl
    have h₂ := minpoly.dvd E y h₁
    rw [← w159613] at h₂
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq]
    apply Polynomial.map_injective (algebraMap m.ring E) Subtype.val_injective
    rw [Polynomial.map_modByMonic _ hq, Polynomial.map_zero, (Polynomial.modByMonic_eq_zero_iff_dvd (hq.map _)).2 h₂]
  have gen : Algebra.adjoin m.ring {y'} = ⊤ := by
    let S : Subalgebra w687479 F := ((Algebra.adjoin m.ring {y'}).restrictScalars w687479).map R'.val
    have le : R' ≤ S := by
      refine sup_le ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨algebraMap m.ring R' ⟨r, hr⟩, show algebraMap m.ring R' ⟨r, hr⟩ ∈ Algebra.adjoin m.ring {y'} from
          Subalgebra.algebraMap_mem _ _, rfl⟩
      · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨y', Algebra.self_mem_adjoin_singleton m.ring y', rfl⟩
    rw [eq_top_iff]
    rintro ⟨t, ht⟩ -
    obtain ⟨u, hu, hut⟩ := le ht
    have : u = ⟨t, ht⟩ := Subtype.ext hut
    exact this ▸ hu
  have w795580 : q.natDegree = finrank E F := by
    rw [← hq.natDegree_map (algebraMap m.ring E), w159613, ← IntermediateField.adjoin.finrank hint, hy,
      IntermediateField.finrank_top']
  have w348245 : IsFractionRing R' F := by
    have top : Algebra.adjoin E {y} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hy,
        IntermediateField.top_toSubalgebra]
    have := m.isFractionRing
    exact
      { map_units := fun ⟨u, hu⟩ => IsUnit.mk0 _ fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hu (Subtype.ext h0)
        surj := fun z => by
          have hz : z ∈ Algebra.adjoin E {y} := top ▸ Algebra.mem_top
          rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
          obtain ⟨p, rfl⟩ := hz
          obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors m.ring) p
          have hc0 : ι c ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hcM (w744560 (h0.trans (map_zero ι).symm))
          refine ⟨⟨aeval y' (IsLocalization.integerNormalization (nonZeroDivisors m.ring) p),
            ⟨ι c, mem_nonZeroDivisors_of_ne_zero hc0⟩⟩, ?_⟩
          change (aeval y) p * ((ι c : R') : F) =
            ((aeval y' (IsLocalization.integerNormalization (nonZeroDivisors m.ring) p) : R') : F)
          rw [ev, hc, Subalgebra.smul_def, map_smul, Algebra.smul_def, mul_comm]
          rfl
        exists_of_eq := fun {u v} h => ⟨1, by rw [Subtype.ext h]⟩ }
  refine ⟨{ ring := R'
            w045900 := (m.w045900.map j).sup ⟨{y}, by simp⟩
            isFractionRing := w348245
            coord := fun k => ι (m.coord k)
            isTranscendenceBasis := w416647 (w037836 (F := F) hb)
            coeff := ι m.coeff
            coeff_ne_zero := fun h0 => m.coeff_ne_zero (w744560 (h0.trans (map_zero ι).symm)) },
    rfl, fun _ => rfl, fun σ => ?_⟩
  have card : ∀ φ : m.ring →+* ℂ, Nat.card {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ} = finrank E F :=
    fun φ => (w374438 y' hq hy' hab gen ker φ).trans w795580
  simp only [w219925.w484065]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun z => ?_
  let e : {ψ : R' →+* ℂ // ψ.comp (algebraMap w687479 R') = σ ∧ ∀ k, ψ (ι (m.coord k)) = z k} ≃
      Σ φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap w687479 m.ring) = σ ∧ ∀ k, φ (m.coord k) = z k},
        {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ.1} :=
    { toFun := fun ψ => ⟨⟨ψ.1.comp (algebraMap m.ring R'), by
          refine ⟨?_, ψ.2.2⟩
          rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
          exact ψ.2.1⟩, ⟨ψ.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by
          refine ⟨?_, fun k => ?_⟩
          · rw [IsScalarTower.algebraMap_eq w687479 m.ring R', ← RingHom.comp_assoc, s.2.2]
            exact s.1.2.1
          · exact (congrArg (fun f : m.ring →+* ℂ => f (m.coord k)) s.2.2).trans (s.1.2.2 k)⟩
      left_inv := fun ψ => rfl
      right_inv := fun s => Sigma.subtype_ext (Subtype.ext s.2.2) rfl }
  refine (e.symm.tsum_eq (fun ψ => (‖ψ.1 (ι m.coeff)‖₊ : ℝ≥0∞) ^ 2)).symm.trans ?_
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun φ => ?_
  have val : ∀ ψ : {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ.1}, ψ.1 (ι m.coeff) = φ.1 m.coeff :=
    fun ψ => congrArg (fun f : m.ring →+* ℂ => f m.coeff) ψ.2
  change ∑' ψ : {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ.1}, (‖ψ.1 (ι m.coeff)‖₊ : ℝ≥0∞) ^ 2 = _
  simp only [val]
  haveI : Finite {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ.1} :=
    Nat.finite_of_card_ne_zero (by rw [card φ.1]; exact finrank_pos.ne')
  have := Fintype.ofFinite {ψ : R' →+* ℂ // ψ.comp (algebraMap m.ring R') = φ.1}
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card, nsmul_eq_mul]

end w504756

open w504756 Polynomial in
public theorem w246224 : w255305 := by
  classical
  intro _ hA E F _ _ _ _ _ _ g φ x hfin hx hφ
  haveI := hfin
  refine ⟨w037836 hx, fun σ => ?_⟩
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap w687479 E).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element E F
  have hint : IsIntegral E y := Algebra.IsIntegral.isIntegral y
  obtain ⟨a₀, b₀, w913785⟩ : (minpoly E y).Separable := Algebra.IsSeparable.isSeparable E y
  obtain ⟨m₀, c₀, x₀⟩ := ((hA w687479 E g).2 φ x hx hφ).1
  let s := (minpoly E y).coeffs ∪ a₀.coeffs ∪ b₀.coeffs
  obtain ⟨m, cm, w790841, mem⟩ := w674441 m₀ s
  have lifts : ∀ p : E[X], (∀ c ∈ p.coeffs, c ∈ s) → p ∈ Polynomial.lifts (algebraMap m.ring E) := by
    intro p hp
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases h0 : p.coeff n = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, mem _ (hp _ (Polynomial.coeff_mem_coeffs h0))⟩, rfl⟩
  obtain ⟨q, hqm, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (lifts _ fun c hc => by simp [s, hc]) (minpoly.monic hint)
  obtain ⟨a, ha⟩ := (Polynomial.mem_lifts _).1 (lifts a₀ fun c hc => by simp [s, hc])
  obtain ⟨b, hb⟩ := (Polynomial.mem_lifts _).1 (lifts b₀ fun c hc => by simp [s, hc])
  have hab : a * q + b * derivative q = 1 := by
    apply Polynomial.map_injective (algebraMap m.ring E) Subtype.val_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ha, hb, hqm, w913785,
      Polynomial.map_one]
  have w367314 : v359387 w687479 (fun k => (m.coord k : E)) := ((hA w687479 E g).1 m).1
  obtain ⟨m', c', x', hm'⟩ := w044811 m w367314 y hy hq hqm hab
  have w584886 : φ = m.coeff := c₀.symm.trans cm.symm
  have hxm : x = fun k => (m.coord k : E) := funext fun k => (x₀ k).symm.trans (w790841 k).symm
  subst w584886 hxm
  rw [((hA w687479 E g).1 m).2 σ, ← hm' σ, ← ((hA w687479 F g).1 m').2 σ, c']
  congr 1
  funext k
  exact (x' k).symm

end w439130.w611278.Dual
