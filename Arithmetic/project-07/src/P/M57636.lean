module
public import P.M66245
public import P.M09180

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w850248 w850248.v791290

namespace w095271

theorem w005999 {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let w380176 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have w428092 : (IntermediateField.adjoin ℚ (Set.range w380176)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range w380176) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range w380176)).map (gen c).val := by
      rw [w428092]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have w315725 : y' = y := Subtype.ext he
    exact w315725 ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w380176)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range w380176)
  have := ((Set.finite_range w380176).subset w082701).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (w082701 (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (w082701 (e b).2).choose_spec).symm

end w095271

open w095271 in
theorem w121153 : w095271 := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n w107538 T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := w005999 X.κ c hκ
  have hτ' := (w831726 _).2 hτ
  obtain ⟨w382465, w826431⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (w831726 _).2 hB
  obtain ⟨D2, w750152⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have w275217 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have w363338 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (w275217 g)
  have w259202 : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := w524116 ext (RingHom.id X.K) B hB' D2 w750152 (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, w363338, X.dual] using h.symm
  have hpres : ∀ b, v901424 X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := w524116 ext (algebraMap X.κ X.K) x hτ' w382465 w826431 (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := w750152.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (w382465 b ⟨y, hy⟩).2
  have w836756 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using w750152.2 (Sum.inl b) (Sum.inr i)
  have w012739 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := w750152.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨t0, w846707⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val w846707
  have w080430 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun w109557 : Derivation ℚ K₀ K₀ => w109557 (i : K₀)) hg
    simpa [w268920, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis w107538
  have : Finite t0 := w080430.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis w107538] using w080430.fintype_card_le_finrank
    · have w217862 : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun w109557 => ?_
        have hD0 : w109557 = ∑ l : t0, w109557 (l : K₀) • d l := Derivation.ext fun y => by
          rw [w268920]
          simpa using w524116 ext (RingHom.id K₀) Subtype.val w846707 d hd w109557 y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, w217862, finrank_top, Module.finrank_eq_card_basis w107538, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((w831726 _).1 w846707).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨w040327, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨w895075, w426862⟩ := dual X.K ⊥ w040327 Subtype.val ((w831726 _).2 hsup)
  let w901829 : t0 → Derivation ℚ X.K X.K := fun l => w895075 ⟨ι l, hsub ⟨l, rfl⟩⟩
  have w076789 : ∀ l l' : t0, w901829 l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := w426862.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have w713276 : (⟨ι l, hsub ⟨l, rfl⟩⟩ : w040327) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, w713276, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have w354342 : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := w524116 ext (RingHom.id X.K) B hB' D2 w750152 E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [w259202]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have w477261 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have w573381 : v = ∑ l, v l • V (w901829 l) := by
      funext l'
      simp [V, w076789, Finset.sum_apply]
    rw [w573381]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [w354342]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have w432260 : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have w490905 : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        w524116 ext ι Subtype.val w846707 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [w432260, hi] using h2
  obtain ⟨k, σ, w099518, hli⟩ := w610510 W hWl w477261
  rw [Module.finrank_fintype_fun_eq_card, hcard] at w099518
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr w099518)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (w107538.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, w107538.repr (d l) i * w107538 i y := fun l y => by
    conv_lhs => rw [← w107538.sum_repr (d l)]
    exact w268920 _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (w107538 i y) := fun r y => by
    rw [w524116 ext ι Subtype.val w846707 d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, w020091 ι e w107538 _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, w836756 _, w012739 _⟩, fun u => w019389 ι e w107538 _ M hM u⟩

end w439130.V.w618655.Field
