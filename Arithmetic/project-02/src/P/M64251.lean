module
public import P.M11831
public import P.M33668
public import P.M38419

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w190676
open MvPolynomial w439130.V.w618655

def w583739 {E A : Type} [Field E] [CommRing A] [Algebra E A] {r : ℕ} (a : Fin r → A) (s : A) :
    Polynomial (MvPolynomial (Fin r) E) →ₐ[E] A :=
  { Polynomial.eval₂RingHom (aeval a).toRingHom s with
    commutes' := fun c => by simp [Polynomial.algebraMap_apply] }

theorem w176521 {E A Ω M ι : Type} [Field E] [CommRing A] [Algebra E A] [Field Ω] [Algebra E Ω]
    [Field M] [IsAlgClosed M] [Algebra E M] (f : A →ₐ[E] Ω) (g : A →ₐ[E] M) (hfg : ∀ a, f a = 0 → g a = 0)
    (w : ι → Ω) (hw : ∀ i, IsIntegral (↥f.range) (w i)) :
    ∃ z : ι → M, ∀ (q : MvPolynomial ι E) (p : A), aeval w q = f p → aeval z q = g p := by
  classical
  let R := f.range
  let φ : R →ₐ[E] M :=
    (Ideal.Quotient.liftₐ (RingHom.ker f) g fun a ha => hfg a ha).comp
      (Ideal.quotientKerEquivRange f).symm.toAlgHom
  have hφ : ∀ p, φ (f.rangeRestrict p) = g p := by
    intro p
    have e : (Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha => hfg a ha) ((Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p)) = g p
    rw [e]
    rfl
  let S := Algebra.adjoin R (Set.range w)
  have hS : ∀ s : S, IsIntegral R (s : Ω) := fun s =>
    (Algebra.adjoin_le (S := integralClosure R Ω) (Set.range_subset_iff.2 fun i => hw i)) s.2
  obtain ⟨ψ, hψ, -⟩ := w100154.v973109 (R := R) (S := S) (F := Ω) (L := M) Subtype.val_injective S.val 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact hS s⟩) φ.toRingHom (by simp)
  let ws : ι → S := fun i => ⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let θ : MvPolynomial ι E →+* S := eval₂Hom ((algebraMap R S).comp (algebraMap E R)) ws
  have h1 : ∀ q, (θ q : Ω) = aeval w q := fun q => by
    have := map_eval₂Hom ((algebraMap R S).comp (algebraMap E R)) ws (S.val.toRingHom) q
    exact this
  have h2 : ∀ q, ψ (θ q) = aeval (fun i => ψ (ws i)) q := fun q => by
    have hc : ψ.comp ((algebraMap R S).comp (algebraMap E R)) = algebraMap E M := RingHom.ext fun e => by
      change (ψ.comp (algebraMap R S)) (algebraMap E R e) = _
      rw [hψ]
      exact φ.commutes e
    rw [map_eval₂Hom, hc, aeval_def, coe_eval₂Hom]
  refine ⟨fun i => ψ (ws i), fun q p h => ?_⟩
  have e : θ q = algebraMap R S (f.rangeRestrict p) := Subtype.ext (by rw [h1, h]; rfl)
  rw [← h2, e, ← RingHom.comp_apply, hψ]
  exact hφ p

theorem w682857 {E Ω L ι : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] [Field L]
    [Algebra E L] [Fintype ι] {r : ℕ} {y : Fin r → Ω} {w : ι → Ω}
    {ℓ : Fin r → ι → E} (hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i) {D : ℕ}
    (hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ D ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0)
    (P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E))
    (hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 → P t ∣ Q)
    {x : ι → L} (hx : ∀ t : ι → ℕ, (∀ i, t i ≤ D ^ Fintype.card ι) → aeval x (v748800 ℓ (P t) t) = 0) :
    w309589 E w x := by
  classical
  let M := AlgebraicClosure L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  let x' : ι → M := fun i => algebraMap L M (x i)
  have hx' : ∀ q : MvPolynomial ι E, aeval x' q = algebraMap L M (aeval x q) := fun q =>
    aeval_algebraMap_apply M x q
  suffices w217862 : w309589 E w x' by
    intro q hq
    have := w217862 q hq
    rw [hx'] at this
    exact (map_eq_zero_iff _ (algebraMap L M).injective).1 this
  intro q0 w190203
  by_contra w713276
  have w217862 : ∀ z : ι → M, w309589 E w z → z ≠ x' := fun z hz h => w713276 (h ▸ hz q0 w190203)
  choose W w939007 w040182 w547309 using hint
  let v : Fin r → M := fun k => ∑ i, algebraMap E M (ℓ k i) * x' i
  let Φ := Fintype.piFinset fun i => ((W i).map (aeval v).toRingHom).roots.toFinset
  have key : ∀ t : ι → ℕ, (∀ i, t i ≤ D ^ Fintype.card ι) →
      ∃ z ∈ Φ, z ≠ x' ∧ ∑ i, (t i : M) * z i = ∑ i, (t i : M) * x' i := by
    intro t ht
    let w588466 := w583739 (E := E) y (∑ i, (t i : Ω) * w i)
    let w294026 := w583739 (E := E) v (∑ i, (t i : M) * x' i)
    have w982678 : w294026 (P t) = 0 := by
      have := hx' (v748800 ℓ (P t) t)
      rw [hx t ht, map_zero, w760866] at this
      exact this
    have w441061 : ∀ a, w588466 a = 0 → w294026 a = 0 := fun a ha => by
      obtain ⟨c, rfl⟩ := (hP t).2.2 a ha
      rw [map_mul, w982678, zero_mul]
    have hw : ∀ i, IsIntegral (↥w588466.range) (w i) := fun i => by
      let ρ : MvPolynomial (Fin r) E →+* w588466.range := w588466.rangeRestrict.toRingHom.comp Polynomial.C
      have hρ : (algebraMap w588466.range Ω).comp ρ = (aeval y).toRingHom :=
        RingHom.ext fun c => Polynomial.eval₂_C _ _
      refine ⟨(W i).map ρ, (w939007 i).map ρ, ?_⟩
      rw [Polynomial.eval₂_map, hρ]
      exact w547309 i
    obtain ⟨z, hz⟩ := w176521 w588466 w294026 w441061 w hw
    have w525928 : (fun k => ∑ i, algebraMap E M (ℓ k i) * z i) = v := funext fun k => by
      have := hz (v489398 ℓ k) (Polynomial.C (X k)) (by simp [w588466, w583739, v489398, hℓ])
      simpa [w294026, w583739, v489398, v] using this
    refine ⟨z, Fintype.mem_piFinset.2 fun i => ?_, fun h => w217862 z (fun q hq => ?_) h, ?_⟩
    · have := hz (v748800 ℓ (W i) (Pi.single i 1)) 0 (by
        rw [w760866, map_zero]
        simp only [← hℓ, Pi.single_apply]
        simpa using w547309 i)
      rw [w760866, w525928, map_zero] at this
      simp only [Pi.single_apply] at this
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((w939007 i).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      simpa using this
    · simpa using hz q 0 (by simpa using hq)
    · have := hz (w444146 t) Polynomial.X (by simp [w444146, w588466, w583739])
      simpa [w444146, w294026, w583739] using this
  have hcard : Φ.card ≤ D ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    calc ∏ i, ((W i).map (aeval v).toRingHom).roots.toFinset.card ≤ ∏ _i : ι, D :=
          Finset.prod_le_prod fun i _ =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
              ((Polynomial.natDegree_map_le).trans (w040182 i)))
      _ = D ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  let H : MvPolynomial ι M := ∏ φ ∈ Φ.erase x', ∑ i, C (φ i - x' i) * X i
  have w152520 : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun φ hφ h0 => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hφ)
    have := congrArg (eval (Pi.single i 1)) h0
    simp [Pi.single_apply] at this
    exact hi (sub_eq_zero.1 this)
  have w830699 : H.totalDegree ≤ D ^ Fintype.card ι := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun φ _ => ?_).trans ?_
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp only [totalDegree_C, totalDegree_X, zero_add, le_refl]
    · rw [smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans hcard
  obtain ⟨c, hc, w183632⟩ := w147652.w570274 w152520 w830699
  obtain ⟨z, w643576, hzx, hz⟩ := key c hc
  refine w183632 ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hzx, w643576⟩) ?_
  simp only [map_sum, map_mul, eval_C, eval_X, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  simpa [mul_comm] using hz

end w190676
end w387988.w430892
