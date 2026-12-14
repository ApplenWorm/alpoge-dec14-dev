module
public import P.M53833
public import P.M09236

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w200342
open Dual IsLocalRing Polynomial w209940
open scoped NNReal

abbrev w313526 (s : w267866) : Type := ResidueField s.v.valuationSubring

theorem w477646 (s : w267866) : IsAlgClosed (w313526 s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, w022361⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring w687479) := Subtype.val_injective
  have w795580 : (P.map (algebraMap s.v.valuationSubring w687479)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ w795580
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, w022361, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem w468525 {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨w066048, w428092⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have w878545 : w066048 ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at w428092
    rw [← w428092] at h1
    simp at h1
  have w835976 : aeval t w066048 = 0 := by rw [aeval_def, ← eval_map, w428092, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨w066048, w878545, w835976⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t w835976
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← w428092, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have w713276 : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 w713276

section Valued
variable {X : Type} [Field X] [Algebra w687479 X] (s : w267866) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap w687479 X c) = s.v c) {g : ℕ}

abbrev w564751 : Algebra (w313526 s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (w031559 s v hc)).toAlgebra

theorem w643550 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := w564751 s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (w783352 v U hU) (P.map (residue _)) := by
  letI := w564751 s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (w031559 s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (w192379 s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem w166919 (U : Fin g → X) (hG : w549286 s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : w687479) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : w687479) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem w777675 (U : Fin g → X) (hG : w549286 s.v v U) (P : MvPolynomial (Fin g) w687479)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem w840009 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : w549286 s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin w687479 (Set.range U)) (hy1 : v y ≤ 1) :
    letI := w564751 s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (w313526 s) (Set.range (w783352 v U hU)) := by
  letI := w564751 s v hc
  set L := IntermediateField.adjoin (w313526 s) (Set.range (w783352 v U hU))
  have w724196 : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [w643550 s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, w038899, d, hd⟩ := w690830.w556426 s.v Q hQ
  have w146387 := w166919 s v U hG Q' hd
  have w645461 : MvPolynomial.aeval U Q = algebraMap w687479 X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [w038899, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have w715335 : v (MvPolynomial.aeval U Q) = s.v c := by rw [w645461, map_mul, w146387, mul_one, hc]
  have w759951 : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at w715335; exact hvc.ne' w715335.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, w715335, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', w717890⟩ := w777675 s v U hG _ hP1
  have w860387 : MvPolynomial.aeval U P = algebraMap w687479 X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← w717890, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have w076920 : algebraMap w687479 X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have w403388 : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← w717890]; exact hP1
  have w592612 : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := w146387.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, w592612⟩ = ⟨_, w403388⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [w860387, w645461, mul_div_mul_left _ _ w076920, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at w146387
    exact zero_ne_one w146387
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have w713276 : residue v.valuationSubring ⟨_, w592612⟩ ≠ 0 := by
    rw [Ne, w209940.v802981]
    exact fun h => (lt_irrefl _ (w146387 ▸ h))
  rw [← eq_div_iff w713276] at hres
  rw [hres]
  exact div_mem (w724196 P' w403388) (w724196 Q' w592612)

theorem w997893 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : w549286 s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin w687479 (Set.range U))
    (w094685 : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := w564751 s v hc
    IsSeparable (IntermediateField.adjoin (w313526 s) (Set.range (w783352 v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := w564751 s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, w094685 n⟩, rfl⟩)
  have w000881 : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine w468525 _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have w639332 : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, w094685 i⟩ := Subtype.ext w639332
    rw [this]
    exact w840009 s v hc U hU hG (hq i) (w094685 i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, w209940.v802981, w000881, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, w209940.v802981, w000881,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def w405309 : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem w855836 (a : (w.comap f).valuationSubring) : ((w405309 w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (w405309 w f) :=
  ⟨fun a ha => (w209940.v176407 (w.comap f) a).2 ((w209940.v176407 w _).1 ha)⟩

abbrev w257377 : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (w405309 w f)).toAlgebra

theorem w879652 (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; w549286 (w.comap f) w t) :
    letI := w257377 w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (w783352 w t ht) := by
  letI := w257377 w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra w713276
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
  rw [MvPolynomial.coeff_map, Ne, w209940.v802981, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (w405309 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (w405309 w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (w405309 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (w783352 w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, w209940.v802981, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω]
  (s : w267866) (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω)

theorem w715518 (hW : v767183 s w) (c : w687479) : w578634 w a (algebraMap w687479 F c) = s.v c := by
  show w (a (algebraMap w687479 F c)) = _
  rw [a.commutes, hW.1]

theorem w019931 {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → w687479, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    w578634 w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : w687479) : Fin n → w687479) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem w484614 (hW : v767183 s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → w687479, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, w578634 w a (x i) ≤ 1) :
    letI := w564751 s (w578634 w a) (w715518 s w a hW)
    LinearIndependent (w313526 s) (w783352 (w578634 w a) x h1) := by
  letI := w564751 s (w578634 w a) (w715518 s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (w578634 w a).valuationSubring
      (∑ j, w031559 s (w578634 w a) (w715518 s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [w209940.v802981] at hsum
  have hcoe : ((∑ j, w031559 s (w578634 w a) (w715518 s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (w578634 w a).valuationSubring) : F) = ∑ j, (c j : w687479) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : w687479)) < 1 := (hx fun j => (c j : w687479)) ▸ hsum
  rw [← hc i]
  exact (w209940.v802981 s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : w687479)) (Finset.mem_univ i)) hlt)

theorem w077178 (hW : v767183 s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := w257377 w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (w783352 w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := w257377 w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases w646646 : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, w646646, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, w646646]
  have w713276 : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact w646646 (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ w713276 fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact w646646 hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have w406952 : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap w687479 E c⁻¹ * e i with w681963
  have w729057 : ∀ i, b (e' i) = algebraMap w687479 Ω c⁻¹ * b (e i) := fun i => by rw [w681963, map_mul, b.commutes]
  have w860464 : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [w729057, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (w406952 ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [w729057, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (w860464 i)
  have w112245 : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (w209940.v802981 w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, w405309 w (b : E →+* Ω) ⟨e' i, w860464 i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, w860464 i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [w209940.v802981] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap w687479 Ω c * algebraMap w687479 Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap w687479 Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w729057]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 w112245), mul_one, w406952]

theorem w557124 (hW : v767183 s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, w578634 w a (x i) ≤ 1),
      (letI := w564751 s (w578634 w a) (w715518 s w a hW);
        LinearIndependent (w313526 s) (w783352 (w578634 w a) x h1)) →
      letI := w257377 w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (w783352 w (fun i => a (x i)) h1)) :
    v810589 s w a b := by
  intro n x hx e
  have h1 := w019931 s w a x hx
  exact w077178 s w a b hW x h1
    (H n x h1 (w484614 s w a hW x hx h1)) e

end Free

end w439130.w611278.w561494.w200342
