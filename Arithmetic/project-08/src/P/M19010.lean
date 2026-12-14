module

public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Polynomial IntermediateField
open w387988.w897473 w387988.w295499

variable {F : Type} [Field F]

private lemma w667350 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma w012418 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (w667350 hO (sub_ne_zero.2 hab))

private lemma w670927 (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma w589622 [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : w169889)
    (hlift : w175181) (w904855 : w108508) {G : F[X][X]} {t y : K}
    (hG : w887255 G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (w367731 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (w904699 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ v566686 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, w162481, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have w285404 : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, w162481,
      w670927]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, w904699]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr w367731 w285404 hP hq
  obtain ⟨hconst, O, w714320, hO⟩ := w904855 F E ψ
  refine ⟨hconst, O, w714320, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, w162481])

private lemma w760630 {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    w492717 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [w492717, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma w395622 {b : ℕ} (p : Fin b → F × F) :
    w027929 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma w311998 {n d U : ℕ} (hsmooth : w169889) (hlift : w175181)
    (w904855 : w108508) (w477261 : w812731) (w675291 : w190338)
    (w987077 : w685978) (w240673 : w541641 (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : w887255 G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : w027929 G n)
    {p : Fin (4 * n + 1) → F × F} (hp : w405496 G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (w367731 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ v566686 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, w904699⟩
    exact w589622 hsmooth hlift w904855 hG p hr w367731 hz hz' hq w904699
  obtain ⟨w592256, w217862⟩ := w477261 F K E G t y _ r n hG hn.1 hr w367731
  have w459568 : w030724 F E :=
    ⟨⟨_, w592256, Module.finite_def.2 (w217862 ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have w112245 := w675291 n F K E G t y r p hG hirr h2 hn.1 hp w459568 hr w367731
  have hle : w236986 F E ≤ 4 * (4 * n + 1) ^ 3 :=
    w987077 (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (w395622 p) hr
      (by rw [w760630]; exact w367731)
  choose! O w714320 w791811 w890017 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => w714320 z hz) fun z hz w hw h => ?_).trans
    (w240673 F hd E w459568 w112245 hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ w791811 w hw
  have w503105 : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ w890017 w hw
  exact Prod.ext (w012418 (w714320 z hz).1 (w791811 z hz) hw1)
    (w012418 (w714320 z hz).1 (w890017 z hz) w503105)

theorem w445651 : w195343 := by
  intro w121828 hsmooth hlift w904855 w477261 w675291 w987077 n d U w240673 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := w121828 F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact w311998 hsmooth hlift w904855 w477261 w675291 w987077 w240673 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end w387988.w623502
