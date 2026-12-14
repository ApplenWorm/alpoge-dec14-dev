module
public import P.M63656
public import P.M06160

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial KaehlerDifferential IntermediateField w865507

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem w910158 (alg : w439130.V.v651840.w089210) (w271337 : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, w271337 (algebraMap E M a) = 0) (w512329 : w271337 τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * w271337 m) < 1 := by
  obtain ⟨w457383, w943557, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have w463900 : w439130.V.v651840.w352120 O False w271337 m := himp False w271337 fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (w319369 hE hσ hτ w271337 hD0 w512329 ((mem_restrictScalars ℚ).1 (w943557 z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * w271337 m = τ⁻¹ * (w271337 m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := w463900.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def w566495 (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem w851330 (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    w566495 ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem w422889 [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    w566495 ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      w566495 ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := w851330 ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem w001961 [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (w271337 : Derivation ℚ M M) (w696391 : ∀ r, w271337 (ιM r) = ιM (w145059 E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (w351318 : 𝓑.t ∈ Q)
    (w655617 : ∀ f ∈ Q, 𝓑.D f ∈ Q) (w197245 : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, w655617 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩)) (u : K) :
    w271337 (w566495 ιM hι φ hinj u) = ιM PowerSeries.X *
      (w566495 ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩))) := by
  set Ψ := w566495 ιM hι φ hinj
  have hQ : ∀ f : Q, w271337 (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩))) :=
      fun f => by
    change w271337 (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, w655617 f f.2⟩ : Q) : K) * _)
    rw [w851330, w851330, w696391, w361473, w197245, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have w055743 : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have w342919 : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 w055743
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem w289903 [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (w351318 : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, w351318⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (w566495 ιM hι φ hinj u) := by
  set Ψ := w566495 ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := v288244 E ιM hι
  have w552858 : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, w547309, hW⟩ := halg
    let w306849 : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (w306849 p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have w281511 : Function.Injective w306849 := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp w306849 =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (w306849 p) = ιM (p : PowerSeries E)
      rw [hφA, v075497 E ιM p]
    refine ⟨W.map w306849, (Polynomial.map_ne_zero_iff w281511).2 w547309, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, w351318⟩) from w851330 ιM hι φ hinj ⟨_, w351318⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have w039145 : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 w552858
  have w222260 : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, w422889 ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem w039145 n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (w222260 p) (w222260 p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let w288741 : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have w792005 : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map w288741, (Polynomial.map_ne_zero_iff w288741.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp w288741 = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact w792005.restrictScalars A

private theorem w994235 [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : w439130.V.v651840.w089210) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (w271337 : Derivation ℚ M M) (w696391 : ∀ r, w271337 (ιM r) = ιM (w145059 E r)) {O : ValuationSubring M}
    (w610154 : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (w351318 : 𝓑.t ∈ Q)
    (w655617 : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (w197245 : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, w655617 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, w351318⟩) = 0)
    {s : K} (w034466 : s ∈ Q) (hreg : v024771 F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, w034466⟩ * PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩))) < 1 := by
  set Ψ := w566495 ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, w351318⟩))
  have w551961 : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, w271337 (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [w696391, w361473, map_mul]
  have hD0 : ∀ a : E, w271337 (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have w512329 : w271337 τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have w740289 : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := w910158 alg w271337 w610154 w551961 hσ hD0 w512329 hu
      (w289903 𝓑 ιM hι φ hinj w351318 hc halg u)
    rwa [w001961 𝓑 ιM hι w271337 w696391 φ hinj w351318 w655617 w197245 u, ← mul_assoc,
      inv_mul_cancel₀ w551961, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, w422889 ιM hι φ hinj hc]
    exact w610154 _
  simp only [v024771, w097822, Submodule.mem_iInf] at hreg
  have w477261 := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have w605702 : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.w308399]
  have w198739 : Ψ s = ιM (φ ⟨s, w034466⟩) := w851330 ιM hι φ hinj ⟨s, w034466⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ w477261
    rwa [w605702, w198739, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using w740289 u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem w291129 : w010511 := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD w387345 hc w197245 hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, w271337, hι, w696391⟩ := w909807 E
  obtain ⟨O, w610154, hσ⟩ := w529597 (v288244 E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact w994235 𝓑 alg ιM hι w271337 w696391 w610154 hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (w197245 j) (halg j) (hs j b) (w387345 b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, w418721 w610154 hb] at hlt
  exact lt_irrefl _ hlt

end w387988.w897473
