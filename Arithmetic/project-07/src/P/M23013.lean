module
public import P.M89144
import P.M29589
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

@[instance_reducible]
private noncomputable def w534452 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w588895 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w985199 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : w262961 w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma w539093 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ w698702 v x ↔ v.valuation F x ≤ 1 := by
  unfold w698702
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma w879243 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (w626395 : w698702 v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have w911673 : v.valuation F (6 * p : F) = 1 := by
    have w713276 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold w698702 at w626395
    rw [← WithZero.exp_log w713276, neg_eq_zero.1 w626395, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h2 : v.valuation F (2 : F) ≤ 1 := by simpa using hn 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by simpa using hn (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, w911673] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', w911673, one_mul]

private lemma w409834 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w176273
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj : 0 ≤ w698702 v (w420111 W)) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    w.valuation L (w267276 P.e k a) ≤ 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ∀ x : F, v.valuation F x ≤ 1 → w.valuation L (algebraMap F L x) ≤ 1 := fun x hx => by
    rw [w985199 hwv]
    exact pow_le_one' hx _
  set T := (w.valuation L).integer
  have w159931 : (w.valuation L).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ι := ι.injective
  set R : Subring ℂ := T.map ι
  have w180920 : w012249 p ≤ R := by
    rw [w012249, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective hinj
    have w462571 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one w462571
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have w495637 : IsIntegral T ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (w159931.mem_of_integral w495637) i
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have w610478 : w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
    rw [w432647 w513829 _ w870431 Λ hΛ P.τ hτ]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have w627974 : w949631 P.τ ∈ R := w610478 ▸ ⟨_, hw _ ((w539093 _).1 hj), rfl⟩
  let _ := w534452 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (w258430 k p : ℂ) * w709496 k p b τ
  have w354342 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧ w935909 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := w445303 k p b hb
      have h1 : Ξ b = fun τ => (w258430 k p : ℂ) * w709496 k p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, w588895 g hb, ↓reduceIte]
      rw [w144036 k p g b τ]
  obtain ⟨H, hH⟩ := w350212 (w012249 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos w354342 hinv
  let ψ : Polynomial (w012249 p) →+* R :=
    Polynomial.eval₂RingHom (Subring.inclusion w180920) ⟨w949631 P.τ, w627974⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom (w012249 p).subtype (w949631 P.τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let w011638 : Option (Fin 2 → ZMod p) → Polynomial R :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let w153652 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C w011638 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) R,
      (MvPolynomial.eval₂Hom Polynomial.C w011638 Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C w153652 (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [w011638, w153652]
      | some b => by_cases h : b = a <;> simp [w011638, w153652, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C w153652) (hH P.τ)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    w409834 _ _ _ a w153652 rfl fun b => rfl] at hQ
  have w295639 : (Q.map R.subtype).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have w544475 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective w295639
  have w432456 : (Q.map R.subtype).eval (Ξ a P.τ) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  let eT : T ≃+* R := T.equivMapOfInjective ι hinj
  let w102747 : Polynomial T := Q.map (eT.symm : R →+* T)
  set y : L := (w258430 k p : L) * w267276 P.e k a with hy
  have w967371 : ι y = Ξ a P.τ := by
    simp only [y, map_mul, map_natCast, w667558 hΔ P k ha, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨w102747, w544475.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, w967371, Polynomial.eval₂_map, ← w432456, Polynomial.eval_map]
    congr 1
    ext x
    change ι ((eT.symm x : T) : L) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ι hinj, RingEquiv.apply_symm_apply]
  have hy1 : w.valuation L y ≤ 1 := w159931.mem_of_integral hint
  have h12 : w.valuation L (w258430 k p : L) = 1 := by
    have h : (w258430 k p : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
      simp [w258430, map_ofNat]
    rw [h, w985199 hwv, map_pow, w879243 hp0 w626395, one_pow, one_pow]
  rwa [hy, map_mul, h12, one_mul] at hy1

end w387988
