module
public import P.M31525
public import P.M98718
public import P.M58345

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem w830562 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem w690044 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : w698702 v (x ^ n) = n * w698702 v x := by
  simp only [w698702, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem w731486 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : w698702 v (∏ i ∈ s, f i) = ∑ i ∈ s, w698702 v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [w698702]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      w830562 v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem w980807 {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, w465311 W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (w939541 p c)) = p ∧
      ∀ σ, w465311 W σ (e (w939541 p c)) ∈ AddSubgroup.zmultiples (e (w939541 p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • w939541 p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : w939541 p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [w939541] using congrFun h0 1
    | some t => simpa [w939541] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem w157712 (w703352 : w293809) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, w465311 W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      w546650 (W.baseChange (AlgebraicClosure F)) p (e (w939541 p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, w698702 v (ρ c) = -12 * w698702 v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => w915929 w994097 w094096 F W p
    _ hpp (w980807 W p e he hs c).1 (w980807 W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have w728137 := w012216 w703352 W p hΔ hp e he
  simp only [← hρ] at w728137
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using w728137
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have w713276 : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have w472461 := congrArg (w698702 v) hF
  rw [w830562 v (pow_ne_zero _ hp0) hP, w690044,
    w731486 v _ _ fun c _ => w713276 c] at w472461
  simp only [w690044, ← Finset.mul_sum] at w472461
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * w698702 v (p : F) + ∑ c, w698702 v (ρ c)) = 0 := by
    have h3 : w698702 v (1 : F) = 0 := by simp [w698702]
    rw [h3] at w472461
    rw [← w472461]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end w387988
