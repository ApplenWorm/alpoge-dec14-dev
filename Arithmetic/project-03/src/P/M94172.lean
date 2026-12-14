module

public import P.M63656

@[expose] public section

noncomputable section
namespace w387988.w897473
open PowerSeries

section Taylor
variable {R E : Type} [CommRing R] [Field E] [CharZero E]

private def w186983 (δ : R →+ R) (χ : R →+* E) (f : R) : PowerSeries E :=
  PowerSeries.mk fun n => ((n.factorial : E)⁻¹) * χ (δ^[n] f)

omit [CharZero E] in
private theorem w697251 (δ : R →+ R) (χ : R →+* E) (f : R) (n : ℕ) :
    coeff n (w186983 δ χ f) = ((n.factorial : E)⁻¹) * χ (δ^[n] f) :=
  coeff_mk _ _

private theorem w593134 (δ : R →+ R) (χ : R →+* E) (f : R) :
    derivative (R := E) (w186983 δ χ f) = w186983 δ χ (δ f) := by
  ext n
  rw [coeff_derivative, w697251, w697251, Function.iterate_succ_apply]
  have h : ((n.factorial : E)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

omit [CharZero E] in
private theorem w173906 (δ : R →+ R) (χ : R →+* E) (f g : R) :
    w186983 δ χ (f + g) = w186983 δ χ f + w186983 δ χ g := by
  ext n
  simp [w697251, iterate_map_add, mul_add]

private theorem w493340 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f)
    (χ : R →+* E) (f g : R) :
    w186983 δ χ (f * g) = w186983 δ χ f * w186983 δ χ g := by
  ext n
  induction n generalizing f g with
  | zero => simp [coeff_mul, w697251]
  | succ n ih =>
    have hn : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← coeff_derivative, ← coeff_derivative, w593134, hδ, w173906,
      map_add, ih, ih, Derivation.leibniz, w593134, w593134,
      smul_eq_mul, smul_eq_mul, map_add]

omit [CharZero E] in
private theorem w923651 (δ : R →+ R) (χ : R →+* E) {f : R} (hf : δ f = 0) :
    w186983 δ χ f = C (χ f) := by
  ext n
  rcases n with _ | n
  · simp [w697251]
  · rw [w697251, Function.iterate_succ_apply, hf, iterate_map_zero, map_zero,
      mul_zero, coeff_C]
    simp

omit [CharZero E] in
private theorem w785751 (δ : R →+ R) (h1 : δ 1 = 0) (χ : R →+* E) {x : R}
    (hx : δ x = 1) : w186983 δ χ x = C (χ x) + X := by
  ext n
  rw [w697251, map_add, coeff_C, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, h1, iterate_map_zero]
    simp

private def w731897 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) : R →+* PowerSeries E where
  toFun := w186983 δ χ
  map_one' := by rw [w923651 δ χ h1, map_one, map_one]
  map_mul' := w493340 δ hδ χ
  map_zero' := by rw [w923651 δ χ (map_zero δ), map_zero, map_zero]
  map_add' := w173906 δ χ

private def w185053 {a : PowerSeries E} (ha : constantCoeff a = 0) :
    PowerSeries E →+* PowerSeries E :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' ha)).toRingHom

omit [CharZero E] in
private theorem w646112 {a : PowerSeries E} (ha : constantCoeff a = 0) (p : PowerSeries E) :
    w185053 ha p = p.subst a := by
  simp [w185053, coe_substAlgHom]

private def w576920 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) {a : PowerSeries E} (ha : constantCoeff a = 0) : R →+* PowerSeries E :=
  (w185053 ha).comp (w731897 δ hδ h1 χ)

variable (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0) (χ : R →+* E)
  {a : PowerSeries E} (ha : constantCoeff a = 0)

private theorem w639002 (f : R) :
    w576920 δ hδ h1 χ ha f = (w186983 δ χ f).subst a :=
  w646112 ha _

private theorem w857475 (f : R) :
    constantCoeff (w576920 δ hδ h1 χ ha f) = χ f := by
  rw [w639002]
  have := constantCoeff_subst_of_constantCoeff_zero (R := E) ha (w186983 δ χ f)
  refine this.trans ?_
  rw [← coeff_zero_eq_constantCoeff_apply, w697251]
  simp

private theorem w475970 (f : R) :
    derivative (R := E) (w576920 δ hδ h1 χ ha f) =
      w576920 δ hδ h1 χ ha (δ f) * derivative (R := E) a := by
  rw [w639002, w639002, derivative_subst (HasSubst.of_constantCoeff_zero' ha),
    w593134]

private theorem w745949 {f : R} (hf : δ f = 0) :
    w576920 δ hδ h1 χ ha f = C (χ f) := by
  rw [w639002, w923651 δ χ hf, subst_C]
  rfl

private theorem w490577 {x : R} (hx : δ x = 1) :
    w576920 δ hδ h1 χ ha x = C (χ x) + a := by
  rw [w639002, w785751 δ h1 χ hx,
    subst_add (HasSubst.of_constantCoeff_zero' ha), subst_C,
    subst_X (HasSubst.of_constantCoeff_zero' ha)]
  rfl

private theorem w809640 {x : R} (ψ : R →+* PowerSeries E)
    (h0 : ∀ f, constantCoeff (ψ f) = χ f)
    (hd : ∀ f, derivative (R := E) (ψ f) = ψ (δ f) * derivative (R := E) (ψ x))
    (hx : constantCoeff (ψ x - C (χ x)) = 0) (f : R) :
    ψ f = w576920 δ hδ h1 χ hx f := by
  have hda : derivative (R := E) (ψ x - C (χ x)) = derivative (R := E) (ψ x) := by
    rw [map_sub, derivative_C, sub_zero]
  have key : ∀ n f, coeff n (ψ f - w576920 δ hδ h1 χ hx f) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f
      rcases n with _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, w857475, sub_self]
      · have hm : ((m : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        refine mul_right_cancel₀ hm ?_
        rw [zero_mul, ← coeff_derivative, map_sub, hd, w475970, hda, ← sub_mul,
          coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega), zero_mul]
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact key n f)

end Taylor

section Order
variable {E : Type} [Field E]

private theorem w803604 {a b : PowerSeries E} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {L : ℕ} (hab : X ^ L ∣ a - b) (p : PowerSeries E) :
    X ^ L ∣ p.subst a - p.subst b := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hb), sub_eq_zero]
  refine finsum_congr fun d => ?_
  have h := X_pow_dvd_iff.1 (dvd_trans hab (sub_dvd_pow_sub_pow a b d)) n hn
  rw [map_sub, sub_eq_zero] at h
  rw [h]

private theorem w765690 [CharZero E] {σ : PowerSeries E} (hσ : derivative (R := E) σ ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial E), q.natDegree = n → q ≠ 0 → Polynomial.aeval σ q ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hn
      rw [Polynomial.aeval_C] at h
      have hc : c ≠ 0 := by
        rintro rfl
        exact hq (map_zero _)
      exact hc ((algebraMap E (PowerSeries E)).injective (h.trans (map_zero _).symm))
    · have hd := congrArg (derivative (R := E)) h
      rw [Derivation.map_aeval, map_zero, smul_eq_mul] at hd
      have h' := (mul_eq_zero.1 hd).resolve_right hσ
      have w143865 : q.natDegree ≠ 0 := hn ▸ hpos.ne'
      exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt w143865) _ rfl
        (Polynomial.derivative_ne_zero.2 w143865) h'

end Order

section Point
open scoped IntermediateField.algebraAdjoinAdjoin
open IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def w421127 (O : v566686 F K) : Subalgebra F K :=
  { O.1.toSubring with algebraMap_mem' := O.2.1 }

private theorem w484644 (O : v566686 F K) {t : K} (ht : t ∈ O.1) :
    ∀ z ∈ Algebra.adjoin F {t}, z ∈ O.1 := fun _ hz =>
  (Algebra.adjoin_le (s := {t}) (S := w421127 O) (Set.singleton_subset_iff.2 ht)) hz

private theorem w359670 (O : v566686 F K) {t : K} (ht : t ∈ O.1) {E : Type} [Field E]
    [Algebra F E] (ψ : O.1 →+* PowerSeries E)
    (hC : ∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = C (algebraMap F E c)) (p : Polynomial F) :
    ψ ⟨Polynomial.aeval t p, w484644 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ =
      Polynomial.aeval (ψ ⟨t, ht⟩) (p.map (algebraMap F E)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (⟨Polynomial.aeval t (p + q), w484644 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, w484644 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ +
          ⟨_, w484644 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ :=
      Subtype.ext (map_add _ p q)
    rw [this, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n c =>
    have : (⟨Polynomial.aeval t (Polynomial.monomial n c), w484644 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, O.2.1 c⟩ * (⟨t, ht⟩ : O.1) ^ n :=
      Subtype.ext (by simp [Polynomial.aeval_monomial])
    rw [this, map_mul, map_pow, hC, Polynomial.map_monomial, Polynomial.aeval_monomial]
    rfl

end Point

open IntermediateField in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w774014 : w724056 := by
  intro hV F K _ _ _ _ 𝓑 O E _ _ _ ht σ hD w732630
  obtain ⟨φ, hφ, hconst, -⟩ := (hV F K).1 O
  let δ : O.1 →+ O.1 :=
    { toFun := fun f => ⟨𝓑.D f, hD f f.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f g => Subtype.ext (map_add _ _ _) }
  have hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f := fun f g => Subtype.ext <| by
    change 𝓑.D ((f : K) * g) = (f : K) * 𝓑.D g + (g : K) * 𝓑.D f
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : δ 1 = 0 := Subtype.ext (Derivation.map_one_eq_zero _)
  have w523957 : δ ⟨_, ht⟩ = 1 := Subtype.ext 𝓑.w308399
  let χ : O.1 →+* E := (algebraMap F E).comp φ
  have hχ : ∀ f, χ f = algebraMap F E (v080867 O f) := fun f => by simp [χ, hφ]
  have ha : constantCoeff (σ - C (χ ⟨_, ht⟩)) = 0 := by
    rw [map_sub, constantCoeff_C, w732630, hχ, sub_self]
  have w032352 : w576920 δ hδ h1 χ ha ⟨_, ht⟩ = σ := by
    rw [w490577 δ hδ h1 χ ha w523957, add_sub_cancel]
  have w225531 : ∀ c (h : algebraMap F K c ∈ O.1),
      w576920 δ hδ h1 χ ha ⟨_, h⟩ = C (algebraMap F E c) := by
    intro c h
    rw [w745949 δ hδ h1 χ ha (Subtype.ext (𝓑.D.map_algebraMap c)), hχ, hconst]
  refine ⟨w576920 δ hδ h1 χ ha, w032352, fun f => ?_, w225531, fun f h => ?_, fun hσ => ?_, ?_⟩
  · rw [w857475, hχ]
  · rw [w475970, map_sub, derivative_C, sub_zero]
    rfl
  · refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    by_contra w029106
    have hfK : (f : K) ≠ 0 := fun h => w029106 (Subtype.ext h)
    have : Module.Finite F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have halg : IsAlgebraic (Algebra.adjoin F {𝓑.t}) (f : K) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) (f : K)).restrictScalars _
    obtain ⟨y, hy, r, hr, hyr⟩ :=
      halg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hfK)
    have w831384 := w484644 O ht r r.2
    let A : Subalgebra (Algebra.adjoin F {𝓑.t}) K :=
      { O.1.toSubring with algebraMap_mem' := fun r => w484644 O ht r r.2 }
    have w598112 : y ∈ O.1 := (Algebra.adjoin_le (S := A) (Set.singleton_subset_iff.2 f.2)) hy
    have hr0 : w576920 δ hδ h1 χ ha ⟨r, w831384⟩ = 0 := by
      have : (⟨r, w831384⟩ : O.1) = f * ⟨y, w598112⟩ := Subtype.ext hyr.symm
      rw [this, map_mul, hf, zero_mul]
    have hr' : (r : K) ∈ (Polynomial.aeval (R := F) 𝓑.t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact r.2
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hr'
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hr (Subtype.ext (by simpa using hp.symm))
    have heq := w359670 O ht (w576920 δ hδ h1 χ ha) w225531 p
    rw [w032352] at heq
    refine w765690 hσ _ (p.map (algebraMap F E)) rfl (Polynomial.map_ne_zero hp0) ?_
    rw [← heq, ← hr0]
    congr 1
    exact Subtype.ext hp
  · intro ψ' L h0 hd hL f
    have w918091 : ∀ f, constantCoeff (ψ' f) = χ f := fun f => by rw [h0, hχ]
    have hx : constantCoeff (ψ' ⟨_, ht⟩ - C (χ ⟨_, ht⟩)) = 0 := by
      rw [map_sub, w918091, constantCoeff_C, sub_self]
    have heq := w809640 δ hδ h1 χ ψ' w918091 (fun f => hd f (hD f f.2)) hx f
    rw [heq, w639002, w639002]
    refine w803604 hx ha ?_ _
    rwa [sub_sub_sub_cancel_right]

end w387988.w897473
