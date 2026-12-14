import P.M85660

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace v760493
variable (D : v760493 F K g)

def ring (ψ : K) : Subring K := (integralClosure (Algebra.adjoin D.O {ψ}) K).toSubring

theorem w696531 {ψ f : K} : f ∈ D.ring ψ ↔ IsIntegral (Algebra.adjoin D.O {ψ}) f := Iff.rfl

theorem w322239 (ψ : K) : ψ ∈ D.ring ψ ∧ ∀ a : D.O, algebraMap F K a ∈ D.ring ψ :=
  ⟨isIntegral_algebraMap (x := (⟨ψ, Algebra.self_mem_adjoin_singleton _ _⟩ : Algebra.adjoin D.O {ψ})),
    fun a => isIntegral_algebraMap (x := algebraMap D.O (Algebra.adjoin D.O {ψ}) a)⟩

theorem w624591 {ψ : K} (P : ValuationSubring K) (hψ : ψ ∈ P) (hO : ∀ a : D.O, algebraMap F K a ∈ P) {f : K}
    (hf : f ∈ D.ring ψ) : f ∈ P := by
  have h : ∀ x ∈ Algebra.adjoin D.O {ψ}, x ∈ P := fun x hx => Algebra.adjoin_induction (by simpa) hO
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((D.w696531.1 hf).map_of_comp_eq (T := P)
    ((Algebra.adjoin D.O {ψ}).val.toRingHom.codRestrict P fun x => h x x.2) (RingHom.id K) rfl)
  exact y.2

def v926054 : D.ring D.φ.1 →+* D.V :=
  (D.ring D.φ.1).subtype.codRestrict D.V fun f => D.w624591 D.V D.φ.2 (fun a => (D.const a).2) f.2

@[simp] theorem w591577 (f : D.ring D.φ.1) : (D.v926054 f : K) = f := rfl

def v040221 : D.ring D.φ.1 →+* D.L := D.ρ.comp D.v926054

theorem w563794 (w510753 : v703907) : IsNoetherianRing (D.ring D.φ.1) := by
  have : Algebra.FiniteType D.O (Algebra.adjoin D.O {D.φ.1}) := .adjoin_of_finite (Set.finite_singleton _)
  have := Algebra.FiniteType.isNoetherianRing D.O (Algebra.adjoin D.O {D.φ.1})
  have := ((w510753 F K g D).2.2.2 D.φ.1 (by simp)).1
  exact IsNoetherianRing.of_finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K)

theorem w997823 (cl : v251379) (w510753 : v703907) (y : K) :
    ∃ a ∈ D.ring D.φ.1, ∃ b ∈ D.ring D.φ.1, b ≠ 0 ∧ y = a / b := by
  have clear {f : K} (hf : IsIntegral (Algebra.adjoin F {D.φ.1}) f) :
      ∃ e : D.O, algebraMap F K e ≠ 0 ∧ algebraMap F K e * f ∈ D.ring D.φ.1 := by
    obtain ⟨a, ha⟩ := (w510753 F K g D).2.2.1 f
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D.O) a
    have h0 : (q : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hq
    refine ⟨q, (map_ne_zero _).2 h0, (((w510753 F K g D).2.2.2 D.φ.1 (by simp)).2 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
      .mul (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) q)) hf⟩⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, show q * (algebraMap D.O F p / algebraMap D.O F q) = p from
      mul_div_cancel₀ _ h0]
    exact (D.V.valuation_le_one_iff _).2 (D.const p).2
  obtain ⟨c, hc, h0, hy⟩ := (cl F K _ D.w580842.1 D.w580842.2).2.2.1 y
  obtain ⟨d, hd, hdc⟩ := clear (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {D.φ.1})))
  obtain ⟨e, he, w681325⟩ := clear hy
  refine ⟨_, mul_mem ((D.w322239 _).2 d) w681325, _, mul_mem ((D.w322239 _).2 e) hdc,
    mul_ne_zero he (mul_ne_zero hd h0), ?_⟩
  change y = _ / (_ * (_ * c))
  field_simp

theorem w415461 (cl : v251379) (w510753 : v703907) (on : w446596) :
    IsDedekindDomain D.v040221.range ∧ ∀ y : D.L, ∃ a b, D.v040221 b ≠ 0 ∧ y = D.v040221 a / D.v040221 b := by
  have := (w510753 F K g D).1
  obtain ⟨-, hD, hc, -⟩ := cl D.κ D.L _ D.w152239.1 D.w152239.2
  have h (y : D.L) : y ∈ D.v040221.range ↔ IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y :=
    ⟨fun ⟨f, hf⟩ => (on F K g D y).2 ⟨D.v926054 f, f.2, hf⟩, fun hy =>
      have ⟨f, hf, e⟩ := (on F K g D y).1 hy; ⟨⟨f, hf⟩, e⟩⟩
  refine ⟨?_, fun y => ?_⟩
  · rw [show D.v040221.range = (integralClosure (Algebra.adjoin D.κ {D.ρ D.φ}) D.L).toSubring from Subring.ext h]
    exact hD
  · obtain ⟨c, hc, h0, hy⟩ := hc y
    obtain ⟨a, ha⟩ := (h _).2 hy
    obtain ⟨b, rfl⟩ := (h c).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin D.κ {D.ρ D.φ})))
    exact ⟨a, b, h0, by rw [ha, mul_div_cancel_left₀ _ h0]⟩

theorem w871456 (w510753 : v703907) {π : D.O} (hπ : Irreducible π) :
    RingHom.ker D.v040221 = Ideal.span {⟨algebraMap F K π, (D.w322239 _).2 π⟩} := by
  have hk (a : D.O) : D.ρ (D.const a) = 0 ↔ π ∣ a := by
    rw [← D.w946489, map_eq_zero, ← not_ne_iff, w234415 D.w732058, ← Ideal.mem_span_singleton,
      ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine le_antisymm (fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((hk π).2 dvd_rfl))
  obtain ⟨-, h1, h2, h3⟩ := w510753 F K g D
  have h3 := (h3 D.φ.1 (by simp)).2
  have hf := (h1 (D.v926054 f)).1 hf
  obtain ⟨a, ha⟩ := h2 f
  rw [w591577, ha] at hf
  have w278159 := (D.w509576 a).1 ((D.V.valuation_le_one_iff _).1 hf.le)
  obtain ⟨b, hb⟩ := (hk ⟨a, w278159⟩).1 ((h1 _).2 hf)
  obtain rfl : a = π * b := congrArg Subtype.val hb
  have h0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  refine Ideal.mem_span_singleton'.2 ⟨⟨f * algebraMap F K (π : F)⁻¹, (h3 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
    .mul ((h3 _).1 f.2).2 (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) _))⟩⟩,
    Subtype.ext (by simp [h0])⟩
  rw [map_mul, ha, ← map_mul, ← map_mul, mul_comm (π : F), mul_inv_cancel_right₀ h0]
  exact (D.V.valuation_le_one_iff _).2 (D.const b).2

end v760493

end w439130.w705092.Field
