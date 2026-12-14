module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w112133
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494

private theorem w984205 {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra w687479 F]
    [Algebra w687479 Ω] {a : K →+* w687479} {ψ : L →+* F} (h : w475692 a ψ) {b c : F →ₐ[w687479] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] w405265 w864268.w565484 in
theorem v908891 (k : w997902) {K : w186652} [NumberField K] {A : w864268 K} {F : Type} [Field F] [Algebra w687479 F]
    {ψ : A.v777681 →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : w475692 (algebraMap K w687479) ψ)
    (r : v024771 φ x) (h : v489386 A (algebraMap K w687479) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra w687479 Φ) (i₁ i₂ μ : F →ₐ[w687479] Φ)
      (P Q : A.v566686 ((algebraMap w687479 Φ).comp (algebraMap K w687479))), w919700 i₁ i₂ ∧
      w405265 P ((i₁ : F →+* Φ).comp ψ) ∧ w405265 Q ((i₂ : F →+* Φ).comp ψ) ∧
      w405265 (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (w950081 μ i₂ φ x = w950081 i₁ i₂ φ x ∨ w950081 μ i₂ φ x = -w950081 i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, w609610⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (b : F →ₐ[w687479] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap w687479 Ω).comp (algebraMap K w687479) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap w687479 Ω).comp (algebraMap K w687479)) =
        (algebraMap w687479 Ω').comp (algebraMap K w687479) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt w167635 uniq using fun (Ω : Type) [Field Ω] [Algebra w687479 Ω] (b : F →ₐ[w687479] Ω) =>
    (k.w158682 K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω')
      (b : F →ₐ[w687479] Ω), A.w565484 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.w158682 K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (w167635 _ b))
  let G : v819083 F := ⟨fun Ω _ _ => .of (A.v566686 ((algebraMap w687479 Ω).comp (algebraMap K w687479))),
    fun l => A.w565484 _ (base l), fun b => pt _ b,
    fun b c e => w984205 hψ (((k.w158682 K _ A _).2.1 _ _ (w167635 _ c)).2 _ (by have := w167635 _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c w073100 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.w802620 F F).2 Ω b c).2.2 Φ i₁ i₂ p w073100
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.w827251 K (algebraMap K w687479)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.w096544 F G s g φ x Φ i₁ i₂ φ' x' r p w609610).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end w439130.w611278.v274497.w112133
