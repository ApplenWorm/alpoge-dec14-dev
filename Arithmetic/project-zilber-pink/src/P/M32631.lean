module
public import P.M38771

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w619381 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔
      ∀ z, eval (fun c => w304546 M τ z c) (P.map i) = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem w709250 (hM : 0 < M) (c : w935068 g M) :
    w935257 hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [w935257, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem w876080 (c : w935068 g M) : w566588 M 1 c = 1 := by
  simp [w566588, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem w650591 (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (w281611 M 1) = w281611 M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (w281611 M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [w281611, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem w113435 (hM : 0 < M)
    (w449987 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w667951 M τ ≠ 0)
    (hC : w011239 g M hM) (hS : w923195 g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      w809394 M γ → w137641 τ →
        w798904 ℂ (RingHom.id ℂ) (w004090 γ τ) M = w798904 ℂ (RingHom.id ℂ) τ M)
    (hD : w905998) : w062723 g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨w568087, w546330⟩ := hy
  have w362117 : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ w798904 ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ w798904 ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using w650591 hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (w709250 hM c).symm) τ hτ
    simp only [w876080, one_mul, Equiv.refl_apply] at hθ hrel
    have w425588 : w667951 M τ' = (κ * φ w568087) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [w546330] at this
      simpa [hφ, mul_assoc] using this
    have w197073 : w568087 ≠ 0 := by
      rintro rfl
      exact w449987 τ hτ (by simpa using w546330)
    have w031074 : w667951 M τ' = (κ * φ w568087 / w568087) • w667951 M τ := by
      rw [w425588, w546330, smul_smul, div_mul_cancel₀ _ w197073]
    have w713276 : κ * φ w568087 / w568087 ≠ 0 := by
      intro h0
      exact w449987 τ' hτ' (by rw [w031074, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, w713276, w031074⟩
    rw [← hR γ τ hγ hτ, w619381, MvPolynomial.map_id]
    rw [w619381, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (w798904 ℂ (RingHom.id ℂ) τ M) =
      w798904 L i τ M := by
    ext P
    rw [Ideal.mem_comap, w619381, w619381, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ w362117

theorem w866893 : w589240 := by
  intro w449987 hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, w188905, h₃⟩ := hR g
  obtain ⟨M₄, w117832, h₄⟩ := w449987 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have w451989 : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact w113435 M hM (h₄ M hM w451989) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end w439130.w611278
