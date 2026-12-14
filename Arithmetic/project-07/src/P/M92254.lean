module
public import P.M91382
public import P.M06348
public import P.M46269
public import P.M94491
public import P.M22607
public import P.M41587
public import P.M63585
public import P.M77296

@[expose] public section

namespace w387988

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma w477201 (w681963 : w831277 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : w496457 e e' f = M := by
  ext i j
  have := congrFun (w681963.1 ((w374017 (e₁ := e) w681963 f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma w899356 (w681963 : w831277 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    w496457 e e' (-f) = -w496457 e e' f := by
  refine w477201 w681963 _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, w374017 w681963, AddMonoidHom.neg_apply]

end Helpers

theorem w339504 (hU : w778656) (hF : w513139) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) (hcong : w999710 W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : w266749 (W₁.map σ) L₁) (hL₂ : w266749 (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ w036980 L₁ L₂) (hα0 : α ≠ 0) (w672386 : w188622 W₁ σ)
    (w619423 : w763110 W₁ p) : w300788 W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, w552367, hgen⟩ := w858658 (w672386 L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have w997474 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (w897825 τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (w897825 τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ w552367 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := w286449 hU hF W₁ W₂ hΔ₁ w214667 σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := w812011 hF hL₁ hL₂ hβ₀
  have hu0 : w496457 e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((w440993 hF hL₁ hL₂ he₁ hΨ).1
      ((w516426 he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ w552367 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → w496457 e₁ e₂ Ψ * w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          w496457 e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -w496457 e₁ e₂ Ψ * w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          w496457 e₁ e₂ Ψ) := by
    intro τ hτ
    have w520223 := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have w795795 : ∀ z, Ψ (w778996 (W₁.map σ) L₁ z) = w778996 (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact w439317 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ w520223 hβ₀ hΨ w795795
    · intro h
      have w795795 : ∀ z, (-Ψ) (w778996 (W₁.map σ) L₁ z) =
          w778996 (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (w691310 hF hL₂) (β₀ * z)).symm
      have := w439317 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ w520223 hβ₀ hΨ w795795
      rwa [w899356 he₂] at this
  obtain ⟨e, he, w081086⟩ := w008438 hU hF W₁ hΔ₁ σ hp w619423
  have hQP :
      w496457 e₁ e (AddMonoidHom.id _) * w496457 e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← w363627 he₁ he]
    exact w477201 he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (w496457 e₁ e₂ Ψ)
      ((w496457 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        w496457 e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, w727537, w850144, hact⟩ := w081086 g
    have hR : w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ w850144)) =
        w496457 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          w496457 e₁ e (AddMonoidHom.id _) := by
      have h1 : w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ w850144) = (AddMonoidHom.id _).comp
          ((w565881 (τ : ℂ →+* ℂ) w727537).comp (AddMonoidHom.id _)) := rfl
      rw [h1, w363627 he he₁, w363627 he he,
        w477201 he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ w850144))
    set u := w496457 e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases w997474 τ w850144 with h | h
    · have h' := (hrel τ w850144).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ w850144).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := w530170 hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have w739633 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have w185141 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases w997474 τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have w132534 : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have w221876 : R = 0 := (smul_eq_zero.1 w132534).resolve_left (mul_ne_zero w739633 hc0)
    have w441061 := (w516426 he₁ _).1 w221876 (Pi.single 0 1)
    have w167635 : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact w616696 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [w441061, map_zero])
    have := congrFun (he₁.1 w167635) 0
    simp at this
  have halg := w729591 hU hF F W₁ W₂ σ β₀ hΔ₁ w214667 ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (w622354 σ halg w185141)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact w552367 (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end w387988
