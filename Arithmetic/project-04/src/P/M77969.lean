module
public import P.M17554
public import P.M13299
public import P.M75605
public import P.M91246
public import P.M15992
public import P.M47382
public import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem w745399 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, w891620 X (f.τ a) (f.τ b)) :
    ∃ X', w891620 X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have w814361 := w431307 hX
  have hβ := w808334 hX
  obtain ⟨w546547, w032096, w350875, hca, w370378⟩ := w201198 f hΔ a
  obtain ⟨w095679, w246440, w644505, hcb, w534733⟩ := w201198 f hΔ b
  have w837531 : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : w959603 (W.map a) (W.map b) f.ι (w246440 * w668754 X (f.τ a) / w032096) := by
    refine ⟨w546547, w095679, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (w370378 z).1 hz
    refine (w534733 _).2 ⟨w668754 X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := w081133 f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    w986654 w352910 w532041 L (W.map a) (W.map b) f.ι _ σ
      (w837531 a) (w837531 b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, w424689, hc₁, w970705⟩ := w201198 f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, w760597, hc₂, w959408⟩ := w201198 f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    w006740 (hM₁.1.trans w424689.1.symm) (hM₁.2.trans w424689.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    w006740 (hM₂.1.trans w760597.1.symm) (hM₂.2.trans w760597.2.symm)
  set α := σ (w246440 * w668754 X (f.τ a) / w032096)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb w814361) hca)
  have hγ : α * c₁ / c₂ ∈ w036980 (w177084 (f.τ ((s : L →+* L).comp a)))
      (w177084 (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (w970705 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', w399353, heq⟩ := (w959408 _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := w346376 hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end w387988.v622112
