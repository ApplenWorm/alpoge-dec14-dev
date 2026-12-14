module
public import P.M22455
public import P.M33057
public import P.M06013
public import P.M44806
public import P.M48304

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace w883580.Field.v690086.w020183
open w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w571994 (w : w178017 L) (p₀ : v921748 L) (hs : (p₀.1.P : ℕ) ∈ w883580.w844987 L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (w974472 R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact w575112 _
  have w257393 : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (w376350 p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (w180791 hs (w257393 σ)).1
  obtain ⟨a, ha, w158765, hao, w659569⟩ :=
    w883580.Field.w865716.w164985 (w.w949725.w451471 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, w514821⟩ :=
    w883580.Field.w865716.w164985 (w.w949725.w451471 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [w659569, w514821]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : w974472 R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold w974472
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : w974472 R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold w974472
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact w883580.Field.w865716.w754932 p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, w158765⟩
      (fun k w578897 _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k w578897 _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end w883580.Field.v690086.w020183
