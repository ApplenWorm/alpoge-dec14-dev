import P.M05259
import P.M28784

open MvPolynomial

namespace w439130.w705092.Cone

variable {L M : Type} [Field L] [Field M]

private lemma w104209 {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma v660855 (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma w315811 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [v660855, v660855, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma w921214 (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    w315811, w315811]

namespace System

variable (Q : System)

private lemma w296852 (ρ : L →+* M) (x : Fin Q.N → L) : Q.w884527 (ρ ∘ x) ↔ Q.w884527 x := by
  simp only [w884527, ← w104209, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma w652618 (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.w382262 x) :
    (z.1, ρ ∘ z.2) ∈ Q.w382262 (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← w104209, hb i, map_zero]

private lemma w205782 (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.v149832 x) :
    Q.w382262 (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.w382262 x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.w652618 ρ x hz'

end System

theorem w000321 : w398902 := by
  intro Q L M _ _ ρ x
  refine ⟨Q.w296852 ρ x, fun z hz => Q.w652618 ρ x hz, fun hx => ?_⟩
  have himage := Q.w205782 ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.w652618 ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.w098372, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      w315811]
  · simp only [System.w767388, himage, Set.exists_mem_image, Function.comp_apply, ← w104209,
      w921214, ValuationSubring.mem_comap]

end w439130.w705092.Cone
