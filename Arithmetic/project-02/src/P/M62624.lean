import P.M14383

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem v760493.w809749 (D : v760493 F K g) (cl : v251379) (pl : w110534) (w510753 : v703907) (on : w446596)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.v219161 j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (w107972 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.v040221 f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.v040221 f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.v040221 s)).order) (hu : (j' (D.v040221 u)).coeff 0 ≠ 0)
    (w157548 : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : w096939 j f.1) :
    w096939 j' (D.ρ f) := by
  rintro P hκ ⟨y, w883883, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ w573381 w961853 hP h1
    obtain ⟨d, hd⟩ := D.w649057 pl w510753 j hj.1 hψ w573381 w961853 f.2 hf
    have h := D.w519552 P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.v040221 a = D.v040221 b + algebraMap D.κ D.L ((j' (D.v040221 a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := w107972 a
      refine ⟨a - ⟨_, (D.w322239 _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (w608661 j _).2, sub_self]
      · rw [hc', D.w946489, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.v040221 b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.w519552 P hκ (f := D.v926054 b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.v926054 b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.v040221 s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [w205033]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := w976632 j' D.v040221.range
      (by rintro _ ⟨a, rfl⟩; exact (w107972 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.w415461 cl w510753 on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, w157548 b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have w055743 : D.v040221 b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff w055743] at hab
    have ha : (j' (D.v040221 a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, w962864 j' (inv_ne_zero hy0) w055743]
      linarith [(w107972 b).1]
    obtain ⟨a', ha', w824370⟩ := split a
    obtain ⟨b', hb', w917417⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.v040221 b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.v040221 b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.v040221 b) = 1 := by
      rw [w917417, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at w824370
    rw [← w824370, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 w883883)
  · have hlt : P.valuation (D.ρ D.v308409) < 1 := by
      rw [D.w356003, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have w018247 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.w791612
    refine clear D.v308409 (1 - D.const ⟨_, hj.2.2⟩ * D.v308409) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.w322239 _).2 ⟨_, hj.2.2⟩) (D.w322239 _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.w946489, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.v308409)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, w420207 (w233286 j _).ge h, (w608661 j _).2,
      ← w420207 hj.2.1 h, ← map_mul, show D.φ.1 * D.v308409 = 1 from mul_inv_cancel₀ w018247, sub_self]

end w439130.w705092.Field
