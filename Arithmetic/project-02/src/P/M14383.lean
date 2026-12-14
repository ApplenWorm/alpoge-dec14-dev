import P.M36664
import P.M24081

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace v760493
variable (D : v760493 F K g)

theorem w649057 (pl : w110534) (w510753 : v703907) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (w573381 : v ∈ D.ring ψ) (w961853 : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : w096939 j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have w251723 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.v308409.2]
  refine ⟨(-(j f).order).toNat + 1, ((w510753 F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.w624591 D.V w251723 (fun a => (D.const a).2) w573381) _) hf, (w856997 _ _).2 fun P hP w524576 => ?_⟩⟩
  have w940719 := D.w624591 P w524576 (fun a => hP a) w573381
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem w940719 _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.w236986.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | w029106 := eq_or_ne f 0
  · simp
  have h1 := (w774114 (h v w940719)).2 ⟨(map_ne_zero j).2 h0, w961853 (h ψ w524576)⟩
  rw [w962864 j (pow_ne_zero _ h0) w029106, w338345]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem w519552 (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.w281753 _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.w624591 Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.w946489 a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end v760493

end w439130.w705092.Field
