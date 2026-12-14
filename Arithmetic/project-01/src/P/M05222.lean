import P.M18148
import P.M01800

set_option autoImplicit false
namespace w675311
open MvPolynomial

theorem w866109 : v119115 → w230302 → w909216 := by
  intro o fb N n d a b K _ _ I 𝒯 a0 w277002 w097175 ln fin w779923
  have w733344 := o.w149801
  rcases o.w627781 N n d a b K I a0 w097175 ln with rfl | ⟨t, -, F, w281695, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : v609327 (⊥ : Ideal (v288669 N K)) = ⊥ := le_bot_iff.1 fun f h => (w097175.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [w668941] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.w798208 t N d
  have w574477 := ((w733344 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 w281695
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 w277002 w281695 fin fun T hT O hO w382930 => by
    obtain ⟨g₁, m₁⟩ := w779923 T hT O hO w382930
    obtain ⟨r₁, i₁⟩ := ((w733344 t N n d a b K F).1 w281695).1 g₁
    obtain ⟨u, pu⟩ := ((o.w043282 t N n d a b K O _ r₁.w248965).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((w733344 t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (w341306.w651187.w083515 O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos w281695.pos)
    have w873201 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos w281695.pos).ne'])
    refine ⟨_, Units.mk0 ρ w873201 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.w547636 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.w547636 t N _ _).2.2.2.1 d w574477.w248965).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.w553143 t N d).1
  refine ⟨p, m, τ, π, h, Set.range (w553143 d (w547636 h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : w553143 d (map (algebraMap K (AlgebraicClosure K)) F) = w910061 (algebraMap K _) (w553143 d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, w910061, coeff_map, coeff_map, hj]
    have e₂ : (w001567 d F).map (map (algebraMap K (AlgebraicClosure K))) = w001567 d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [w001567, w001567, e₁, ((o.gen N K _ (w553143 d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((w733344 t N n d a b _ _).1 w574477).1 h).2]
    exact Iff.rfl

end w675311
