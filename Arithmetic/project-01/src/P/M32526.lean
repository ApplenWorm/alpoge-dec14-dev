import P.M44265
import P.M96859

set_option autoImplicit false
namespace w675311
open MvPolynomial

theorem w596812 : w566127 → w198649 → w183922 → w735176 → w715468 → w709329 → w101886 → w341306.w799124 →
    ∀ a b, 0 < a → w023567 a b → w740875 a b := by
  intro w537204 w733344 fl fg w656176 co fb w510753 a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ w097175 ln w779923
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases w656176 N n d a b K I a0 w097175 ln with rfl | ⟨t, -, F, w281695, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : v609327 (⊥ : Ideal (v288669 N K)) = ⊥ := le_bot_iff.1 fun f h => (w097175.cut f).2 ((w537204.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (w537204.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(w537204.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, w470490, tr⟩ := hm N n d (v167553 t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have w574477 := ((w733344 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 w281695
  have key := w341306.w108164.w963742 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 w470490 k K F _ ((hC K F).2 w281695) (w341306.w108164.w900893 e x fun l => aeval x (g l))
    fun T hT O hO w382930 => by
      obtain ⟨g₁, m₁⟩ := w779923 O hO ((key O).1 ⟨T, hT, w382930⟩)
      obtain ⟨r₁, i₁⟩ := ((w733344 t N n d a b K F).1 w281695).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.w248965).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((w733344 t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (w341306.w108164.w897265 O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos w281695.pos)
      have w873201 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos w281695.pos).ne'])
      refine ⟨_, Units.mk0 ρ w873201 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((w537204.w547636 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((w537204.w547636 t N _ _).2.2.2.1 d w574477.w248965).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (w537204.w553143 t N d).1
    refine Or.inl ⟨h, Set.range (w553143 d (w547636 h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact w341306.w108164.w046219 _ _ (h3 _)
    · have e₁ : w553143 d (map (algebraMap K (AlgebraicClosure K)) F) = w910061 (algebraMap K _) (w553143 d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, w910061, coeff_map, coeff_map, hj]
      have e₂ : (w001567 d F).map (map (algebraMap K (AlgebraicClosure K))) = w001567 d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [w001567, w001567, e₁, ((w537204.gen N K _ (w553143 d F)).2.2.2 _ _).1, (w537204.field N K _ _).2.1]
      rw [e₂, ← (((w733344 t N n d a b _ _).1 w574477).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * w341306.v122109 τ i, hp, (w510753 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, w911673⟩ := h4 O hO
  obtain ⟨t, c, z, h7, w376869, w004267⟩ := (w510753 k K p m τ (f * w341306.v122109 τ i)).2 O _ ρ hO h5 (w911673 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(w376869 a e i).1, fun hb => (w376869 a e i).2 ((key O).2 hb)⟩, w004267⟩

end w675311
